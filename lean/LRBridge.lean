import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.NumberTheory.Niven
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Lang–Rohrlich on a full rational grid, conditional interface

For n > 2 the final statement is `conditional_full_grid`. The finite grid is
indexed by all numerators from 1 through n - 1. See `matrix_iff` for the two
equivalent assertions in Proposition 4.7. The external estimate is the parameter
hP73. The remaining mathematical inputs are listed separately at both endpoints.

Checked with Lean 4.33.0 and Mathlib db584cd6d46c92f209a44c0f1c829460d327499d.
-/

open IntermediateField
open scoped IntermediateField.algebraAdjoinAdjoin
set_option maxHeartbeats 400000

noncomputable section
namespace LangRohrlich

abbrev Grid (n : ℕ) := ↥(Finset.Ico 1 n)
abbrev Qbar := ↥(algebraicClosure ℚ ℂ)

/- §3. The iterated beta product is an analytic model for the Dirichlet factor.
   Its identification with the geometric integral is a separate input. -/

variable {n : ℕ}

def arg (a : Grid n) : ℂ := (a.val : ℂ) / n
def gamma (a : Grid n) : ℂ := Complex.Gamma (arg a)
def Z (a : Grid n) : ℂ := gamma a ^ n
def rising (x : ℂ) (k : ℕ) : ℂ := ∏ j ∈ Finset.range k, (x + (j : ℂ))
def dirichlet (x : ℂ) (k : ℕ) : ℂ :=
  ∏ j ∈ Finset.range k, Complex.betaIntegral x (((j : ℂ) + 1) * x)

theorem arg_pos (a : Grid n) : 0 < (arg a).re := by
  obtain ⟨ha, hb⟩ := Finset.mem_Ico.mp a.property
  have h : 0 < n := by omega
  rw [arg, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
    Complex.ofReal_re]
  positivity

theorem gamma_shift (x : ℂ) (hx : 0 < x.re) (k : ℕ) :
    Complex.Gamma (x + (k : ℂ)) = rising x k * Complex.Gamma x := by
  induction k with
  | zero => simp [rising]
  | succ k ih =>
    have hn : x + (k : ℂ) ≠ 0 := by
      intro h
      have hp : 0 < (x + (k : ℂ)).re := by rw [Complex.add_re, Complex.natCast_re]; positivity
      rw [h, Complex.zero_re] at hp
      exact (lt_irrefl _ hp)
    rw [Nat.cast_succ, ← add_assoc, Complex.Gamma_add_one _ hn, ih, rising, rising,
      Finset.prod_range_succ]
    ring

theorem dirichlet_eval (x : ℂ) (hx : 0 < x.re) (k : ℕ) :
    dirichlet x k * Complex.Gamma (((k : ℂ) + 1) * x) = Complex.Gamma x ^ (k + 1) := by
  induction k with
  | zero => simp [dirichlet]
  | succ k ih =>
    have ht : 0 < (((k : ℂ) + 1) * x).re := by
      simp only [Complex.mul_re, Complex.add_re, Complex.natCast_re, Complex.one_re,
        Complex.add_im, Complex.natCast_im, Complex.one_im, add_zero, zero_mul, sub_zero]
      positivity
    have hbeta := Complex.Gamma_mul_Gamma_eq_betaIntegral hx ht
    have hs : (((k + 1 : ℕ) : ℂ) + 1) * x = x + ((k : ℂ) + 1) * x := by push_cast; ring
    rw [hs, dirichlet, Finset.prod_range_succ, ← dirichlet, pow_succ, ← ih]
    linear_combination -(dirichlet x k) * hbeta

theorem dirichlet_grid (a : Grid n) :
    dirichlet (arg a) n * rising (arg a) a.val = Z a := by
  have hn : (n : ℂ) ≠ 0 := by
    have h : 0 < n := lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ico.mp a.property).2
    exact Nat.cast_ne_zero.mpr h.ne'
  have he : ((n : ℂ) + 1) * arg a = arg a + (a.val : ℂ) := by
    unfold arg
    field_simp
    ring
  have hd := dirichlet_eval _ (arg_pos a) n
  rw [he, gamma_shift _ (arg_pos a), ← mul_assoc, pow_succ] at hd
  exact mul_right_cancel₀ (Complex.Gamma_ne_zero_of_re_pos (arg_pos a)) hd

/-- The integral polynomial B(T), written as a sum of geometric sums. -/
def rowPoly (n : ℕ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range n, ∑ j ∈ Finset.range k, z ^ j

theorem rowPoly_identity (n : ℕ) (z : ℂ) :
    (1 - z) * rowPoly n z = (n : ℂ) - ∑ j ∈ Finset.range n, z ^ j := by
  unfold rowPoly
  rw [Finset.mul_sum]
  simp_rw [show 1 - z = -(z - 1) by ring, neg_mul, mul_geom_sum, neg_sub]
  simp [Finset.sum_sub_distrib]

theorem rowPoly_root {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) (a : Grid n) :
    (1 - ζ ^ a.val) * rowPoly n (ζ ^ a.val) = (n : ℂ) := by
  obtain ⟨ha, hb⟩ := Finset.mem_Ico.mp a.property
  have h1 := hζ.pow_ne_one_of_pos_of_lt (show 0 < a.val from ha).ne' hb
  have h2 : (ζ ^ a.val) ^ n = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  have h0 : ∑ j ∈ Finset.range n, (ζ ^ a.val) ^ j = 0 := by
    apply (mul_eq_zero.mp _).resolve_left (sub_ne_zero.mpr h1)
    rw [mul_geom_sum, h2, sub_self]
  rw [rowPoly_identity, h0, sub_zero]

def rawEntry (ζ : ℂ) (a : Grid n) : ℂ :=
  (1 - ζ ^ a.val) ^ (n + 1) * dirichlet (arg a) n / (n : ℂ) ^ n

def normalized (ζ : ℂ) (a : Grid n) : ℂ :=
  rowPoly n (ζ ^ a.val) ^ (n + 1) * (rising (arg a) a.val / n * rawEntry ζ a)

theorem normalized_eq {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) (a : Grid n) :
    normalized ζ a = Z a := by
  have hn : (n : ℂ) ≠ 0 := by
    have h : 0 < n := lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ico.mp a.property).2
    exact Nat.cast_ne_zero.mpr h.ne'
  have h := congrArg (fun w : ℂ => w ^ (n + 1)) (rowPoly_root hζ a)
  rw [mul_pow, pow_succ (n : ℂ)] at h
  rw [normalized, rawEntry, ← dirichlet_grid]
  field_simp
  linear_combination (rising (arg a) a.val * dirichlet (arg a) n) * h

theorem dirichlet_quotient (a : Grid n) :
    dirichlet (arg a) n =
      gamma a ^ (n + 1) / Complex.Gamma (arg a + (a.val : ℂ)) := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr
    (lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ico.mp a.property).2).ne'
  have he : ((n : ℂ) + 1) * arg a = arg a + (a.val : ℂ) := by
    unfold arg
    field_simp
    ring
  have hx := arg_pos a
  have hp : 0 < (arg a + (a.val : ℂ)).re := by
    rw [Complex.add_re, Complex.natCast_re]
    positivity
  apply (eq_div_iff (Complex.Gamma_ne_zero_of_re_pos hp)).mpr
  rw [← he]
  exact dirichlet_eval _ hx n

theorem Z_ne_zero (a : Grid n) : Z a ≠ 0 :=
  pow_ne_zero n (Complex.Gamma_ne_zero_of_re_pos (arg_pos a))

theorem rowPoly_coefficients (n : ℕ) (z : ℂ) :
    rowPoly n z = ∑ j ∈ Finset.range n, ((n : ℂ) - 1 - j) * z ^ j := by
  induction n with
  | zero => simp [rowPoly]
  | succ n ih =>
    have hstep : rowPoly (n + 1) z = rowPoly n z + ∑ j ∈ Finset.range n, z ^ j := by
      unfold rowPoly
      rw [Finset.sum_range_succ]
    rw [hstep, ih, Finset.sum_range_succ, Nat.cast_succ, add_sub_cancel_right, sub_self,
      zero_mul, add_zero, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring

/-- The de Rham rescaling is the image of a single rational number. -/
theorem rational_scale (a : Grid n) :
    ∃ c : ℚ, (c : ℂ) = rising (arg a) a.val / n := by
  refine ⟨(∏ j ∈ Finset.range a.val, ((a.val : ℚ) / n + j)) / n, ?_⟩
  simp [rising, arg, Rat.cast_prod]

/-- The cycles enter by successive differences of translates. This proves the
    coefficient computation after supplying the character action for each step. -/
theorem cycle_differences (z : ℂ) (c : ℕ → ℂ)
    (k : ℕ) (hs : ∀ j < k, c (j + 1) = c j - z * c j) :
    c k = (1 - z) ^ k * c 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [hs k (Nat.lt_succ_self k), ih (fun j hj => hs j (Nat.lt_succ_of_lt hj)), pow_succ]
    ring

/- Section 2 and Theorem 4.5. Characters on the whole grid, including nonunits. -/

abbrev UnitsN (n : ℕ) := (ZMod n)ˣ

def opposite (a : Grid n) : Grid n :=
  ⟨n - a.val, Finset.mem_Ico.mpr (by
    obtain ⟨h, k⟩ := Finset.mem_Ico.mp a.property
    omega)⟩

section Weights

variable [NeZero n]

def weight (a : Grid n) (u : UnitsN n) : ℚ :=
  (n : ℚ) - (((u : ZMod n) * (a.val : ZMod n)).val : ℚ)

theorem weight_neg (a : Grid n) (u : UnitsN n) :
    weight a u + weight a (-u) = (n : ℚ) := by
  obtain ⟨ha, hb⟩ := Finset.mem_Ico.mp a.property
  let x := (u : ZMod n) * (a.val : ZMod n)
  have hx : x ≠ 0 := by
    intro h
    have he : (a.val : ZMod n) = 0 := (u.mul_right_inj).mp (by rwa [mul_zero])
    exact (not_le_of_gt hb) (Nat.le_of_dvd ha ((ZMod.natCast_eq_zero_iff _ _).mp he))
  let _ : NeZero x := ⟨hx⟩
  have he : ((-u : UnitsN n) : ZMod n) * (a.val : ZMod n) = -x := by
    change -(u : ZMod n) * _ = -x
    exact neg_mul _ _
  unfold weight
  rw [he, ZMod.val_neg_of_ne_zero x, Nat.cast_sub (ZMod.val_lt x).le]
  dsimp [x]
  ring

theorem weight_opposite (a : Grid n) (u : UnitsN n) :
    weight a u + weight (opposite a) u = (n : ℚ) := by
  have h : weight (opposite a) u = weight a (-u) := by
    change (n : ℚ) - (((u : ZMod n) * ((n - a.val : ℕ) : ZMod n)).val : ℚ) =
      (n : ℚ) - ((-(u : ZMod n) * (a.val : ZMod n)).val : ℚ)
    rw [Nat.cast_sub (Finset.mem_Ico.mp a.property).2.le, ZMod.natCast_self, zero_sub,
      mul_neg, neg_mul]
  rw [h, weight_neg]

def weightMap (n : ℕ) [NeZero n] : (Grid n → ℚ) →ₗ[ℚ] (UnitsN n → ℚ) :=
  Matrix.toLin' (Matrix.of fun u a => weight a u)

theorem weightMap_apply (x : Grid n → ℚ) (u : UnitsN n) :
    weightMap n x u = ∑ a, weight a u * x a := rfl

theorem paired (f : LinearMap.range (weightMap n)) (u v : UnitsN n) :
    f.val u + f.val (-u) = f.val v + f.val (-v) := by
  obtain ⟨f, x, rfl⟩ := f
  simp only [weightMap_apply, ← Finset.sum_add_distrib, ← add_mul, weight_neg]

theorem ones_mem (hn : 2 < n) : (fun _ => (1 : ℚ)) ∈ LinearMap.range (weightMap n) := by
  have hw (a : Grid n) : weight a ∈ LinearMap.range (weightMap n) := by
    refine ⟨fun b => if a = b then 1 else 0, ?_⟩
    funext u
    simp [weightMap_apply]
  let a : Grid n := ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  have h := (weightMap n).range.smul_mem (n : ℚ)⁻¹
    ((weightMap n).range.add_mem (hw a) (hw (opposite a)))
  have he : (n : ℚ)⁻¹ • (weight a + weight (opposite a)) = fun _ => (1 : ℚ) := by
    funext u
    simp only [Pi.smul_apply, Pi.add_apply, weight_opposite, smul_eq_mul]
    exact inv_mul_cancel₀ (by positivity)
  rwa [he] at h

def posRep (u : UnitsN n) : Prop := (u : ZMod n).val < (-(u : ZMod n)).val

theorem neg_rep (hn : 2 < n) (u : UnitsN n) : posRep (-u) ↔ ¬posRep u := by
  have h : (u : ZMod n).val ≠ (-(u : ZMod n)).val := by
    intro he
    have he' : (u : ZMod n) = -(u : ZMod n) := by
      simpa only [ZMod.natCast_zmod_val] using congrArg (fun a : ℕ => (a : ZMod n)) he
    have h2 : ((2 : ℕ) : ZMod n) = 0 := by
      apply (u.mul_right_inj).mp
      rw [Nat.cast_ofNat, mul_two, mul_zero]
      exact eq_neg_iff_add_eq_zero.mp he'
    exact (not_le_of_gt hn) (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff _ _).mp h2))
  change (- (u : ZMod n)).val < (- -(u : ZMod n)).val ↔
    ¬ (u : ZMod n).val < (- (u : ZMod n)).val
  rw [neg_neg]
  omega

/-- The input here is precisely the odd spanning part of Lemma 2.1. -/
def OddSpan (n : ℕ) [NeZero n] : Prop :=
  ∀ g : UnitsN n → ℚ, (∀ u, g (-u) = -g u) → g ∈ LinearMap.range (weightMap n)

def charRank (n : ℕ) [NeZero n] : ℕ :=
  Module.finrank ℚ ((Grid n → ℚ) ⧸ LinearMap.ker (weightMap n))

theorem charRank_eq (hn : 2 < n) (ho : OddSpan n) :
    charRank n = 1 + n.totient / 2 := by
  classical
  let S := {u : UnitsN n // posRep u}
  let e : S ≃ {u : UnitsN n // ¬posRep u} :=
    { toFun := fun u => ⟨-u.val, fun h => (neg_rep hn _).mp h u.property⟩
      invFun := fun v => ⟨-v.val, (neg_rep hn _).mpr v.property⟩
      left_inv := fun u => Subtype.ext (neg_neg u.val)
      right_inv := fun v => Subtype.ext (neg_neg v.val) }
  have hc : Fintype.card S = n.totient / 2 := by
    have he := Fintype.card_congr e
    rw [Fintype.card_subtype_compl, ZMod.card_units_eq_totient] at he
    change Fintype.card S = n.totient - Fintype.card S at he
    omega
  let L : LinearMap.range (weightMap n) →ₗ[ℚ] (ℚ × (S → ℚ)) :=
    { toFun := fun f => (f.val 1 + f.val (-1), fun u => f.val u.val)
      map_add' := by
        intro f g
        apply Prod.ext
        · change (f.val 1 + g.val 1) + (f.val (-1) + g.val (-1)) =
            f.val 1 + f.val (-1) + (g.val 1 + g.val (-1))
          ring
        · rfl
      map_smul' := by
        intro c f
        apply Prod.ext
        · exact (mul_add c (f.val 1) (f.val (-1))).symm
        · rfl }
  have hi : Function.Injective L := by
    intro f g h
    have h1 : f.val 1 + f.val (-1) = g.val 1 + g.val (-1) := congrArg Prod.fst h
    have hs (u : UnitsN n) (hu : posRep u) : f.val u = g.val u :=
      congrFun (congrArg Prod.snd h) (⟨u, hu⟩ : S)
    apply Subtype.ext
    funext u
    by_cases hu : posRep u
    · exact hs u hu
    · exact add_right_cancel ((paired f u 1).trans (h1.trans
        ((paired g u 1).symm.trans (congrArg (g.val u + ·) (hs _ ((neg_rep hn u).mpr hu)).symm))))
  have hs : Function.Surjective L := by
    rintro ⟨c, y⟩
    let t : UnitsN n → ℚ := fun u => if h : posRep u then y ⟨u, h⟩ - c / 2 else 0
    let g : UnitsN n → ℚ := fun u => t u - t (-u)
    have hg := ho g (by intro u; simp [g])
    have hf := (weightMap n).range.add_mem
      ((weightMap n).range.smul_mem (c / 2) (ones_mem hn)) hg
    refine ⟨⟨_, hf⟩, ?_⟩
    apply Prod.ext
    · change (c / 2 * 1 + g 1) + (c / 2 * 1 + g (-1)) = c
      simp only [g, neg_neg]
      ring
    · funext u
      have hnu : ¬posRep (-u.val) := fun h => (neg_rep hn _).mp h u.property
      change (c / 2 * 1 + g u.val) = y u
      simp only [g, t, dif_pos u.property, dif_neg hnu]
      ring
  unfold charRank
  rw [(weightMap n).quotKerEquivRange.finrank_eq,
    (LinearEquiv.ofBijective L ⟨hi, hs⟩).finrank_eq, Module.finrank_prod,
    Module.finrank_pi, Module.finrank_self, hc]

end Weights

/-- The integral character kernel is saturated. Multiplication by any nonzero
    integer does not create a new relation, including at composite levels. -/
theorem kernel_saturated [NeZero n] (m : Grid n → ℤ) {b : ℤ} (hb : b ≠ 0) :
    weightMap n (fun a => ((b * m a : ℤ) : ℚ)) = 0 ↔
      weightMap n (fun a => (m a : ℚ)) = 0 := by
  have he : (fun a => ((b * m a : ℤ) : ℚ)) = (b : ℚ) • (fun a => (m a : ℚ)) := by
    funext a
    simp
  rw [he, map_smul, smul_eq_zero, or_iff_right (Int.cast_ne_zero.mpr hb)]

/-- Distinct valuations imply separation for every positive power. The map v
    only needs to be additive on powers of the specified finite family. -/
theorem separate_powers {K U ι : Type} [Field K]
    (z : ι → K) (v : K → U → ℤ) (w : ι → U → ℤ)
    (hw : Function.Injective w) {b : ℕ} (hb : 0 < b)
    (hv : ∀ i u, v (z i ^ b) u = (b : ℤ) * w i u) :
    Function.Injective (fun i => z i ^ b) := by
  intro i j h
  apply hw
  funext u
  apply mul_left_cancel₀ (show (b : ℤ) ≠ 0 by positivity)
  rw [← hv, ← hv, show z i ^ b = z j ^ b from h]

/-- Finite-support separation used in the Laurent polynomial proof of density.
    The valuation input and the group-theoretic identification are distinct. -/
theorem laurent_separation {K U : Type} [Field K] {m : ℕ}
    (z coeff : Fin m → K) (v : K → U → ℤ) (w : Fin m → U → ℤ)
    (hw : Function.Injective w) {b : ℕ} (hb : 0 < b)
    (hv : ∀ i u, v (z i ^ b) u = (b : ℤ) * w i u)
    (hz : ∀ k : Fin m, ∑ i, coeff i * (z i ^ b) ^ (k : ℕ) = 0) :
    coeff = 0 := by
  exact Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero (separate_powers z v w hw hb hv) hz

/- Proposition 4.7. Algebraic change of columns and reversal of comparison. -/

section MatrixField

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def entries (M : Matrix ι ι ℂ) : IntermediateField Qbar ℂ :=
  adjoin Qbar {x | ∃ i j, M i j = x}

omit [Fintype ι] [DecidableEq ι] in
theorem entry_mem (M : Matrix ι ι ℂ) (i j : ι) : M i j ∈ entries M :=
  subset_adjoin Qbar {x | ∃ k l, M k l = x} ⟨i, j, rfl⟩

theorem inv_entries_le (M : Matrix ι ι ℂ) (hM : IsUnit M.det) :
    entries M⁻¹ ≤ entries M := by
  let F := entries M
  let A : Matrix ι ι F := Matrix.of fun i j => ⟨M i j, entry_mem M i j⟩
  let σ : F →+* ℂ := F.val.toRingHom
  have hm : σ.mapMatrix A = M := by ext i j; rfl
  have hd : IsUnit A.det := by
    apply isUnit_iff_ne_zero.mpr
    intro h
    have hc := σ.map_det A
    rw [h, map_zero, hm] at hc
    exact hM.ne_zero hc.symm
  have hi : M⁻¹ = σ.mapMatrix A⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [← hm, ← map_mul, Matrix.mul_nonsing_inv A hd, map_one]
  apply adjoin_le_iff.mpr
  rintro _ ⟨i, j, rfl⟩
  rw [hi]
  exact (A⁻¹ i j).property

theorem inv_entries (M : Matrix ι ι ℂ) (hM : IsUnit M.det) :
    entries M⁻¹ = entries M := by
  apply le_antisymm (inv_entries_le M hM)
  have h := inv_entries_le M⁻¹ (Matrix.isUnit_nonsing_inv_det M hM)
  rwa [Matrix.nonsing_inv_nonsing_inv M hM] at h

theorem column_ne (M : Matrix ι ι ℂ) (hM : IsUnit M.det) (j : ι) :
    ∃ i, M i j ≠ 0 := by
  by_contra! he
  have h := congrArg (fun A : Matrix ι ι ℂ => A j j) (Matrix.nonsing_inv_mul M hM)
  simp [Matrix.mul_apply, he] at h

theorem entries_factor (M : Matrix ι ι ℂ) (B : Matrix ι ι Qbar) (z : ι → ℂ)
    (hM : IsUnit M.det) (hf : ∀ i j, M i j = (B i j : ℂ) * z j) :
    entries M = adjoin Qbar (Set.range z) := by
  let E := adjoin Qbar (Set.range z)
  apply le_antisymm
  · apply adjoin_le_iff.mpr
    rintro _ ⟨i, j, rfl⟩
    rw [hf]
    exact E.mul_mem (E.algebraMap_mem (B i j))
      (subset_adjoin Qbar _ (Set.mem_range_self j))
  · apply adjoin_le_iff.mpr
    rintro _ ⟨j, rfl⟩
    obtain ⟨i, hi⟩ := column_ne M hM j
    rw [hf] at hi
    have hb : (B i j : ℂ) ≠ 0 := left_ne_zero_of_mul hi
    have hz := (entries M).div_mem (entry_mem M i j) ((entries M).algebraMap_mem (B i j))
    change M i j / (B i j : ℂ) ∈ entries M at hz
    rwa [hf, mul_div_cancel_left₀ _ hb] at hz

end MatrixField

/- Proposition 4.7. The analytic generators include π and every numerator 1 ≤ a < n. -/

def powerField (n : ℕ) := adjoin Qbar (Set.range (@Z n))

def gridField (n : ℕ) := adjoin Qbar (insert (Real.pi : ℂ) (Set.range (@gamma n)))

theorem arg_opposite (a : Grid n) : arg (opposite a) = 1 - arg a := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr
    (lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ico.mp a.property).2).ne'
  change ((n - a.val : ℕ) : ℂ) / n = 1 - (a.val : ℂ) / n
  rw [Nat.cast_sub (Finset.mem_Ico.mp a.property).2.le]
  field_simp

theorem pi_from_pair (a : Grid n) :
    (Real.pi : ℂ) = gamma a * gamma (opposite a) * Complex.sin ((Real.pi : ℂ) * arg a) := by
  have hr : gamma a * gamma (opposite a) = (Real.pi : ℂ) /
      Complex.sin ((Real.pi : ℂ) * arg a) := by
    rw [gamma, gamma, arg_opposite, Complex.Gamma_mul_Gamma_one_sub]
  have hn : Complex.sin ((Real.pi : ℂ) * arg a) ≠ 0 := by
    intro he
    rw [he, div_zero] at hr
    exact mul_ne_zero (Complex.Gamma_ne_zero_of_re_pos (arg_pos a))
      (Complex.Gamma_ne_zero_of_re_pos (arg_pos (opposite a))) hr
  exact ((eq_div_iff hn).mp hr).symm

theorem sin_algebraic (a : Grid n) :
    Complex.sin ((Real.pi : ℂ) * arg a) ∈ algebraicClosure ℚ ℂ := by
  let q := (a.val : ℚ) / n
  have he : arg a = (q : ℂ) := by simp [arg, q]
  rw [mul_comm, he]
  exact mem_algebraicClosure_iff.mpr
    ((Complex.isAlgebraic_sin_rat_mul_pi q).extendScalars (Int.cast_injective (α := ℚ)))

theorem trdeg_le_closure {E F : IntermediateField Qbar ℂ}
    (he : E ≤ (algebraicClosure F ℂ).restrictScalars Qbar) :
    Algebra.trdeg Qbar E ≤ Algebra.trdeg Qbar F := by
  have hh := trdeg_le_of_injective (inclusion he) (inclusion_injective he)
  change Algebra.trdeg Qbar E ≤ Algebra.trdeg Qbar (algebraicClosure F ℂ) at hh
  rwa [← trdeg_add_eq Qbar F (A := ↥(algebraicClosure F ℂ)), trdeg_eq_zero (R := ↥F), add_zero] at hh

theorem grid_trdeg (hn : 2 < n) :
    Algebra.trdeg Qbar (gridField n) = Algebra.trdeg Qbar (powerField n) := by
  let F := powerField n
  let L := algebraicClosure F ℂ
  have hg (a : Grid n) : gamma a ∈ L := by
    have hp : Z a ∈ F := subset_adjoin Qbar _ (Set.mem_range_self a)
    have hL : Z a ∈ L := L.algebraMap_mem (⟨Z a, hp⟩ : F)
    exact mem_algebraicClosure_iff.mpr (IsAlgebraic.of_pow (show 0 < n by omega)
      (mem_algebraicClosure_iff.mp hL))
  apply le_antisymm
  · apply trdeg_le_closure
    apply adjoin_le_iff.mpr
    rintro _ (rfl | ⟨a, rfl⟩)
    · let a : Grid n := ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
      have hs : Complex.sin ((Real.pi : ℂ) * arg a) ∈ L :=
        (L.restrictScalars Qbar).algebraMap_mem
          (⟨Complex.sin ((Real.pi : ℂ) * arg a), sin_algebraic a⟩ : Qbar)
      rw [pi_from_pair a]
      exact L.mul_mem (L.mul_mem (hg a) (hg (opposite a))) hs
    · exact hg a
  · have h : powerField n ≤ gridField n := by
      apply adjoin_le_iff.mpr
      rintro _ ⟨a, rfl⟩
      exact (gridField n).pow_mem (subset_adjoin Qbar _ (Set.mem_insert_of_mem _
        (Set.mem_range_self a))) n
    exact trdeg_le_of_injective (inclusion h) (inclusion_injective h)

theorem gen_bound {r : ℕ} (y : Fin r → ℂ) :
    Algebra.trdeg Qbar (adjoin Qbar (Set.range y)) ≤ (r : Cardinal) := by
  rw [← trdeg_add_eq Qbar (Algebra.adjoin Qbar (Set.range y)),
    trdeg_eq_zero (R := ↥(Algebra.adjoin Qbar (Set.range y))), add_zero]
  rw [← MvPolynomial.aeval_range]
  let f := MvPolynomial.aeval (R := Qbar) y
  exact (trdeg_le_of_surjective f.rangeRestrict f.rangeRestrict_surjective).trans (by simp)

/-- Cleared relations supplied by the distribution calculation of Proposition 2.2.
    These relations imply the upper bound for transcendence degree. -/
def PowerRelations {r : ℕ} (I : Fin r → Grid n) : Prop :=
  ∀ a : Grid n, ∃ (d : ℕ) (c : Qbar) (m : Fin r → ℤ), 0 < d ∧
    Z a ^ d = (c : ℂ) * ∏ i, Z (I i) ^ m i

theorem power_to_family {r : ℕ} (I : Fin r → Grid n) (hr : PowerRelations I) :
    Algebra.trdeg Qbar (powerField n) ≤
      Algebra.trdeg Qbar (adjoin Qbar (Set.range (fun i => Z (I i)))) := by
  let F := adjoin Qbar (Set.range (fun i => Z (I i)))
  have he : powerField n ≤ (algebraicClosure F ℂ).restrictScalars Qbar := by
    apply adjoin_le_iff.mpr
    rintro _ ⟨a, rfl⟩
    obtain ⟨d, c, m, hd, h⟩ := hr a
    have hp : Z a ^ d ∈ F := by
      rw [h]
      apply F.mul_mem (F.algebraMap_mem c)
      exact F.prod_mem (fun i _ => zpow_mem (show Z (I i) ∈ F from subset_adjoin Qbar _ (Set.mem_range_self i)) (m i))
    have hL : Z a ^ d ∈ algebraicClosure F ℂ :=
      (algebraicClosure F ℂ).algebraMap_mem (⟨_, hp⟩ : F)
    exact mem_algebraicClosure_iff.mpr (IsAlgebraic.of_pow hd (mem_algebraicClosure_iff.mp hL))
  exact trdeg_le_closure he

theorem upper_from_relations {r : ℕ} (I : Fin r → Grid n) (hr : PowerRelations I) :
    Algebra.trdeg Qbar (powerField n) ≤ (r : Cardinal) :=
  (power_to_family I hr).trans (gen_bound (fun i => Z (I i)))

theorem indep_of_gen_lower {r : ℕ} (y : Fin r → ℂ)
    (hl : (r : Cardinal) ≤ Algebra.trdeg Qbar (adjoin Qbar (Set.range y))) :
    AlgebraicIndependent Qbar y := by
  let A := Algebra.adjoin Qbar (Set.range y)
  let v : Fin r → A := fun i => ⟨y i, Algebra.subset_adjoin (Set.mem_range_self i)⟩
  have he : Set.range v = (Subtype.val : A → ℂ) ⁻¹' (Set.range y) := by
    ext a
    constructor
    · rintro ⟨i, rfl⟩
      exact Set.mem_range_self i
    · rintro ⟨i, hi⟩
      exact ⟨i, Subtype.ext hi⟩
  have ha : Algebra.adjoin Qbar (Set.range v) = ⊤ := by
    rw [he]
    exact Algebra.adjoin_adjoin_coe_preimage
  let _ : Algebra.IsAlgebraic (Algebra.adjoin Qbar (Set.range v)) A := by
    refine ⟨fun x => ?_⟩
    exact isAlgebraic_algebraMap (⟨x, by rw [ha]; trivial⟩ : Algebra.adjoin Qbar (Set.range v))
  rw [← trdeg_add_eq Qbar (Algebra.adjoin Qbar (Set.range y)),
    trdeg_eq_zero (R := ↥(Algebra.adjoin Qbar (Set.range y))), add_zero] at hl
  have ht := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite Qbar v
    (by simpa using hl)
  exact ht.1.map' (f := A.val) Subtype.val_injective

/- Section 4.3, equation (4.5). An explicit interface for the geometric inputs.
   In particular P7.3 is a parameter of a theorem, never a global assumption. -/

def target (n : ℕ) := 1 + n.totient / 2

/-- Each comparison column lies on a line defined over the algebraic numbers.
    The basis on each line is arbitrary. Its scalar need not be algebraic. -/
def AlgebraicLines (M : Matrix (Grid n) (Grid n) ℂ) : Prop :=
  ∀ a, ∃ (v : Grid n → Qbar) (t : ℂ), ∀ i, M i a = (v i : ℂ) * t

/-- One common rational row on the normalized de Rham basis. The right hand
    side still involves the iterated beta product, before Gamma cancellation. -/
def PeriodRow (M : Matrix (Grid n) (Grid n) ℂ) (ζ : ℂ) : Prop :=
  ∃ e : Grid n → ℚ, ∀ a, (∑ i, (e i : ℂ) * M i a) = normalized ζ a

theorem factor_from_row (M : Matrix (Grid n) (Grid n) ℂ)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) (hlines : AlgebraicLines M) (hrow : PeriodRow M ζ) :
    ∃ B : Matrix (Grid n) (Grid n) Qbar, ∀ i a, M i a = (B i a : ℂ) * normalized ζ a := by
  obtain ⟨e, he⟩ := hrow
  have hc (a : Grid n) : ∃ w : Grid n → Qbar, ∀ i, M i a = (w i : ℂ) * normalized ζ a := by
    obtain ⟨v, t, h⟩ := hlines a
    let d : Qbar := ∑ i, (e i : Qbar) * v i
    have hd : (d : ℂ) = ∑ i, (e i : ℂ) * (v i : ℂ) := by
      let σ := (algebraicClosure ℚ ℂ).val
      change σ (∑ i, (e i : Qbar) * v i) = _
      simp only [map_sum, map_mul, map_ratCast]
      rfl
    have ht : (d : ℂ) * t = normalized ζ a := by
      rw [hd, Finset.sum_mul, ← he a]
      exact Finset.sum_congr rfl (fun i _ => by rw [h, mul_assoc])
    have hn : (d : ℂ) ≠ 0 := by
      intro h0
      rw [h0, zero_mul, normalized_eq hζ] at ht
      exact Z_ne_zero a ht.symm
    refine ⟨fun i => v i / d, fun i => ?_⟩
    have hv : ((v i / d : Qbar) : ℂ) = (v i : ℂ) / (d : ℂ) :=
      map_div₀ (algebraicClosure ℚ ℂ).val _ _
    rw [h, hv, ← ht, ← mul_assoc, div_mul_cancel₀ _ hn]
  choose w hw using hc
  exact ⟨Matrix.of fun i a => w a i, fun i a => hw a i⟩

theorem periodField_eq (M : Matrix (Grid n) (Grid n) ℂ)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n)
    (hM : IsUnit M.det) (hlines : AlgebraicLines M) (hrow : PeriodRow M ζ) :
    entries M⁻¹ = powerField n := by
  obtain ⟨B, hcoord⟩ := factor_from_row M hζ hlines hrow
  rw [inv_entries M hM]
  apply entries_factor M B Z hM
  exact fun i a => (hcoord i a).trans (congrArg ((B i a : ℂ) * ·) (normalized_eq hζ a))

/-- The equivalence of (1) and (3) of Proposition 4.7. The algebraic locus, (2),
    is not modeled. The integer dG denotes the dimension of the connected group. -/
theorem matrix_iff [NeZero n] (hn : 2 < n) (ho : OddSpan n)
    (I : Fin (target n) → Grid n) (hr : PowerRelations I)
    (M : Matrix (Grid n) (Grid n) ℂ)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) (hM : IsUnit M.det)
    (hlines : AlgebraicLines M) (hrow : PeriodRow M ζ)
    (dG : ℕ) (hgroup : dG = charRank n) :
    Algebra.trdeg Qbar (gridField n) = (target n : Cardinal) ↔
      (dG : Cardinal) ≤ Algebra.trdeg Qbar (entries M⁻¹) := by
  rw [periodField_eq M hζ hM hlines hrow, grid_trdeg hn, hgroup, charRank_eq hn ho]
  exact ⟨fun h => h.ge, fun h => le_antisymm (upper_from_relations I hr) h⟩

/-- Conditional full-grid dimension and independence of the supplied family.
    No summand, odd spanning, cleared relations, Galois identification or
    external period estimate is constructed implicitly. -/
theorem conditional_full_grid [NeZero n] (hn : 2 < n) (ho : OddSpan n)
    (I : Fin (target n) → Grid n) (hr : PowerRelations I)
    (M : Matrix (Grid n) (Grid n) ℂ)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) (hM : IsUnit M.det)
    (hlines : AlgebraicLines M) (hrow : PeriodRow M ζ)
    (dG : ℕ) (hgroup : dG = charRank n)
    (hP73 : (dG : Cardinal) ≤ Algebra.trdeg Qbar (entries M⁻¹)) :
    Algebra.trdeg Qbar (gridField n) = ((1 + n.totient / 2 : ℕ) : Cardinal) ∧
      AlgebraicIndependent Qbar (fun i => Z (I i)) := by
  have he := (matrix_iff hn ho I hr M hζ hM hlines hrow dG hgroup).mpr hP73
  refine ⟨he, indep_of_gen_lower _ ?_⟩
  rw [grid_trdeg hn] at he
  exact he.ge.trans (power_to_family I hr)

/- Four independent real inequalities. These lemmas are separate from the period argument. -/

theorem six_gap (q : ℝ) (hq : 6 ≤ q) : 2 * q < q ^ Real.sqrt 2 := by
  have hq0 : 1 < q := by linarith
  have hs : (7 : ℝ) < Real.sqrt 2 * 5 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have hp : (2 * q) ^ 5 < q ^ 7 := by
    rw [mul_pow, show (7 : ℕ) = 2 + 5 from rfl, pow_add]
    exact mul_lt_mul_of_pos_right (by nlinarith) (by positivity)
  apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by decide : (5 : ℕ) ≠ 0)).mp
  refine hp.trans ?_
  rw [← Real.rpow_mul_natCast (by positivity), ← Real.rpow_natCast q 7]
  exact Real.rpow_lt_rpow_of_exponent_lt hq0 (by norm_num; exact hs)

theorem bit_floor {m a : ℕ} (hm : 0 < m)
    (h : Real.sqrt 2 * (m : ℝ) ≤ a + 1) :
    ⌊Real.sqrt 2 * (m : ℝ)⌋₊ ≤ a := by
  have he := (irrational_sqrt_two.mul_natCast hm.ne').ne_nat (a + 1)
  push_cast at he
  have ht : Real.sqrt 2 * (m : ℝ) < ((a + 1 : ℕ) : ℝ) := by
    push_cast
    exact lt_of_le_of_ne h he
  exact Nat.le_of_lt_succ ((Nat.floor_lt (by positivity)).mpr ht)

theorem bit_three {a : ℕ} (h : Real.sqrt 2 * (3 : ℝ) ≤ a + 1) : 3 < a := by
  have hs : (4 : ℝ) < Real.sqrt 2 * 3 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have ha : (3 : ℝ) < a := by linarith
  exact_mod_cast ha

theorem rank_budget_gap :
    Real.sqrt 10 + 1 / Real.sqrt 2 + 2 * Real.sqrt 2 / 24 < 4 := by
  have h1 : Real.sqrt 10 < 317 / 100 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have h2 : Real.sqrt 2 < 71 / 50 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have he : 1 / Real.sqrt 2 = Real.sqrt 2 / 2 := by
    field_simp
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [he]
  linarith

/- Public audit of the hypotheses and kernel dependencies. -/
#check matrix_iff
#check conditional_full_grid
#print axioms arg_pos
#print axioms gamma_shift
#print axioms dirichlet_eval
#print axioms dirichlet_grid
#print axioms rowPoly_identity
#print axioms rowPoly_root
#print axioms normalized_eq
#print axioms dirichlet_quotient
#print axioms Z_ne_zero
#print axioms rowPoly_coefficients
#print axioms rational_scale
#print axioms cycle_differences
#print axioms weight_neg
#print axioms weight_opposite
#print axioms weightMap_apply
#print axioms paired
#print axioms ones_mem
#print axioms neg_rep
#print axioms charRank_eq
#print axioms kernel_saturated
#print axioms separate_powers
#print axioms laurent_separation
#print axioms entry_mem
#print axioms inv_entries_le
#print axioms inv_entries
#print axioms column_ne
#print axioms entries_factor
#print axioms arg_opposite
#print axioms pi_from_pair
#print axioms sin_algebraic
#print axioms trdeg_le_closure
#print axioms grid_trdeg
#print axioms gen_bound
#print axioms power_to_family
#print axioms upper_from_relations
#print axioms indep_of_gen_lower
#print axioms factor_from_row
#print axioms periodField_eq
#print axioms matrix_iff
#print axioms conditional_full_grid
#print axioms six_gap
#print axioms bit_floor
#print axioms bit_three
#print axioms rank_budget_gap

end LangRohrlich
end
