import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

/-!
Finite quotient interface for the residue obstruction used in Section 2.

The statement is intentionally elementary: if a residue is the identity
modulo `m`, every natural power has the same residue.  The companion set
theorem packages this as containment of the power-generated residue set.
This is the finite algebraic part that can later be combined with a
separate arithmetic argument producing suitable moduli.
-/

namespace FinitePowerObstruction

def powerResidues (p m : ℕ) : Set ℕ :=
  {r | ∃ k : ℕ, p ^ k % m = r}

theorem pow_mod_eq_one_of_mod_eq_one (p m k : ℕ) (hp : p % m = 1) :
    p ^ k % m = 1 % m := by
  induction k with
  | zero => simp
  | succ k ih =>
      simp [pow_succ, Nat.mul_mod, ih, hp]

theorem power_residues_subset_singleton (p m : ℕ) (hp : p % m = 1) :
    powerResidues p m ⊆ {1 % m} := by
  intro r hr
  rcases hr with ⟨k, hk⟩
  have hpow : p ^ k % m = 1 % m := pow_mod_eq_one_of_mod_eq_one p m k hp
  simp only [Set.mem_singleton_iff]
  exact hk ▸ hpow

theorem residue_not_generated (p m r : ℕ) (hp : p % m = 1)
    (hr : r ≠ 1 % m) : r ∉ powerResidues p m := by
  intro h
  have hsubset := power_residues_subset_singleton p m hp h
  exact hr (by simpa only [Set.mem_singleton_iff] using hsubset)

theorem mod_three_instance (p : ℕ) (_hp : Nat.Prime p) (hmod : p % 3 = 1) :
    2 ∉ powerResidues p 3 := by
  apply residue_not_generated p 3 2 hmod
  norm_num

end FinitePowerObstruction

#print axioms FinitePowerObstruction.pow_mod_eq_one_of_mod_eq_one
#print axioms FinitePowerObstruction.power_residues_subset_singleton
#print axioms FinitePowerObstruction.residue_not_generated
#print axioms FinitePowerObstruction.mod_three_instance
