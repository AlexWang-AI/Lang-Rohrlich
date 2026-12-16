import Mathlib.NumberTheory.JacobiSum.Basic

/-!
Thin adapters for the finite-field Jacobi-sum identities already proved in Mathlib.

The current Google formal-papers `GaussJacobi.lean` was reviewed as a higher-level
reference. It targets Lean 4.36.0 and depends on PaperLib, so this file keeps the
Lean 4.33.0 project on its existing Mathlib dependency instead of importing that
incompatible package.
-/

namespace LangRohrlich.JacobiCore

theorem gauss_jacobi_product {F F' : Type*} [Fintype F] [Field F] [Field F']
    {χ φ : MulChar F F'} (hχφ : χ * φ ≠ 1) (ψ : AddChar F F') :
    gaussSum (χ * φ) ψ * jacobiSum χ φ =
      gaussSum χ ψ * gaussSum φ ψ := by
  exact jacobiSum_mul_nontrivial hχφ ψ

theorem jacobi_sum_gauss_ratio {F F' : Type*} [Fintype F] [Field F] [Field F']
    (hcard : (Fintype.card F : F') ≠ 0)
    {χ φ : MulChar F F'} (hχφ : χ * φ ≠ 1)
    {ψ : AddChar F F'} (hψ : ψ.IsPrimitive) :
    jacobiSum χ φ =
      gaussSum χ ψ * gaussSum φ ψ / gaussSum (χ * φ) ψ := by
  exact jacobiSum_eq_gaussSum_mul_gaussSum_div_gaussSum hcard hχφ hψ

end LangRohrlich.JacobiCore

#print axioms LangRohrlich.JacobiCore.gauss_jacobi_product
#print axioms LangRohrlich.JacobiCore.jacobi_sum_gauss_ratio
