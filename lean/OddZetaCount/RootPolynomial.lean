import OddZetaCount.BinomialKernel

/-! # Polynomial attached to an integer vector of quotient coordinates -/

noncomputable section
set_option autoImplicit false
namespace OddZetaCount.FixedSpan
open Polynomial

/-- The parameter D here is the number of even degree steps.
The actual degree bound is 2*D. -/
def rootPolynomial {u D : ℕ} (n : ℕ)
    (e : Fin (u*(D+1)) ≃ Fin u × Fin (D+1)) (V : ℕ → Fin u → ℤ)
    (x : Fin (u*(D+1)) → ℤ) (b : ℕ) : ℚ[X] :=
  ∑ j, C ((V b (e j).1 : ℚ) * x j) * basisE n (2*(e j).2.val)

end OddZetaCount.FixedSpan
