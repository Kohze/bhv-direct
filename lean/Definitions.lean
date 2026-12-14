import Mixed
import Mathlib.Algebra.Order.Round
open Set Filter MeasureTheory Metric Shifted
open scoped ENNReal NNReal Topology
noncomputable section
namespace Direct

/-- Distance to a nearest integer. This uses the standard rounding function. -/
def nearest (t : ℝ) : ℝ := |t - round t|

/-- Supremum of exponents with infinitely many positive denominators.
The extended nonnegative range allows infinite exponents. -/
def tau (w : ℕ → ℝ) (x : ℝ) : ℝ≥0∞ :=
  sSup (ENNReal.ofReal '' {v : ℝ | {q : ℕ | 0 < q ∧
    w q * nearest ((q:ℝ)*x) ≤ (q:ℝ)^(-v)}.Infinite})

theorem membership_iff (x v : ℝ) (w : ℕ → ℝ) (hw : ∀ q, 0 ≤ w q) :
    Often x w v ↔ {q : ℕ | 0 < q ∧ w q * nearest ((q:ℝ)*x) ≤ (q:ℝ)^(-v)}.Infinite := by
  constructor
  · intro h
    apply Set.infinite_of_forall_exists_gt
    intro L
    obtain ⟨q,hq,hp,a,ha⟩ := h (L+1)
    refine ⟨q,⟨hp,?_⟩,hq⟩
    rw [Real.rpow_neg (by positivity), ← one_div,le_div_iff₀ (by positivity),mul_comm]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (round_le _ a) (hw q)) (by positivity)).trans ha
  · intro h L
    obtain ⟨q,⟨hp,ha⟩,hq⟩ := h.exists_gt L
    refine ⟨q,hq.le,hp,round ((q:ℝ)*x),?_⟩
    rw [Real.rpow_neg (by positivity), ← one_div,le_div_iff₀ (by positivity),mul_comm] at ha
    exact ha

theorem tau_eq (w : ℕ → ℝ) (hw : ∀ q, 0 ≤ w q) (x : ℝ) :
    tau w x = exponent x w := by
  unfold tau exponent
  rw [sSup_image]
  simp only [Set.mem_ofPred_eq,membership_iff x _ w hw]

theorem classical_eq (x : ℝ) : tau (fun _ => 1) x = ordinary x :=
  tau_eq _ (fun _ => zero_le_one) x

theorem padic_eq (p : ℕ) (x : ℝ) :
    tau (fun q : ℕ => (padicNorm p (q : ℚ) : ℝ)) x = mixed p x := by
  have hw : (fun q : ℕ => (padicNorm p (q : ℚ) : ℝ)) = weight p 0 := by
    funext q
    simp [weight]
  rw [hw]
  exact tau_eq _ (weight_nonneg p 0) _

#print axioms Direct.padic_eq
#print axioms Direct.classical_eq
end Direct
