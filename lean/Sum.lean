import Specs
import Mathlib.Analysis.Normed.Ring.InfiniteSum

open Set Filter MeasureTheory Metric Shifted
open scoped ENNReal NNReal Topology
noncomputable section
namespace Direct

private lemma block_power {b : ℝ} (hb : 0 < b) (s : ℝ) (k : ℕ) :
    (b ^ (1 + s)) ^ k = b ^ k * (b ^ k) ^ s := by
  rw [Real.rpow_add hb, Real.rpow_one, mul_pow, ← Real.rpow_mul_natCast hb.le,
    mul_comm s, Real.rpow_natCast_mul hb.le]

/-- On each dyadic block [2^k, 2^(k+1)), bound all terms by the first one. -/
private lemma nat_power_sum {s : ℝ} (hs : s < -1) :
    Summable (fun n : ℕ => (n : ℝ) ^ s) := by
  let r := (2 : ℝ) ^ (1 + s)
  have hr : 0 ≤ r := by unfold r; positivity
  have hgeo := summable_geometric_of_lt_one hr
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  have hdyad (k : ℕ) : ∑ n ∈ Finset.range (2 ^ k), (n : ℝ) ^ s ≤
      (0 : ℝ) ^ s + ∑ i ∈ Finset.range k, r ^ i := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Nat.mul_two, Finset.sum_range_add, Finset.sum_range_succ, ← add_assoc]
      refine add_le_add ih ?_
      calc
        _ ≤ ∑ _n ∈ Finset.range (2 ^ k), ((2 : ℝ) ^ k) ^ s := by
          refine Finset.sum_le_sum fun n _ => ?_
          apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by linarith)
          simp
        _ = r ^ k := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          simp [r, block_power (by norm_num : (0 : ℝ) < 2)]
  refine summable_of_sum_range_le (c := (0 : ℝ) ^ s + ∑' i : ℕ, r ^ i)
    (fun _ => by positivity) (fun n => ?_)
  refine le_trans ?_ ((hdyad n).trans (add_le_add_right
    (hgeo.sum_le_tsum (Finset.range n) (fun i _ => pow_nonneg hr i)) _))
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.lt_two_pow_self (n := n)).le) (fun _ _ _ => by positivity)

/-- Writing q = p^k u gives an injective map into ℕ × ℕ, also at q = 0.
The product of a geometric series in k and a p-series in u suffices. -/
private lemma valuation_power_sum {p : ℕ} (hp : p.Prime) {s : ℝ} (hs : s < -1) :
    Summable (fun q : ℕ => (p : ℝ) ^ padicValNat p q * (q : ℝ) ^ s) := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  let split (q : ℕ) := (padicValNat p q, q / p ^ padicValNat p q)
  have hrec : Function.LeftInverse (fun z : ℕ × ℕ => p ^ z.1 * z.2) split :=
    fun _ => Nat.mul_div_cancel' pow_padicValNat_dvd
  have hgeo := summable_geometric_of_lt_one (r := (p : ℝ) ^ (1 + s)) (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg hp' (by linarith))
  have hprod := hgeo.mul_of_nonneg (nat_power_sum hs)
    (fun _ => by simp only [Pi.zero_apply]; positivity)
    (fun _ => by simp only [Pi.zero_apply]; positivity)
  refine (hprod.comp_injective hrec.injective).congr fun q => ?_
  have hq : (p : ℝ) ^ (split q).1 * ((split q).2 : ℝ) = q := by
    exact_mod_cast hrec q
  change ((p : ℝ) ^ (1 + s)) ^ (split q).1 * ((split q).2 : ℝ) ^ s =
    (p : ℝ) ^ (split q).1 * (q : ℝ) ^ s
  rw [block_power (by linarith : 0 < (p : ℝ)), mul_assoc,
    ← Real.mul_rpow (by positivity) (by positivity), hq]

theorem cost_summable {p : ℕ} (hp : p.Prime) {δ a v : ℝ} (hv : a + 1 < v)
    (hd : a + 4 * δ < v) : Summable (Cost p δ a v) := by
  have h₁ := nat_power_sum (s := a - v) (by linarith)
  have h₂ := valuation_power_sum hp (s := a + 4 * δ - 1 - v) (by linarith)
  exact (h₁.add h₂).mul_left 256

#print axioms cost_summable
end Direct
