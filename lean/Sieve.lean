import Specs
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
open Set Filter MeasureTheory Metric Shifted
open scoped ENNReal NNReal Topology
noncomputable section
namespace Direct

/-- Only Lebesgue measure on parameter space is used. Even the bad sets
in that space can be treated by outer measure. -/
theorem sieve {F : ℝ → ℝ} {v : ℝ} {cost : ℕ → ℝ} (hc : Summable cost)
    (h : ∀ᶠ q : ℕ in atTop, volume (event F v q) ≤ ENNReal.ofReal (cost q)) :
    ∃ S : Set ℝ, S ⊆ Icc (0:ℝ) 1 ∧ volume S ≠ 0 ∧
      ∀ t ∈ S, ordinary (F t) ≤ ENNReal.ofReal v := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  let A (q : ℕ) := if N ≤ q then event F v q else ∅
  have ht : ∑' q, volume (A q) ≠ ∞ := by
    refine ne_of_lt (lt_of_le_of_lt (ENNReal.tsum_le_tsum (g := fun n =>
      ENNReal.ofReal (cost n)) ?_) (lt_top_iff_ne_top.mpr hc.tsum_ofReal_ne_top))
    intro n
    by_cases hn : N ≤ n
    · simpa [A,hn] using hN n hn
    · simp [A,hn]
  let B := {t | ¬ (∀ᶠ q : ℕ in atTop, t ∉ A q)}
  have hB : volume B = 0 := ae_iff.mp (ae_eventually_notMem ht)
  refine ⟨Icc (0:ℝ) 1 \ B, sdiff_subset, ?_, ?_⟩
  · rw [measure_sdiff_null hB,Real.volume_Icc]
    norm_num
  rintro t ⟨ht1,ht2⟩
  have havoid : ∀ᶠ q : ℕ in atTop, t ∉ A q := not_not.mp ht2
  obtain ⟨K,hK⟩ := eventually_atTop.1 havoid
  apply iSup_le
  intro w
  apply iSup_le
  intro ho
  apply ENNReal.ofReal_le_ofReal
  by_contra! hlt
  obtain ⟨q,hq,hpos,z,hz⟩ := ho (max N K)
  rw [one_mul] at hz
  have hu : (1:ℝ) ≤ q := by exact_mod_cast hpos
  have hbad := hK q (by omega)
  rw [show A q = event F v q by simp [A, show N ≤ q by omega]] at hbad
  exact hbad ⟨ht1,z,(mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le hu hlt.le) (abs_nonneg _)).trans hz⟩

theorem prime_approx {p : ℕ} (hp : p.Prime) {δ x : ℝ}
    (h : ∀ L : ℕ, ∃ n : ℕ, L ≤ p^n ∧ ∃ j : ℕ,
      |x - (j:ℝ)/(↑(p^n:ℕ):ℝ)| ≤ 1 / ((↑(p^n:ℕ):ℝ) * (↑(p^n:ℕ):ℝ)^δ)) :
    ENNReal.ofReal (1+δ) ≤ mixed p x := by
  have ho : Often x (weight p 0) (1+δ) := by
    intro L
    obtain ⟨n,hn,j,hj⟩ := h L
    let q := p^n
    have hq : 0 < q := pow_pos hp.pos _
    have hqr : (0:ℝ) < q := by exact_mod_cast hq
    have hi : Hit p 0 1 q := ⟨n,by simp [q],by simp [q]⟩
    have hw := hit_weight hp hi
    rw [Real.rpow_one] at hw
    refine ⟨q,hn,hq,j,?_⟩
    rw [Int.cast_natCast, Real.rpow_add hqr, Real.rpow_one]
    have he : (q:ℝ)*x - j = (q:ℝ)*(x-(j:ℝ)/q) := by field_simp
    have ha : (q:ℝ)^δ * |(q:ℝ)*x - j| ≤ 1 := by
      rw [he,abs_mul,abs_of_pos hqr]
      have hh := (le_div_iff₀ (by positivity : 0 < (q:ℝ)*(q:ℝ)^δ)).mp hj
      convert hh using 1
      ring
    calc
      _ = ((q:ℝ) * weight p 0 q) * ((q:ℝ)^δ * |(q:ℝ)*x-j|) := by ring
      _ ≤ 1*1 := mul_le_mul hw ha (by positivity) zero_le_one
      _ = 1 := by norm_num
  exact le_iSup₂_of_le _ ho le_rfl

#print axioms Direct.sieve
#print axioms Direct.prime_approx
end Direct
