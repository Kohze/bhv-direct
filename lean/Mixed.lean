import ShiftedCore
open Set Filter MeasureTheory Metric
open scoped ENNReal NNReal Topology
noncomputable section
namespace Shifted

/-- Exponents are extended nonnegative reals. The integer witness realizes
the nearest-integer inequality without having to choose a tie convention. -/
def Often (x : ℝ) (w : ℕ → ℝ) (v : ℝ) : Prop :=
  ∀ L : ℕ, ∃ q : ℕ, L ≤ q ∧ 0 < q ∧
    ∃ a : ℤ, (q : ℝ) ^ v * (w q * |(q : ℝ) * x - a|) ≤ 1

def exponent (x : ℝ) (w : ℕ → ℝ) : ℝ≥0∞ :=
  ⨆ v : ℝ, ⨆ _ : Often x w v, ENNReal.ofReal v

def weight (p : ℕ) (y : ℤ) (q : ℕ) : ℝ :=
  (padicNorm p (↑((q : ℤ) - y) : ℚ) : ℝ)

def ordinary (x : ℝ) := exponent x (fun _ => 1)
def mixed (p : ℕ) (x : ℝ) := exponent x (weight p 0)

theorem weight_nonneg (p : ℕ) (y : ℤ) (q : ℕ) : 0 ≤ weight p y q := by
  unfold weight
  exact_mod_cast padicNorm.nonneg _

theorem hit_weight {p q : ℕ} (hp : p.Prime) {y : ℤ} {δ : ℝ} (h : Hit p y δ q) :
    (q : ℝ) ^ δ * weight p y q ≤ 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨k,hk,hpow⟩ := h
  have hn := (padicNorm.dvd_iff_norm_le (p := p)).mp hk
  rw [zpow_neg, zpow_natCast] at hn
  have hn' : weight p y q ≤ ((p : ℝ)^k)⁻¹ := by
    unfold weight
    have hnR := (Rat.cast_le (K := ℝ)).mpr hn
    simpa only [Rat.cast_inv, Rat.cast_pow, Rat.cast_natCast] using hnR
  have pp : (0 : ℝ) < p := by exact_mod_cast hp.pos
  calc
    _ ≤ (p : ℝ)^k * ((p : ℝ)^k)⁻¹ :=
      mul_le_mul (by simpa using hpow) hn' (weight_nonneg _ _ _) (by positivity)
    _ = _ := mul_inv_cancel₀ (by positivity)

theorem forbid {v x : ℝ} (hx : Bad x) (hv : 1 < v) :
    ¬ Often x (fun _ => 1) v := by
  rintro h
  obtain ⟨c,hc,hl⟩ := hx.2
  have tend : Tendsto (fun q : ℕ => (q : ℝ) ^ (v-1)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hv)).comp tendsto_natCast_atTop_atTop
  obtain ⟨L,hL⟩ := eventually_atTop.1 (tend.eventually (eventually_gt_atTop (1/c)))
  obtain ⟨q,hq,hp,a,ha⟩ := h L
  have h1 := (div_lt_iff₀ hc).mp (hL q hq)
  have h2 := mul_le_mul_of_nonneg_left (hl q hp a) (by positivity : 0 ≤ (q : ℝ)^(v-1))
  have he : (q : ℝ) ^ (v-1) * q = (q : ℝ)^v := by
    rw [← Real.rpow_add_one (by positivity : (q : ℝ) ≠ 0), sub_add_cancel]
  rw [← mul_assoc, he] at h2
  rw [one_mul] at ha
  exact (not_lt_of_ge (h2.trans ha)) h1

theorem ordinary_eq {b : ℕ} {y : ℤ} {δ x : ℝ} (hx : x ∈ target b y δ) :
    ordinary x = 1 := by
  apply le_antisymm
  · apply iSup_le
    intro v
    apply iSup_le
    intro h
    exact ENNReal.ofReal_le_one.mpr (le_of_not_gt fun hv => forbid hx.1 hv h)
  · have h : Often x (fun _ => 1) 1 := by
      intro L
      obtain ⟨q,hq,hp,hc,_⟩ := hx.2 L
      obtain ⟨a,ha⟩ := convergent_bound (by omega) hc
      refine ⟨q,hq,by omega,a,?_⟩
      simpa using residual (by omega) ha
    exact le_iSup₂_of_le 1 h (by simp)


theorem shifted_often {p : ℕ} (hp : p.Prime) {y : ℤ} {δ x : ℝ} (hx : x ∈ target p y δ) :
    Often x (weight p y) (1+δ) := by
  intro L
  obtain ⟨q,hq,hp',hc,hit⟩ := hx.2 L
  have hpos : 0 < q := by omega
  obtain ⟨a,ha⟩ := convergent_bound hpos hc
  refine ⟨q,hq,hpos,a,?_⟩
  rw [Int.cast_natCast, Real.rpow_add (by positivity : 0 < (q:ℝ)), Real.rpow_one]
  calc
    _ = ((q:ℝ)^δ * weight p y q) * ((q:ℝ)*|(q:ℝ)*x - a|) := by ring
    _ ≤ 1 * 1 := mul_le_mul (hit_weight hp hit) (residual hpos ha) (by positivity) zero_le_one
    _ = _ := one_mul _

def allPrimes (x : ℝ) : ℝ≥0∞ := ⨅ p : ℕ, ⨅ _ : p.Prime, mixed p x
def strictSet (p : ℕ) := {x : ℝ | ordinary x < mixed p x}
def strongSet := {x : ℝ | Bad x ∧ ordinary x = 1 ∧ 1 < allPrimes x}

theorem mixed_lower {p : ℕ} (hp : p.Prime) {δ x : ℝ} (hx : x ∈ target p 0 δ) :
    ENNReal.ofReal (1 + δ) ≤ mixed p x :=
  le_iSup₂_of_le (1+δ) (shifted_often hp hx) le_rfl

theorem uniform_lower {δ x : ℝ} (hx : x ∈ simultaneous δ) :
    ENNReal.ofReal (1+δ) ≤ allPrimes x :=
  le_iInf₂ fun p hp => mixed_lower hp (hx p hp.two_le 0)

theorem simultaneous_strong {δ : ℝ} (hd : 0 < δ) : simultaneous δ ⊆ strongSet := by
  intro x hx
  have h := hx 2 le_rfl 0
  exact ⟨h.1, ordinary_eq h, (ENNReal.one_lt_ofReal.mpr (by linarith : 1 < 1+δ)).trans_le
    (uniform_lower hx)⟩

theorem strong_strict {p : ℕ} (hp : p.Prime) : strongSet ⊆ strictSet p := by
  rintro x ⟨_,ho,h⟩
  change ordinary x < mixed p x
  rw [ho]
  exact h.trans_le (iInf₂_le p hp)

#print axioms Shifted.ordinary_eq
#print axioms Shifted.shifted_often
#print axioms Shifted.simultaneous_strong
#print axioms Shifted.strong_strict
end Shifted
