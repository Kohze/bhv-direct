import Specs
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Data.Nat.ModEq
open Set Filter MeasureTheory Metric Shifted
open scoped ENNReal NNReal Topology
noncomputable section
namespace Direct

/-- The determinant fixes the residue of j modulo M/gcd(M,q).
The quotient then singles out j, including the endpoint M. -/
private theorem same_pair {q M j j' : ℕ} {z z' : ℤ} (hm : 0 < M)
    (hr : (q : ℤ)*j - M*z = (q : ℤ)*j' - M*z')
    (hk : j / (M / M.gcd q) = j' / (M / M.gcd q)) :
    j = j' ∧ z = z' := by
  have he : q*j ≡ q*j' [MOD M] := by
    rw [Nat.modEq_iff_dvd]
    push_cast
    exact ⟨z' - z, by linarith⟩
  have hh : j % (M / M.gcd q) = j' % (M / M.gcd q) :=
    he.cancel_left_div_gcd hm
  have hj : j = j' := by
    have hh' := Nat.mod_add_div j (M / M.gcd q)
    rw [hh, hk, Nat.mod_add_div] at hh'
    exact hh'.symm
  subst j'
  exact ⟨rfl, mul_left_cancel₀ (by exact_mod_cast hm.ne' : (M : ℤ) ≠ 0)
    (by linarith)⟩

private theorem finite_diam_bound {ι : Type} (s : Finset ι) (V : ι → Set ℝ)
    {D : ℝ}
    (h : ∀ i, ∀ t ∈ V i, ∀ u ∈ V i, |t-u| ≤ D) :
    volume (⋃ i ∈ s, V i) ≤ ENNReal.ofReal ((s.card : ℝ) * (2*D)) := by
  refine (measure_biUnion_finset_le s V).trans ?_
  have step (i : ι) : volume (V i) ≤ ENNReal.ofReal (2*D) := by
    rcases (V i).eq_empty_or_nonempty with hem | ⟨x,hx⟩
    · simp [hem]
    have hs : V i ⊆ Icc (x - D) (x + D) := by
      intro t ht
      obtain ⟨h₁,h₂⟩ := abs_le.mp (h i t ht x hx)
      exact ⟨by linarith, by linarith⟩
    exact (measure_mono hs).trans_eq (by rw [Real.volume_Icc, show x+D-(x-D) = 2*D by ring])
  refine (Finset.sum_le_sum (s := s) fun i _ => step i).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg s.card), ENNReal.ofReal_natCast]

private theorem index_size (R : ℝ) (hr : 0 ≤ R) {g : ℕ} (hg : 0 < g) :
    let N := ⌊R / (g:ℝ)⌋
    (((Finset.Icc (-N) N ×ˢ Finset.range (g + 1)).card : ℕ) : ℝ) ≤
      4*R + 2*g := by
  intro N
  have hN : 0 ≤ N := Int.floor_nonneg.mpr (by positivity)
  have hN' : (N:ℝ) ≤ R / g := Int.floor_le _
  have g₁ : (1:ℝ) ≤ g := by exact_mod_cast hg
  rw [Finset.card_product, Int.card_Icc, Finset.card_range, Nat.cast_mul,
    ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
  push_cast
  calc
    _ ≤ (2 * (R/g) + 1) * (2*g) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    _ = _ := by field_simp; ring

/-- A determinant in [-R,R] is a multiple of g, giving at most 2R/g + 1 choices.
The second index has at most g + 1 choices. Subadditivity suffices even for
nonmeasurable cells. -/
private theorem count_cells {q M : ℕ} (hm : 0 < M) (U : ℕ → ℤ → Set ℝ)
    {R D : ℝ} (hr : 0 ≤ R) (hd : 0 ≤ D)
    (hdiam : ∀ j z, ∀ t ∈ U j z, ∀ u ∈ U j z, |t-u| ≤ D)
    {E : Set ℝ} (he : ∀ t ∈ E, ∃ (j : ℕ) (z : ℤ),
      j ≤ M ∧ |(q:ℝ)*j - M*z| ≤ R ∧ t ∈ U j z) :
    volume E ≤ ENNReal.ofReal ((4*R + 2*M.gcd q) * (2*D)) := by
  let g := M.gcd q
  have hg : 0 < g := Nat.gcd_pos_of_pos_left q hm
  let N := ⌊R / (g:ℝ)⌋
  let s := Finset.Icc (-N) N ×ˢ Finset.range (g + 1)
  let V : ℤ × ℕ → Set ℝ := fun i =>
    {t | ∃ (j : ℕ) (z : ℤ), (q:ℤ)*j - M*z = g*i.1 ∧ j / (M/g) = i.2 ∧ t ∈ U j z}
  have hs : E ⊆ ⋃ i ∈ s, V i := by
    intro t ht
    obtain ⟨j,z,hj,hsz,hu⟩ := he t ht
    have hgq : (g:ℤ) ∣ q := by exact_mod_cast Nat.gcd_dvd_right M q
    have hgm : (g:ℤ) ∣ M := by exact_mod_cast Nat.gcd_dvd_left M q
    obtain ⟨n,hn⟩ := dvd_sub (hgq.mul_right (j:ℤ)) (hgm.mul_right z)
    have hn' : (q:ℝ)*j - M*z = g*n := by exact_mod_cast hn
    rw [hn', abs_mul, abs_of_pos (by positivity : 0 < (g:ℝ)), mul_comm] at hsz
    have hx := abs_le.mp ((le_div_iff₀ (by positivity : 0 < (g:ℝ))).mpr hsz)
    have hnk : n ∈ Finset.Icc (-N) N := by
      refine Finset.mem_Icc.mpr ⟨neg_le.mp ?_, Int.le_floor.mpr hx.2⟩
      exact Int.le_floor.mpr (by rw [Int.cast_neg]; linarith [hx.1])
    have hjk : j / (M/g) ∈ Finset.range (g+1) := by
      apply Finset.mem_range.mpr
      exact Nat.lt_succ_of_le ((Nat.div_le_div_right hj).trans_eq
        (Nat.div_div_self (Nat.gcd_dvd_left M q) hm.ne'))
    exact mem_iUnion₂.mpr ⟨(n, j / (M/g)), Finset.mem_product.mpr ⟨hnk,hjk⟩,
      j,z,hn,rfl,hu⟩
  refine (measure_mono hs).trans ((finite_diam_bound s V ?_).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (index_size R hr hg) (by positivity))))
  rintro i t ⟨j,z,h₁,h₂,ht⟩ u ⟨j',z',h₃,h₄,hu⟩
  obtain ⟨rfl,rfl⟩ := same_pair hm (h₁.trans h₃.symm) (h₂.trans h₄.symm)
  exact hdiam j z t ht u hu

private theorem residual_bound {q M x B h j z : ℝ} (hq : 0 < q) (hm : 0 < M) (hb : 0 < B)
    (hj : |x - j/M| ≤ 1/(M*B)) (hz : |q*x - z| ≤ h) :
    |q*j - M*z| ≤ M*h + q/B := by
  calc
    _ = |M*(q*x - z) - (q*M)*(x - j/M)| := by congr 1; field_simp; ring
    _ ≤ |M*(q*x - z)| + |(q*M)*(x - j/M)| := abs_sub _ _
    _ = M*|q*x - z| + (q*M)*|x-j/M| := by
      rw [abs_mul, abs_mul, abs_of_pos hm, abs_of_pos (mul_pos hq hm)]
    _ ≤ M*h + (q*M)*(1/(M*B)) := by gcongr
    _ = _ := by field_simp

private theorem close_bound {x y c d e : ℝ} (hx : |x - c| ≤ d) (hy : |y - c| ≤ d)
    (he : e ≤ 2*d) : |x-y| + e ≤ 4*d := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hx
  obtain ⟨h₃,h₄⟩ := abs_le.mp hy
  rw [← le_sub_iff_add_le, abs_le]
  constructor <;> linarith

/-- Use the coarse diameter for the M*h term and the fine one for q/B and g. -/
private theorem count_cost {q M B A g h : ℝ} (hq : 0 < q) (hm : 0 < M) (hb : 0 < B)
    (ha : 0 ≤ A) (hg : 0 ≤ g) (hh : 0 ≤ h) :
    (4*(M*h + q/B) + 2*g) * (2 * min (A*(4*(1/M))) (A*B*(4*(h/q))))
      ≤ 64*(A*h + g*(A*B*(h/q))) := by
  let D := min (A*(4*(1/M))) (A*B*(4*(h/q)))
  have h₁ : M*h*D ≤ 4*(A*h) := calc
    _ ≤ M*h*(A*(4*(1/M))) := mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
    _ = _ := by field_simp
  have h₂ : (q/B)*D ≤ 4*(A*h) := calc
    _ ≤ (q/B)*(A*B*(4*(h/q))) := mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
    _ = _ := by field_simp
  have h₃ : g*D ≤ 4*(g*(A*B*(h/q))) := calc
    _ ≤ g*(A*B*(4*(h/q))) := mul_le_mul_of_nonneg_left (min_le_right _ _) hg
    _ = _ := by ring
  change _ * (2*D) ≤ _
  linarith only [h₁,h₂,h₃, show 0 ≤ g*(A*B*(h/q)) by positivity]

private theorem gcd_padic_bound {p q M : ℕ} (hp : p.Prime) (hq : 1 ≤ q)
    (hM : ∃ n : ℕ, M = p ^ n) : M.gcd q ≤ p ^ padicValNat p q := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨n,rfl⟩ := hM
  obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_left (p^n) q)
  rw [hk]
  apply Nat.pow_le_pow_right hp.pos
  exact (padicValNat_dvd_iff_le (by omega : q ≠ 0)).mp (hk ▸ Nat.gcd_dvd_right (p^n) q)

private theorem cost_exponents {p q M : ℕ} (hp : p.Prime) (hq : 1 ≤ q)
    {δ a v : ℝ} (hd : 0 < δ) (hpow : ∃ n : ℕ, M = p ^ n) (hsmall : (M : ℝ) ≤ (q:ℝ)^4) :
    64*((q:ℝ)^a * (1/(q:ℝ)^v) +
      (M.gcd q : ℝ)*((q:ℝ)^a * (M:ℝ)^δ * ((1/(q:ℝ)^v)/q))) ≤ Cost p δ a v q := by
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have hg : (M.gcd q : ℝ) ≤ (p:ℝ)^(padicValNat p q) :=
    by exact_mod_cast gcd_padic_bound hp hq hpow
  have hb : (M:ℝ)^δ ≤ (q:ℝ)^(4*δ) := by
    rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast_mul hq'.le]
    exact Real.rpow_le_rpow (by positivity) hsmall hd.le
  unfold Cost
  have e₁ : (q:ℝ)^(a-v) = (q:ℝ)^a * (1/(q:ℝ)^v) := by
    rw [Real.rpow_sub hq']; ring
  have e₂ : (q:ℝ)^(a+4*δ-1-v) = (q:ℝ)^a * (q:ℝ)^(4*δ) * ((1/(q:ℝ)^v)/q) := by
    rw [Real.rpow_sub hq', Real.rpow_sub hq', Real.rpow_add hq', Real.rpow_one]
    ring
  rw [e₁,e₂]
  gcongr
  norm_num

/-- Bound the outer measure of one denominator event by counting grid pairs. -/
theorem event_bound {p q M : ℕ} (hp : p.Prime) (hq : 1 ≤ q)
    {F : ℝ → ℝ} {δ a v : ℝ} (hd : 0 < δ) (hv : 1 < v) (hv' : v ≤ 2)
    (G : Grid p F δ a q M) : volume (event F v q) ≤ ENNReal.ofReal (Cost p δ a v q) := by
  have hq₁ : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hm : (0:ℝ) < M := by exact_mod_cast G.pos
  let A := (q:ℝ)^a
  let B := (M:ℝ)^δ
  let h := 1/(q:ℝ)^v
  have ha : 0 < A := by unfold A; positivity
  have hb : 0 < B := by unfold B; positivity
  have hh : 0 < h := one_div_pos.mpr
    (zero_lt_one.trans_le (Real.one_le_rpow hq₁ (zero_le_one.trans hv.le)))
  have hb₁ : 1 ≤ B := Real.one_le_rpow (by exact_mod_cast G.pos) hd.le
  have hsmall : 1 / (q:ℝ)^4 ≤ h/q := by
    unfold h
    rw [div_div]
    exact one_div_le_one_div_of_le (by positivity) (by
      rw [← Real.rpow_add_one hq'.ne', ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hq₁ (by push_cast; linarith only [hv']))
  let D := min (A*(4*(1/(M:ℝ)))) (A*B*(4*(h/q)))
  let R := (M:ℝ)*h + q/B
  let U : ℕ → ℤ → Set ℝ := fun j z => {t | t ∈ Icc (0:ℝ) 1 ∧
    |F t - (j:ℝ)/M| ≤ 1/(M:ℝ) ∧ |F t - (z:ℝ)/q| ≤ h/q}
  have hdiam : ∀ j z, ∀ t ∈ U j z, ∀ u ∈ U j z, |t-u| ≤ D := by
    rintro j z t ⟨ht,hjt,hzt⟩ u ⟨hu,hju,hzu⟩
    refine le_min ((G.coarse t ht u hu).trans ?_) ((G.fine t ht u hu).trans ?_)
    · exact mul_le_mul_of_nonneg_left (close_bound hjt hju (by rw [← mul_div_assoc, mul_one])) ha.le
    · exact mul_le_mul_of_nonneg_left (close_bound hzt hzu (by
        simpa only [← mul_div_assoc, mul_one] using mul_le_mul_of_nonneg_left hsmall
          (by norm_num : (0:ℝ) ≤ 2))) (mul_pos ha hb).le
  have he : ∀ t ∈ event F v q, ∃ (j : ℕ) (z : ℤ),
      j ≤ M ∧ |(q:ℝ)*j - M*z| ≤ R ∧ t ∈ U j z := by
    rintro t ⟨ht,z,hz⟩
    obtain ⟨j,hj,hjt⟩ := G.cover t ht
    have hz' : |(q:ℝ)*F t - z| ≤ h :=
      (le_div_iff₀ (by positivity : 0 < (q:ℝ)^v)).mpr (by rwa [mul_comm])
    refine ⟨j,z,hj,residual_bound hq' hm hb hjt hz',ht,?_,?_⟩
    · exact hjt.trans (one_div_le_one_div_of_le hm (le_mul_of_one_le_right hm.le hb₁))
    · rw [show F t - (z:ℝ)/q = ((q:ℝ)*F t - z)/q by field_simp, abs_div, abs_of_pos hq']
      exact div_le_div_of_nonneg_right hz' hq'.le
  exact (count_cells G.pos U (by unfold R; positivity) (by unfold D; positivity) hdiam he).trans
    (ENNReal.ofReal_le_ofReal ((count_cost hq' hm hb ha.le (Nat.cast_nonneg (M.gcd q)) hh.le).trans
      (cost_exponents hp hq hd G.power G.small)))

#print axioms Direct.event_bound
end Direct
