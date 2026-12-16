import Mathlib
import Statements.«glucose-insulin-sdm-global-stability»

/-!
Global asymptotic stability of the glucose–insulin single-delay model
for the fitted parameters of subjects 7 and 27.

The proof derives a general sufficient condition a*d*γ*τ < 4*c
from an energy estimate in logarithmic coordinates. The proposed
target is the one proposed by @brightburrow in
lefttosolve-bio/left-to-solve-biology PR #120, at commit
4f5cf1e5778e57839ac279437f9d32e17a5fc0fd.

Candidate for independent verification. The appendix proves global
existence and uniqueness for every positive continuous history when
the delay is positive, including both fitted cases. The bonus up to
the Hopf threshold is outside the scope of this candidate.

An initial ChatGPT derivation supplied the logarithmic energy approach.
The Lean formalization was developed with OpenAI Codex.
-/

open Filter Set
open scoped Topology Interval

namespace SDMEnergy

noncomputable def primitive (f : ℝ → ℝ) (t : ℝ) : ℝ := ∫ u in 0..t, f u

theorem primitive_hasDerivAt {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (primitive f) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 t)
    hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

theorem primitive_continuous {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (primitive f) :=
  continuous_iff_continuousAt.mpr fun t => (primitive_hasDerivAt hf t).continuousAt

@[simp] theorem primitive_zero (f : ℝ → ℝ) : primitive f 0 = 0 := by
  simp [primitive]

theorem primitive_sub {f : ℝ → ℝ} (hf : Continuous f) (s t : ℝ) :
    primitive f t - primitive f s = ∫ u in s..t, f u := by
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (μ := MeasureTheory.volume)
    (hf.intervalIntegrable 0 s) (hf.intervalIntegrable s t)
  unfold primitive
  linarith

noncomputable def squareEnergy (y : ℝ → ℝ) : ℝ → ℝ := primitive (fun t => y t ^ 2)

theorem squareEnergy_hasDerivAt {y : ℝ → ℝ} (hy : Continuous y) (t : ℝ) :
    HasDerivAt (squareEnergy y) (y t ^ 2) t :=
  primitive_hasDerivAt (hy.pow 2) t

theorem squareEnergy_continuous {y : ℝ → ℝ} (hy : Continuous y) :
    Continuous (squareEnergy y) := primitive_continuous (hy.pow 2)

@[simp] theorem squareEnergy_zero (y : ℝ → ℝ) : squareEnergy y 0 = 0 :=
  primitive_zero _

theorem squareEnergy_mono {y : ℝ → ℝ} (hy : Continuous y) :
    Monotone (squareEnergy y) := by
  intro s t hst
  have h := intervalIntegral.integral_nonneg_of_forall (μ := MeasureTheory.volume)
    hst (fun u => sq_nonneg (y u))
  rw [← primitive_sub (f := fun u => y u ^ 2) (hy.pow 2)] at h
  exact sub_nonneg.mp h

noncomputable def windowStart (τ t : ℝ) : ℝ := max 0 (t - τ)

theorem windowStart_le {τ t : ℝ} (hτ : 0 ≤ τ) (ht : 0 ≤ t) :
    windowStart τ t ≤ t := max_le ht (sub_le_self t hτ)

theorem window_length_le (τ t : ℝ) : t - windowStart τ t ≤ τ := by
  have h : t - τ ≤ windowStart τ t := le_max_right _ _
  linarith

noncomputable def memory (τ : ℝ) (y : ℝ → ℝ) (t : ℝ) : ℝ :=
  τ * squareEnergy y t - primitive (squareEnergy y) t +
    primitive (squareEnergy y) (windowStart τ t)

theorem memory_continuous {y : ℝ → ℝ} (hy : Continuous y) (τ : ℝ) :
    Continuous (memory τ y) :=
  have hF := squareEnergy_continuous hy
  have hA := primitive_continuous hF
  ((continuous_const.mul hF).sub hA).add
    (hA.comp (continuous_const.max (continuous_id.sub continuous_const)))

@[simp] theorem memory_zero (τ : ℝ) (y : ℝ → ℝ) (hτ : 0 ≤ τ) :
    memory τ y 0 = 0 := by
  have hs : windowStart τ 0 = 0 := max_eq_left (by linarith)
  simp [memory, hs]

theorem memory_nonneg {τ t : ℝ} {y : ℝ → ℝ} (hτ : 0 ≤ τ) (ht : 0 ≤ t)
    (hy : Continuous y) : 0 ≤ memory τ y t := by
  let s := windowStart τ t
  have hst : s ≤ t := windowStart_le hτ ht
  have hF := squareEnergy_continuous hy
  have hFt : 0 ≤ squareEnergy y t := by
    simpa only [squareEnergy_zero] using squareEnergy_mono hy ht
  have hwindow := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
    hst (hF.intervalIntegrable s t)
    (continuous_const.intervalIntegrable s t) fun u hu => squareEnergy_mono hy hu.2
  rw [← primitive_sub hF, intervalIntegral.integral_const, smul_eq_mul] at hwindow
  have hlength := mul_le_mul_of_nonneg_right (window_length_le τ t) hFt
  change 0 ≤ τ * squareEnergy y t - primitive (squareEnergy y) t +
    primitive (squareEnergy y) s
  linarith

theorem memory_hasDerivAt {τ t : ℝ} {y : ℝ → ℝ} (hy : Continuous y)
    (ht : t ≠ τ) :
    HasDerivAt (memory τ y)
      (τ * y t ^ 2 - squareEnergy y t + squareEnergy y (windowStart τ t)) t := by
  have hF := squareEnergy_hasDerivAt hy t
  have hA := primitive_hasDerivAt (squareEnergy_continuous hy) t
  have hbase := (hF.const_mul τ).sub hA
  rcases lt_or_gt_of_ne ht with hlt | hgt
  · have htail : HasDerivAt
        (fun u => primitive (squareEnergy y) (windowStart τ u))
        (squareEnergy y (windowStart τ t)) t := by
      have hs : windowStart τ t = 0 := max_eq_left (by linarith)
      rw [hs, squareEnergy_zero]
      refine (hasDerivAt_const t (primitive (squareEnergy y) 0)).congr_of_eventuallyEq ?_
      filter_upwards [gt_mem_nhds hlt] with u hu
      have hsu : windowStart τ u = 0 := max_eq_left (by linarith)
      rw [hsu]
    exact hbase.add htail
  · have htail : HasDerivAt
        (fun u => primitive (squareEnergy y) (windowStart τ u))
        (squareEnergy y (windowStart τ t)) t := by
      have hs : windowStart τ t = t - τ := max_eq_right (by linarith)
      rw [hs]
      have hshift := (hasDerivAt_id t).sub_const τ
      have hcomp := (primitive_hasDerivAt (squareEnergy_continuous hy) (t - τ)).comp t hshift
      refine (by simpa only [Function.comp_def, id_eq, mul_one] using hcomp :
          HasDerivAt (fun u => primitive (squareEnergy y) (u - τ))
            (squareEnergy y (t - τ)) t).congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds hgt] with u hu
      have hsu : windowStart τ u = u - τ := max_eq_right (by linarith)
      rw [hsu]
    exact hbase.add htail

theorem window_young {y : ℝ → ℝ} (hy : Continuous y) {s t : ℝ} (hst : s ≤ t) :
    |y t| * (∫ u in s..t, |y u|) ≤
      ((t - s) * y t ^ 2 + (squareEnergy y t - squareEnergy y s)) / 2 := by
  let rhs := fun u => (y t ^ 2 + y u ^ 2) / 2
  have hleft : Continuous (fun u => |y t| * |y u|) := continuous_const.mul hy.abs
  have hright : Continuous rhs := by
    exact (continuous_const.add (hy.pow 2)).div_const 2
  have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
    hst (hleft.intervalIntegrable s t)
    (hright.intervalIntegrable s t) (fun u _ => show |y t| * |y u| ≤ rhs u from by
      unfold rhs
      have hsq := sq_nonneg (|y t| - |y u|)
      nlinarith only [hsq, sq_abs (y t), sq_abs (y u)])
  rw [intervalIntegral.integral_const_mul] at h
  change _ ≤ (∫ u in s..t, (y t ^ 2 + y u ^ 2) / 2) at h
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add (μ := MeasureTheory.volume)
    (f := fun _ => y t ^ 2) (g := fun u => y u ^ 2)
    (continuous_const.intervalIntegrable s t) ((hy.pow 2).intervalIntegrable s t),
    intervalIntegral.integral_const, smul_eq_mul,
    ← primitive_sub (f := fun u => y u ^ 2) (hy.pow 2)] at h
  exact h

theorem history_young (δ m y : ℝ) (hδ : 0 < δ) :
    m * y ≤ δ / 2 * y ^ 2 + m ^ 2 / (2 * δ) := by
  have h := sq_nonneg (δ * y - m)
  by_contra! hbad
  have hscaled := mul_lt_mul_of_pos_right hbad (show 0 < 2 * δ by positivity)
  have hclear : (δ / 2 * y ^ 2 + m ^ 2 / (2 * δ)) * (2 * δ) = δ ^ 2 * y ^ 2 + m ^ 2 := by
    rw [add_mul, div_mul_cancel₀ _ (by positivity)]
    ring
  rw [hclear] at hscaled
  nlinarith

theorem dissipation_with_history {y : ℝ → ℝ} {τ L c M t energySlope : ℝ}
    (hy : Continuous y) (hτ : 0 ≤ τ) (hL : 0 ≤ L) (ht : 0 ≤ t)
    (hδ : 0 < c - L * τ)
    (hEnergy : energySlope ≤ - c * y t ^ 2 +
      L * (|y t| * (∫ u in windowStart τ t..t, |y u|)) +
      (if t < τ then L * M * |y t| else 0)) :
    energySlope + (L / 2) *
      (τ * y t ^ 2 - squareEnergy y t + squareEnergy y (windowStart τ t)) +
      ((c - L * τ) / 2) * y t ^ 2 ≤
      if t < τ then (L * M) ^ 2 / (2 * (c - L * τ)) else 0 := by
  have hwindow := window_young hy (windowStart_le hτ ht)
  have hYoung := mul_le_mul_of_nonneg_left hwindow hL
  have hLength := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (window_length_le τ t) (sq_nonneg (y t))) hL
  split_ifs at hEnergy ⊢
  · have hh := history_young (c - L * τ) (L * M) |y t| hδ
    rw [sq_abs] at hh
    linarith only [hEnergy, hYoung, hLength, hh]
  · have hn := mul_nonneg hδ.le (sq_nonneg (y t))
    linarith only [hEnergy, hYoung, hLength, hn]

theorem endpoint_le_of_nonpos_slope {f f' : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (hnonpos : ∀ t ∈ Ioo a b, f' t ≤ 0) : f b ≤ f a := by
  have h := antitoneOn_of_deriv_nonpos (convex_Icc a b) hf
    (by
      rw [interior_Icc]
      intro t ht
      exact (hderiv t ht).differentiableAt.differentiableWithinAt)
    (by
      rw [interior_Icc]
      intro t ht
      rw [(hderiv t ht).deriv]
      exact hnonpos t ht)
  exact h ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

/-- Integrated energy bound. The early forcing is absorbed on [0, τ], using continuity at τ. -/
theorem integrated_energy_with_history {E E' y : ℝ → ℝ} {τ L c M : ℝ}
    (hy : Continuous y) (hτ : 0 ≤ τ) (hL : 0 ≤ L) (hδ : 0 < c - L * τ)
    (hE : ContinuousOn E (Ici 0))
    (hderiv : ∀ t > 0, HasDerivAt E (E' t) t)
    (hEnergy : ∀ t > 0, E' t ≤ - c * y t ^ 2 +
      L * (|y t| * (∫ u in windowStart τ t..t, |y u|)) +
      (if t < τ then L * M * |y t| else 0))
    {t : ℝ} (ht : 0 ≤ t) :
    E t + (L / 2) * memory τ y t + ((c - L * τ) / 2) * squareEnergy y t ≤
      E 0 + ((L * M) ^ 2 / (2 * (c - L * τ))) * min t τ := by
  let K := fun u => E u + (L / 2) * memory τ y u + ((c - L * τ) / 2) * squareEnergy y u
  let slope := fun u => E' u + (L / 2) *
    (τ * y u ^ 2 - squareEnergy y u + squareEnergy y (windowStart τ u)) +
    ((c - L * τ) / 2) * y u ^ 2
  let k := (L * M) ^ 2 / (2 * (c - L * τ))
  have hK : ContinuousOn K (Ici 0) :=
    (hE.add ((memory_continuous hy τ).const_mul (L / 2)).continuousOn).add
      ((squareEnergy_continuous hy).const_mul ((c - L * τ) / 2)).continuousOn
  have hKd (u : ℝ) (hu : 0 < u) (hune : u ≠ τ) : HasDerivAt K (slope u) u :=
    ((hderiv u hu).add ((memory_hasDerivAt hy hune).const_mul (L / 2))).add
      ((squareEnergy_hasDerivAt hy u).const_mul ((c - L * τ) / 2))
  have hslope (u : ℝ) (hu : 0 < u) : slope u ≤ if u < τ then k else 0 :=
    dissipation_with_history hy hτ hL hu.le hδ (hEnergy u hu)
  have hK0 : K 0 = E 0 := by simp [K, memory_zero τ y hτ]
  have early (b : ℝ) (hb : 0 ≤ b) (hbτ : b ≤ τ) : K b ≤ E 0 + k * b := by
    have h := endpoint_le_of_nonpos_slope (f := fun u => K u - k * u)
      (f' := fun u => slope u - k) hb
      ((hK.sub (continuous_const.mul continuous_id).continuousOn).mono
        (fun _ hu => hu.1))
      (fun u hu => ((hKd u hu.1 (ne_of_lt (hu.2.trans_le hbτ))).sub
        ((hasDerivAt_id u).const_mul k)).congr_deriv (by simp))
      (fun u hu => sub_nonpos.mpr (by simpa only [if_pos (hu.2.trans_le hbτ)] using hslope u hu.1))
    simpa only [mul_zero, sub_zero, hK0, sub_le_iff_le_add] using h
  change K t ≤ E 0 + k * min t τ
  rcases le_total t τ with hle | hge
  · rw [min_eq_left hle]
    exact early t ht hle
  · rw [min_eq_right hge]
    have hlate : K t ≤ K τ := endpoint_le_of_nonpos_slope hge
      (hK.mono (fun _ hu => hτ.trans hu.1))
      (fun u hu => hKd u (hτ.trans_lt hu.1) (ne_of_gt hu.1))
      (fun u hu => by simpa only [if_neg hu.1.not_gt] using hslope u (hτ.trans_lt hu.1))
    exact hlate.trans (early τ hτ le_rfl)

theorem motion_bound {x y : ℝ → ℝ} (hy : Continuous y) (hx : ContinuousOn x (Ici 0))
    (hderiv : ∀ t > 0, HasDerivAt x (y t) t) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    |x t - x s| ≤ ∫ u in s..t, |y u| := by
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst
    (hx.mono (fun _ hu => hs.trans hu.1))
    (fun u hu => hderiv u (hs.trans_lt hu.1)) (hy.intervalIntegrable s t)]
  exact intervalIntegral.abs_integral_le_integral_abs hst

theorem delayed_motion_bound {x y : ℝ → ℝ} (hy : Continuous y) (hx : ContinuousOn x (Ici 0))
    (hderiv : ∀ t > 0, HasDerivAt x (y t) t) {τ t M : ℝ} (hτ : 0 ≤ τ) (ht : 0 ≤ t)
    (hHistory : ∀ u ∈ Icc (-τ) 0, |x 0 - x u| ≤ M) :
    |x t - x (t - τ)| ≤ (∫ u in windowStart τ t..t, |y u|) + (if t < τ then M else 0) := by
  by_cases hlt : t < τ
  · have hs : windowStart τ t = 0 := max_eq_left (by linarith)
    rw [hs, if_pos hlt]
    have hsplit : x t - x (t - τ) = (x t - x 0) + (x 0 - x (t - τ)) := by ring
    rw [hsplit]
    exact (abs_add_le ..).trans (add_le_add (motion_bound hy hx hderiv le_rfl ht)
      (hHistory _ ⟨by linarith, by linarith⟩))
  · have hs : windowStart τ t = t - τ := max_eq_right (sub_nonneg.mpr (le_of_not_gt hlt))
    rw [hs, if_neg hlt, add_zero]
    exact motion_bound hy hx hderiv (sub_nonneg.mpr (le_of_not_gt hlt)) (sub_le_self t hτ)

/-- The history defect is finite for every continuous history on the initial interval. -/
theorem exists_history_bound {x : ℝ → ℝ} {τ : ℝ}
    (hτ : 0 ≤ τ) (hx : ContinuousOn x (Icc (-τ) 0)) :
    ∃ M ≥ 0, ∀ u ∈ Icc (-τ) 0, |x 0 - x u| ≤ M := by
  have hnonempty : (Icc (-τ) 0).Nonempty := ⟨0, neg_nonpos.mpr hτ, le_rfl⟩
  obtain ⟨u, hu, hmax⟩ := isCompact_Icc.exists_isMaxOn hnonempty
    ((continuousOn_const.sub hx).abs : ContinuousOn (fun s => |x 0 - x s|) (Icc (-τ) 0))
  exact ⟨|x 0 - x u|, abs_nonneg _, fun v hv => hmax hv⟩

/-- Energy inequality for the transformed delay equation. The velocity is continuous through
    time zero; the history of the position only needs a bound on its deviation from x(0). -/
theorem delay_equation_energy {x y W W' q damping : ℝ → ℝ} {τ L c M : ℝ}
    (hτ : 0 ≤ τ) (hL : 0 ≤ L) (hδ : 0 < c - L * τ)
    (hx : ContinuousOn x (Ici 0)) (hy : Continuous y)
    (hx' : ∀ u > 0, HasDerivAt x (y u) u)
    (hy' : ∀ u > 0, HasDerivAt y
      (-damping u * y u - W' (x u) + (q (x u) - q (x (u - τ)))) u)
    (hW : ∀ z, HasDerivAt W (W' z) z)
    (hq : ∀ z w, |q z - q w| ≤ L * |z - w|)
    (hdamping : ∀ u > 0, c ≤ damping u)
    (hHistory : ∀ u ∈ Icc (-τ) 0, |x 0 - x u| ≤ M) {t : ℝ} (ht : 0 ≤ t) :
    y t ^ 2 / 2 + W (x t) + (L / 2) * memory τ y t +
      ((c - L * τ) / 2) * squareEnergy y t ≤
      y 0 ^ 2 / 2 + W (x 0) + ((L * M) ^ 2 / (2 * (c - L * τ))) * min t τ := by
  let E := fun u => y u ^ 2 / 2 + W (x u)
  let E' := fun u => -damping u * y u ^ 2 + y u * (q (x u) - q (x (u - τ)))
  have hcontW : Continuous W := continuous_iff_continuousAt.mpr fun z => (hW z).continuousAt
  have hE : ContinuousOn E (Ici 0) := ((hy.pow 2).div_const 2).continuousOn.add
    (hcontW.comp_continuousOn hx)
  have hderiv (u : ℝ) (hu : 0 < u) : HasDerivAt E (E' u) u := by
    refine ((((hy' u hu).pow 2).div_const 2).add ((hW (x u)).comp u (hx' u hu))).congr_deriv ?_
    dsimp [E']
    ring
  refine integrated_energy_with_history hy hτ hL hδ hE hderiv ?_ ht
  intro u hu
  have hD := mul_le_mul_of_nonneg_right (hdamping u hu) (sq_nonneg (y u))
  have hX := delayed_motion_bound hy hx hx' hτ hu.le hHistory
  have hQ := (hq (x u) (x (u - τ))).trans (mul_le_mul_of_nonneg_left hX hL)
  have hProduct : y u * (q (x u) - q (x (u - τ))) ≤
      |y u| * (L * ((∫ v in windowStart τ u..u, |y v|) + (if u < τ then M else 0))) :=
    (le_abs_self (y u * (q (x u) - q (x (u - τ))))).trans
    (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hQ (abs_nonneg _))
  change -damping u * y u ^ 2 + y u * (q (x u) - q (x (u - τ))) ≤ _
  split_ifs at hProduct ⊢ <;> linarith only [hProduct, hD]


end SDMEnergy

namespace SDMEnergy

/-- Mean-value estimate using a uniform bound only on the open interval. -/
theorem abs_sub_le_of_abs_slope {f f' : ℝ → ℝ} {a b C : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (hbound : ∀ t ∈ Ioo a b, |f' t| ≤ C) :
    |f b - f a| ≤ C * (b - a) := by
  rcases hab.eq_or_lt with heq | hlt
  · subst b
    simp
  obtain ⟨t, ht, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt hf hderiv
  have heq : f b - f a = f' t * (b - a) := by
    rw [hslope, div_mul_cancel₀ _ (sub_pos.mpr hlt).ne']
  rw [heq, abs_mul, abs_of_nonneg (sub_nonneg.mpr hab)]
  exact mul_le_mul_of_nonneg_right (hbound t ht) (sub_nonneg.mpr hab)

/-- A positive derivative bound forces a corresponding increment at the endpoints. -/
theorem slope_lower {f f' : ℝ → ℝ} {a b C : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (hbound : ∀ t ∈ Ioo a b, C ≤ f' t) :
    C * (b - a) ≤ f b - f a := by
  rcases hab.eq_or_lt with heq | hlt
  · subst b
    simp
  obtain ⟨t, ht, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt hf hderiv
  have heq : f b - f a = f' t * (b - a) := by
    rw [hslope, div_mul_cancel₀ _ (sub_pos.mpr hlt).ne']
  rw [heq]
  exact mul_le_mul_of_nonneg_right (hbound t ht) (sub_nonneg.mpr hab)

theorem slope_upper {f f' : ℝ → ℝ} {a b C : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (hbound : ∀ t ∈ Ioo a b, f' t ≤ C) :
    f b - f a ≤ C * (b - a) := by
  have h := slope_lower (C := -C) hab hf.neg
    (fun t ht => (hderiv t ht).neg) (fun t ht => neg_le_neg (hbound t ht))
  change -C * (b - a) ≤ -f b - -f a at h
  linarith

theorem potential_gap {W spring : ℝ → ℝ}
    (hW : ∀ x, HasDerivAt W (spring x) x) (hW0 : W 0 = 0)
    (hs : StrictMono spring) (hs0 : spring 0 = 0) :
    (∀ x ≠ 0, 0 < W x) ∧
      (∀ r > 0, ∀ x, r ≤ |x| → min (W r) (W (-r)) ≤ W x) := by
  have hcont : Continuous W := continuous_iff_continuousAt.mpr fun x => (hW x).continuousAt
  have hbranch : (∀ a b : ℝ, 0 ≤ a → a < b → W a < W b) ∧
      (∀ a b : ℝ, a < b → b ≤ 0 → W b < W a) := by
    constructor
    · intro a b ha hab
      obtain ⟨x, hx, h⟩ := exists_hasDerivAt_eq_slope W spring hab hcont.continuousOn
        (fun x _ => hW x)
      have hsx := hs (ha.trans_lt hx.1)
      rw [hs0, h] at hsx
      have hdiff := (lt_div_iff₀ (sub_pos.mpr hab)).mp hsx
      linarith
    · intro a b hab hb
      obtain ⟨x, hx, h⟩ := exists_hasDerivAt_eq_slope W spring hab hcont.continuousOn
        (fun x _ => hW x)
      have hsx := hs (hx.2.trans_le hb)
      rw [hs0, h] at hsx
      have hdiff := (div_lt_iff₀ (sub_pos.mpr hab)).mp hsx
      linarith
  constructor
  · intro x hx
    rcases lt_or_gt_of_ne hx with hneg | hpos
    · rw [← hW0]
      exact hbranch.2 _ _ hneg le_rfl
    · rw [← hW0]
      exact hbranch.1 _ _ le_rfl hpos
  · intro r hr x hx
    by_cases h : 0 ≤ x
    · rw [abs_of_nonneg h] at hx
      exact (min_le_left _ _).trans (by
        rcases hx.eq_or_lt with hEq | hLt
        · rw [hEq]
        · exact (hbranch.1 _ _ hr.le hLt).le)
    · rw [abs_of_neg (lt_of_not_ge h)] at hx
      have hx' : x ≤ -r := by linarith
      exact (min_le_right _ _).trans (by
        rcases hx'.eq_or_lt with hEq | hLt
        · rw [hEq]
        · exact (hbranch.2 _ _ hLt (neg_nonpos.mpr hr.le)).le)

theorem potential_bounded_position {W spring : ℝ → ℝ} (hW : ∀ x, HasDerivAt W (spring x) x)
    (hs : StrictMono spring) (hs0 : spring 0 = 0) (B : ℝ) :
    ∃ C > 0, ∀ x, W x ≤ B → |x| ≤ C := by
  have hcont : Continuous W := continuous_iff_continuousAt.mpr fun x => (hW x).continuousAt
  have hplus : 0 < spring 1 := by rw [← hs0]; exact hs zero_lt_one
  have hminus : 0 < -spring (-1) := by
    have := hs (show (-1 : ℝ) < 0 by norm_num)
    linarith
  let C := 1 + |B - W 1| / spring 1 + |B - W (-1)| / (-spring (-1))
  have h1 : 0 ≤ |B - W 1| / spring 1 := div_nonneg (abs_nonneg _) hplus.le
  have h2 : 0 ≤ |B - W (-1)| / (-spring (-1)) := div_nonneg (abs_nonneg _) hminus.le
  refine ⟨C, by dsimp [C]; linarith, fun x hx => ?_⟩
  apply abs_le.mpr
  constructor
  · by_cases hn : x ≤ -1
    · have h := slope_upper (C := spring (-1)) hn hcont.continuousOn
        (fun u _ => hW u) (fun u hu => hs.monotone hu.2.le)
      have hProd : (-spring (-1)) * (-1 - x) ≤ B - W (-1) := by linarith
      have hdiv := (le_div_iff₀ hminus).mpr
        (by simpa only [mul_comm] using hProd.trans (le_abs_self (B - W (-1))) :
          (-1 - x) * (-spring (-1)) ≤ |B - W (-1)|)
      dsimp [C]
      linarith
    · dsimp [C]
      linarith
  · by_cases hp : 1 ≤ x
    · have h := slope_lower (C := spring 1) hp hcont.continuousOn
        (fun u _ => hW u) (fun u hu => hs.monotone hu.1.le)
      have hProd : spring 1 * (x - 1) ≤ B - W 1 := by linarith
      have hdiv := (le_div_iff₀ hplus).mpr
        (by simpa only [mul_comm] using hProd.trans (le_abs_self (B - W 1)) :
          (x - 1) * spring 1 ≤ |B - W 1|)
      dsimp [C]
      linarith
    · dsimp [C]
      linarith

theorem small_energy {W spring : ℝ → ℝ}
    (hW : ∀ x, HasDerivAt W (spring x) x) (hW0 : W 0 = 0)
    (hs : StrictMono spring) (hs0 : spring 0 = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ k > 0, ∀ x y, y ^ 2 / 2 + W x < k → |x| < ε ∧ |y| < ε := by
  obtain ⟨hp, hgap⟩ := potential_gap hW hW0 hs hs0
  have hpos : ∀ x, 0 ≤ W x := fun x => by
    by_cases hx : x = 0
    · simp [hx, hW0]
    · exact (hp x hx).le
  let k := min (ε ^ 2 / 2) (min (W ε) (W (-ε)))
  have hk : 0 < k := lt_min (by positivity)
    (lt_min (hp ε hε.ne') (hp (-ε) (neg_ne_zero.mpr hε.ne')))
  refine ⟨k, hk, fun x y hsmall => ⟨?_, ?_⟩⟩
  · by_contra! h
    have hl := hgap ε hε x h
    have hu := hsmall.trans_le (min_le_right (ε ^ 2 / 2) _)
    linarith [sq_nonneg y]
  · have hu := hsmall.trans_le (min_le_left (ε ^ 2 / 2) (min (W ε) (W (-ε))))
    rw [← sq_abs y] at hu
    by_contra! h
    nlinarith only [hu, hpos x,
      mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ |y| + ε by positivity)]

/-- A Lipschitz velocity of finite squared energy tends to zero. -/
theorem velocity_tendsto_zero {y : ℝ → ℝ} (hy : Continuous y) {C B S : ℝ} (hC : 0 < C)
    (hLip : ∀ s t : ℝ, S ≤ s → s ≤ t → |y t - y s| ≤ C * (t - s))
    (hF : ∀ t ≥ 0, squareEnergy y t ≤ B) :
    Tendsto y atTop (𝓝 0) := by
  have hmono := squareEnergy_mono hy
  have hbounded : BddAbove (range (squareEnergy y)) := by
    refine ⟨B, ?_⟩
    rintro z ⟨t, rfl⟩
    by_cases ht : 0 ≤ t
    · exact hF t ht
    · exact (hmono (le_of_not_ge ht)).trans (hF 0 le_rfl)
  let lim := ⨆ t, squareEnergy y t
  have hlim : Tendsto (squareEnergy y) atTop (𝓝 lim) := tendsto_atTop_ciSup hmono hbounded
  rw [Metric.tendsto_atTop]
  intro ε hε
  let h := ε / (2 * C)
  let area := h * (ε / 2) ^ 2
  have hh : 0 < h := by dsimp [h]; positivity
  have harea : 0 < area := by dsimp [area]; positivity
  have hshift : Tendsto (fun t : ℝ => t + h) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
  have hdiff : Tendsto (fun t => squareEnergy y (t + h) - squareEnergy y t) atTop (𝓝 0) := by
    simpa only [sub_self, Function.comp_apply] using (hlim.comp hshift).sub hlim
  have hsmall := (Metric.tendsto_atTop.mp hdiff) area harea
  obtain ⟨T, hT⟩ := hsmall
  refine ⟨max S T, fun t ht => ?_⟩
  rw [Real.dist_eq, sub_zero]
  have ht0 : S ≤ t := (le_max_left S T).trans ht
  have hTh := hT t ((le_max_right S T).trans ht)
  rw [Real.dist_eq, sub_zero] at hTh
  by_contra! hbad
  have hwindow : ∀ u ∈ Icc t (t + h), (ε / 2) ^ 2 ≤ y u ^ 2 := by
    intro u hu
    have hsmall_change := hLip t u ht0 hu.1
    have hle : C * (u - t) ≤ ε / 2 := by
      calc C * (u - t) ≤ C * h := mul_le_mul_of_nonneg_left (by linarith [hu.2]) hC.le
        _ = ε / 2 := by dsimp [h]; field_simp
    have htri := abs_add_le (y t - y u) (y u)
    rw [sub_add_cancel, abs_sub_comm (y t)] at htri
    have habs : ε / 2 ≤ |y u| := by linarith
    rw [← sq_abs (y u)]
    exact pow_le_pow_left₀ (by positivity) habs 2
  have hint := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
    (by linarith : t ≤ t + h) intervalIntegrable_const
    ((hy.pow 2).intervalIntegrable t (t + h)) hwindow
  rw [intervalIntegral.integral_const, smul_eq_mul] at hint
  change (t + h - t) * (ε / 2) ^ 2 ≤ (∫ u in t..t + h, y u ^ 2) at hint
  rw [← primitive_sub (f := fun u => y u ^ 2) (hy.pow 2)] at hint
  change (t + h - t) * (ε / 2) ^ 2 ≤ squareEnergy y (t + h) - squareEnergy y t at hint
  rw [add_sub_cancel_left] at hint
  exact (not_lt_of_ge (hint.trans (le_abs_self _))) hTh

end SDMEnergy

namespace SDMEnergy

theorem motion_of_small_velocity {x y : ℝ → ℝ} (hx : ContinuousOn x (Ici 0))
    (hx' : ∀ t > 0, HasDerivAt x (y t) t) {s t C : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (hsmall : ∀ u ∈ Ioo s t, |y u| ≤ C) :
    |x t - x s| ≤ C * (t - s) :=
  abs_sub_le_of_abs_slope hst (hx.mono (fun _ hu => hs.trans hu.1))
    (fun u hu => hx' u (hs.trans_lt hu.1)) hsmall

theorem position_tendsto_zero {x y y' spring : ℝ → ℝ} (hx : ContinuousOn x (Ici 0))
    (hy : Continuous y) (hx' : ∀ t > 0, HasDerivAt x (y t) t)
    (hy' : ∀ t > 0, HasDerivAt y (y' t) t)
    (hs : StrictMono spring) (hs0 : spring 0 = 0)
    (hvel : Tendsto y atTop (𝓝 0))
    (hforce : Tendsto (fun u => y' u + spring (x u)) atTop (𝓝 0)) :
    Tendsto x atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at hvel hforce ⊢
  intro ε hε
  let m := min (spring (ε / 2)) (-spring (-(ε / 2)))
  have hp : 0 < spring (ε / 2) := by rw [← hs0]; exact hs (by positivity)
  have hn : 0 < -spring (-(ε / 2)) := by
    have := hs (show -(ε / 2) < 0 by linarith)
    linarith
  have hm : 0 < m := lt_min hp hn
  obtain ⟨T, hT⟩ := hvel (min (ε / 2) (m / 4)) (lt_min (by positivity) (by positivity))
  obtain ⟨U, hU⟩ := hforce (m / 2) (by positivity)
  refine ⟨max 0 (max T U), fun t ht => ?_⟩
  have ht0 : 0 ≤ t := (le_max_left _ _).trans ht
  have htT : T ≤ t := (le_max_left T U).trans ((le_max_right _ _).trans ht)
  have htU : U ≤ t := (le_max_right T U).trans ((le_max_right _ _).trans ht)
  have hvel_small (u : ℝ) (hu : t ≤ u) : |y u| < min (ε / 2) (m / 4) := by
    simpa only [Real.dist_eq, sub_zero] using hT u (htT.trans hu)
  have hfsmall (u : ℝ) (hu : t ≤ u) : |y' u + spring (x u)| < m / 2 := by
    simpa only [Real.dist_eq, sub_zero] using hU u (htU.trans hu)
  have hstep (u : ℝ) (hu : u ∈ Icc t (t + 1)) : |x u - x t| ≤ ε / 2 := by
    have h := motion_of_small_velocity hx hx' ht0 hu.1
      (C := ε / 2) (fun v hv => (hvel_small v hv.1.le).le.trans (min_le_left _ _))
    exact h.trans (by nlinarith [hu.1, hu.2])
  have hydiff : |y (t + 1) - y t| < m / 2 := by
    have htri := abs_sub (y (t + 1)) (y t)
    have h1 := (hvel_small (t + 1) (by linarith)).trans_le (min_le_right _ _)
    have h2 := (hvel_small t le_rfl).trans_le (min_le_right _ _)
    linarith
  rw [Real.dist_eq, sub_zero]
  by_contra! hbad
  rcases le_abs.mp hbad with hpos | hneg
  · have hslope : ∀ u ∈ Ioo t (t + 1), y' u ≤ -(m / 2) := by
      intro u hu
      have hxstep := (abs_le.mp (hstep u ⟨hu.1.le, hu.2.le⟩)).1
      have hxl : ε / 2 ≤ x u := by linarith
      have hspring := (min_le_left (spring (ε / 2)) (-spring (-(ε / 2)))).trans
        (hs.monotone hxl)
      have hr := (abs_lt.mp (hfsmall u hu.1.le)).2
      linarith
    have h := slope_upper (a := t) (b := t + 1) (C := -(m / 2)) (by linarith)
      hy.continuousOn (fun u hu => hy' u (ht0.trans_lt hu.1)) hslope
    have := (abs_lt.mp hydiff).1
    linarith
  · have hslope : ∀ u ∈ Ioo t (t + 1), m / 2 ≤ y' u := by
      intro u hu
      have hxstep := (abs_le.mp (hstep u ⟨hu.1.le, hu.2.le⟩)).2
      have hxu : x u ≤ -(ε / 2) := by linarith
      have hspring := hs.monotone hxu
      have hm' : m ≤ -spring (-(ε / 2)) := min_le_right _ _
      have hr := (abs_lt.mp (hfsmall u hu.1.le)).1
      linarith
    have h := slope_lower (a := t) (b := t + 1) (C := m / 2) (by linarith)
      hy.continuousOn (fun u hu => hy' u (ht0.trans_lt hu.1)) hslope
    have := (abs_lt.mp hydiff).2
    linarith

theorem energy_uniform_bounds {x y W spring : ℝ → ℝ} {δ B : ℝ} (hδ : 0 < δ)
    (hy : Continuous y)
    (hW : ∀ z, HasDerivAt W (spring z) z) (hW0 : W 0 = 0)
    (hs : StrictMono spring) (hs0 : spring 0 = 0)
    (hEnergy : ∀ t ≥ 0, y t ^ 2 / 2 + W (x t) + δ / 2 * squareEnergy y t ≤ B) :
    ∃ Cx > 0, ∃ Cy > 0, ∃ BF, ∀ t ≥ 0,
      |x t| ≤ Cx ∧ |y t| ≤ Cy ∧ squareEnergy y t ≤ BF := by
  obtain ⟨Cx, hCx, hxbound⟩ := potential_bounded_position hW hs hs0 B
  have hp := (potential_gap hW hW0 hs hs0).1
  let Cy := 1 + |B|
  refine ⟨Cx, hCx, Cy, by dsimp [Cy]; positivity, 2 * B / δ, fun t ht => ?_⟩
  have hF0 : 0 ≤ squareEnergy y t := by
    simpa only [squareEnergy_zero] using squareEnergy_mono hy ht
  have hterm : 0 ≤ δ / 2 * squareEnergy y t := by positivity
  have hEt := hEnergy t ht
  have hWnn : 0 ≤ W (x t) := by
    by_cases hz : x t = 0
    · simp [hz, hW0]
    · exact (hp _ hz).le
  refine ⟨hxbound _ (by linarith [sq_nonneg (y t)]), ?_, ?_⟩
  · by_contra! hbad
    have h : 0 ≤ |y t| ^ 2 - 2 * |y t| + 1 := by
      nlinarith only [sq_nonneg (|y t| - 1)]
    rw [sq_abs] at h
    dsimp [Cy] at hbad
    linarith [le_abs_self B]
  · apply (le_div_iff₀ hδ).mpr
    linarith [sq_nonneg (y t)]

/-- Attractivity for the scalar equation under a uniform energy bound. -/
theorem attractivity_of_energy {x y W spring q D : ℝ → ℝ} {τ L δ B : ℝ}
    (hτ : 0 ≤ τ) (hL : 0 ≤ L) (hδ : 0 < δ)
    (hx : ContinuousOn x (Ici 0)) (hy : Continuous y)
    (hx' : ∀ u > 0, HasDerivAt x (y u) u)
    (hy' : ∀ u > 0, HasDerivAt y
      (-D (x u) * y u - spring (x u) + (q (x u) - q (x (u - τ)))) u)
    (hW : ∀ z, HasDerivAt W (spring z) z) (hW0 : W 0 = 0)
    (hs : StrictMono spring) (hs0 : spring 0 = 0)
    (hq : ∀ z w, |q z - q w| ≤ L * |z - w|) (hD : Continuous D)
    (hEnergy : ∀ t ≥ 0, y t ^ 2 / 2 + W (x t) + δ / 2 * squareEnergy y t ≤ B) :
    Tendsto x atTop (𝓝 0) ∧ Tendsto y atTop (𝓝 0) := by
  obtain ⟨Cx, hCx, Cy, hCy, BF, hbounds⟩ := energy_uniform_bounds hδ hy hW hW0 hs hs0 hEnergy
  obtain ⟨z, _, hDmax⟩ := (isCompact_Icc (a := -Cx) (b := Cx)).exists_isMaxOn
    (nonempty_Icc.mpr (by linarith)) hD.abs.continuousOn
  let CD := |D z|
  have hCD : 0 ≤ CD := abs_nonneg _
  let Cs := max |spring (-Cx)| |spring Cx|
  have hCs : 0 ≤ Cs := (abs_nonneg _).trans (le_max_left _ _)
  let K := 1 + CD * Cy + Cs + L * (2 * Cx)
  have hK : 0 < K := by dsimp [K]; positivity
  let derivY := fun u => -D (x u) * y u - spring (x u) + (q (x u) - q (x (u - τ)))
  have hDle (t : ℝ) (ht : 0 ≤ t) : |D (x t)| ≤ CD :=
    hDmax (abs_le.mp (hbounds t ht).1)
  have hSpring (t : ℝ) (ht : 0 ≤ t) : |spring (x t)| ≤ Cs := by
    have hxt := abs_le.mp (hbounds t ht).1
    have h1 := (neg_abs_le (spring (-Cx))).trans (hs.monotone hxt.1)
    have h2 := (hs.monotone hxt.2).trans (le_abs_self (spring Cx))
    exact abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans h1, h2.trans (le_max_right _ _)⟩
  have hyDerivBound (t : ℝ) (ht : τ ≤ t) : |derivY t| ≤ K := by
    have ht0 := hτ.trans ht
    have hd := mul_le_mul (hDle t ht0) (hbounds t ht0).2.1 (abs_nonneg _) hCD
    have hdiff := (abs_sub (x t) (x (t - τ))).trans
      (add_le_add (hbounds t ht0).1 (hbounds (t - τ) (sub_nonneg.mpr ht)).1)
    have hf := (hq (x t) (x (t - τ))).trans (mul_le_mul_of_nonneg_left hdiff hL)
    have htri := abs_add_le (-D (x t) * y t - spring (x t)) (q (x t) - q (x (t - τ)))
    have htri' := abs_sub (-D (x t) * y t) (spring (x t))
    rw [abs_mul, abs_neg] at htri'
    change _ ≤ 1 + CD * Cy + Cs + L * (2 * Cx)
    dsimp only [derivY]
    linarith [hSpring t ht0]
  have hvel : Tendsto y atTop (𝓝 0) := velocity_tendsto_zero hy hK
    (S := τ) (fun s t hs' hst =>
      abs_sub_le_of_abs_slope hst hy.continuousOn (fun u hu => hy' u (hτ.trans_lt (hs'.trans_lt hu.1)))
        (fun u hu => hyDerivBound u (hs'.trans hu.1.le)))
    (fun t ht => (hbounds t ht).2.2)
  refine ⟨position_tendsto_zero hx hy hx' hy' hs hs0 hvel ?_, hvel⟩
  rw [Metric.tendsto_atTop] at hvel ⊢
  intro ε hε
  let η := ε / (1 + CD + L * τ)
  have hden : 0 < 1 + CD + L * τ := by positivity
  have hη : 0 < η := div_pos hε hden
  obtain ⟨T, hT⟩ := hvel η hη
  refine ⟨max 0 T + τ, fun t ht => ?_⟩
  have ht' : max 0 T ≤ t - τ := by linarith
  have hs0' : 0 ≤ t - τ := (le_max_left 0 T).trans ht'
  have ht0 : 0 ≤ t := by linarith
  have hsmall (u : ℝ) (hu : t - τ ≤ u) : |y u| ≤ η := by
    have h := hT u (((le_max_right 0 T).trans ht').trans hu)
    simpa only [Real.dist_eq, sub_zero] using h.le
  have hmotion := motion_of_small_velocity hx hx' hs0' (sub_le_self t hτ)
    (fun u hu => hsmall u hu.1.le)
  have hDterm := mul_le_mul (hDle t ht0) (hsmall t (sub_le_self t hτ)) (abs_nonneg _) hCD
  have hQterm := (hq (x t) (x (t - τ))).trans (mul_le_mul_of_nonneg_left hmotion hL)
  have hcancel : derivY t + spring (x t) = -D (x t) * y t + (q (x t) - q (x (t - τ))) := by
    dsimp [derivY]; ring
  change dist (derivY t + spring (x t)) 0 < ε
  rw [Real.dist_eq, sub_zero, hcancel]
  calc
    _ ≤ |-D (x t) * y t| + |q (x t) - q (x (t - τ))| := abs_add_le _ _
    _ ≤ CD * η + L * (η * (t - (t - τ))) := by rw [abs_mul, abs_neg]; exact add_le_add hDterm hQterm
    _ = ε - η := by
      rw [show t - (t - τ) = τ by ring]
      have hEq : η * (1 + CD + L * τ) = ε := by dsimp [η]; field_simp
      linarith
    _ < ε := by linarith

end SDMEnergy

namespace Bio.glucose_insulin_sdm_global_stability

open SDMEnergy

private theorem hill_nonneg_local {α γ : ℝ} (hα : 0 < α) (z : ℝ) :
    0 ≤ hill α γ z := by
  unfold hill
  have hn := Real.rpow_nonneg (le_max_right z 0) γ
  have hp := Real.rpow_pos_of_pos hα γ
  exact div_nonneg hn (add_nonneg hp.le hn)

private theorem hill_pos_local {α γ z : ℝ} (hα : 0 < α) (hz : 0 < z) :
    0 < hill α γ z := by
  unfold hill
  rw [max_eq_left hz.le]
  have hp := Real.rpow_pos_of_pos hα γ
  have hz' := Real.rpow_pos_of_pos hz γ
  exact div_pos hz' (add_pos hp hz')

private theorem hill_continuous_local {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) :
    Continuous (hill α γ) := by
  have hnum : Continuous (fun z : ℝ => (max z 0) ^ γ) :=
    (continuous_id.max continuous_const).rpow_const (fun _ => Or.inr hγ.le)
  exact hnum.div (continuous_const.add hnum) (fun z => by
    have := Real.rpow_pos_of_pos hα γ
    have := Real.rpow_nonneg (le_max_right z 0) γ
    positivity)

private theorem hill_monotone_local {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) :
    Monotone (hill α γ) := by
  intro u v huv
  have hu := Real.rpow_nonneg (le_max_right u 0) γ
  have hv := Real.rpow_nonneg (le_max_right v 0) γ
  have hαp := Real.rpow_pos_of_pos hα γ
  have hpow := Real.rpow_le_rpow (le_max_right u 0) (max_le_max_right 0 huv) hγ.le
  unfold hill
  rw [div_le_div_iff₀ (add_pos_of_pos_of_nonneg hαp hu) (add_pos_of_pos_of_nonneg hαp hv)]
  nlinarith only [mul_le_mul_of_nonneg_left hpow hαp.le]

private theorem unique_equilibrium {a b c d e α γ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e)
    (hα : 0 < α) (hγ : 0 < γ) : ∃! B, IsPositiveEquilibrium a b c d e α γ B := by
  let response := fun G => (d / c) * hill α γ G
  let loss := fun G => e * G + a * G * response G
  have hresp : ∀ G, 0 ≤ response G :=
    fun G => mul_nonneg (div_nonneg hd.le hc.le) (hill_nonneg_local hα G)
  have heq : StrictMonoOn loss (Ici 0) := by
    intro G hG H _ hGH
    have hmono : response G ≤ response H :=
      mul_le_mul_of_nonneg_left (hill_monotone_local hα hγ hGH.le) (by positivity)
    have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hGH.le ha.le) hmono (hresp G)
      (mul_nonneg ha.le (hG.trans hGH.le))
    have hlin := mul_lt_mul_of_pos_left hGH he
    change e * G + a * G * response G < e * H + a * H * response H
    linarith
  have hcont : Continuous loss :=
    (continuous_const.mul continuous_id).add
      ((continuous_const.mul continuous_id).mul ((hill_continuous_local hα hγ).const_mul _))
  have hzero : loss 0 = 0 := by simp [loss]
  have hupper : b ≤ loss (b / e) := by
    have hpos : 0 ≤ a * (b / e) * response (b / e) := by
      exact mul_nonneg (mul_nonneg ha.le (div_nonneg hb.le he.le)) (hresp _)
    have hcancel : e * (b / e) = b := by field_simp
    dsimp [loss]; linarith
  obtain ⟨G, hG, hval⟩ := intermediate_value_Icc (show 0 ≤ b / e by positivity)
    hcont.continuousOn (show b ∈ Icc (loss 0) (loss (b / e)) from
      ⟨by simpa only [hzero] using hb.le, hupper⟩)
  have hGpos : 0 < G := by
    by_contra! h
    rw [le_antisymm h hG.1, hzero] at hval
    linarith
  have hIpos : 0 < response G := mul_pos (div_pos hd hc) (hill_pos_local hα hGpos)
  refine ⟨(G, response G), ⟨hGpos, hIpos, ?_, ?_⟩, ?_⟩
  · change b - e * G - a * G * response G = 0
    change e * G + a * G * response G = b at hval
    linarith
  · change d * hill α γ G - c * response G = 0
    dsimp [response]; field_simp; ring
  · rintro ⟨H, J⟩ ⟨hH, hJ, h₁, h₂⟩
    change 0 < H at hH
    change d * hill α γ H - c * J = 0 at h₂
    have hJ' : J = response H := by dsimp [response]; field_simp; linarith
    have hH' : loss H = b := by
      change b - e * H - a * H * J = 0 at h₁
      change e * H + a * H * response H = b
      rw [← hJ']; linarith
    exact Prod.ext (heq.injOn hH.le hGpos.le (hH'.trans hval.symm))
      (hJ'.trans (congrArg response (heq.injOn hH.le hGpos.le (hH'.trans hval.symm))))

theorem continuous_clamp_time {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0)) :
    Continuous (fun t => f (max t 0)) :=
  hf.comp_continuous (continuous_id.max continuous_const) (fun t => le_max_right t 0)

private theorem positive_of_linear {f f' k : ℝ → ℝ}
    (hf : ContinuousOn f (Ici 0)) (hk : ContinuousOn k (Ici 0)) (h0 : 0 < f 0)
    (hf' : ∀ t > 0, HasDerivAt f (f' t) t)
    (hforcing : ∀ t > 0, 0 ≤ f' t + k t * f t) :
    ∀ t ≥ 0, 0 < f t := by
  let A := primitive (fun t => k (max t 0))
  have hA := primitive_continuous (continuous_clamp_time hk)
  intro t ht
  have h := slope_lower (a := 0) (b := t) (C := 0) ht
    (f := fun t => Real.exp (A t) * f t)
    (((Real.continuous_exp.comp hA).continuousOn.mul hf).mono (fun _ hu => hu.1))
    (f' := fun t => Real.exp (A t) * (f' t + k t * f t))
    (fun u hu => by
      have hAd := primitive_hasDerivAt (continuous_clamp_time hk) u
      rw [max_eq_left hu.1.le] at hAd
      exact (hAd.exp.mul (hf' u hu.1)).congr_deriv (by ring))
    (fun u hu => mul_nonneg (Real.exp_pos _).le (hforcing u hu.1))
  have hA0 : A 0 = 0 := primitive_zero _
  rw [zero_mul, hA0, Real.exp_zero, one_mul, sub_nonneg] at h
  exact pos_of_mul_pos_right (h0.trans_le h) (Real.exp_pos _).le

private theorem solution_positive {a b c d e α γ τ : ℝ}
    (hb : 0 < b) (hd : 0 < d) (hα : 0 < α) (hτ : 0 ≤ τ)
    {G I : ℝ → ℝ} (hsol : IsSolution a b c d e α γ τ G I) :
    ∀ t ≥ -τ, 0 < G t ∧ 0 < I t := by
  have hsub : Ici (0 : ℝ) ⊆ Ici (-τ) := fun _ h => (neg_nonpos.mpr hτ).trans h
  have hGc := hsol.1.mono hsub
  have hIc := hsol.2.1.mono hsub
  have hi := hsol.2.2.1 0 ⟨neg_nonpos.mpr hτ, le_rfl⟩
  have hG := positive_of_linear hGc
    (k := fun t => e + a * I t) (continuousOn_const.add (hIc.const_mul a)) hi.1 hsol.2.2.2.1
    (fun u _ => by nlinarith only [hb])
  have hI := positive_of_linear hIc (k := fun _ => c) continuousOn_const hi.2 hsol.2.2.2.2
    (fun u _ => by
      have hp := mul_nonneg hd.le (hill_nonneg_local (γ := γ) hα (G (u - τ)))
      linarith only [hp])
  intro u hu
  by_cases hu0 : 0 ≤ u
  · exact ⟨hG u hu0, hI u hu0⟩
  · exact hsol.2.2.1 u ⟨hu, (lt_of_not_ge hu0).le⟩

noncomputable def logPosition (G : ℝ → ℝ) (Gb t : ℝ) : ℝ := Real.log (G t / Gb)
noncomputable def velocity (G I : ℝ → ℝ) (a b e t : ℝ) : ℝ :=
  b / G (max t 0) - e - a * I (max t 0)

noncomputable def feedback (a d α γ Gb z : ℝ) : ℝ :=
  a * d * (hill α γ (Gb * Real.exp z) - hill α γ Gb)

private theorem logistic_expression {α γ Gb : ℝ} (hα : 0 < α) (hGb : 0 < Gb) (z : ℝ) :
    hill α γ (Gb * Real.exp z) = 1 / (1 + (α / Gb) ^ γ * Real.exp (-(γ * z))) := by
  rw [hill, max_eq_left (mul_pos hGb (Real.exp_pos z)).le,
    Real.div_rpow hα.le hGb.le, Real.exp_neg,
    Real.mul_rpow hGb.le (Real.exp_pos z).le, ← Real.exp_mul]
  have hαp := Real.rpow_pos_of_pos hα γ
  have hGbp := Real.rpow_pos_of_pos hGb γ
  have hEp := Real.exp_pos (z * γ)
  rw [mul_comm γ z]
  have hden : 0 < 1 + α ^ γ / Gb ^ γ * (Real.exp (z * γ))⁻¹ := by positivity
  have hden' : 0 < α ^ γ + Gb ^ γ * Real.exp (z * γ) := by positivity
  field_simp
  ring

private theorem logistic_slope {α γ Gb : ℝ} (hα : 0 < α) (hGb : 0 < Gb) (z : ℝ) :
    HasDerivAt (fun z => hill α γ (Gb * Real.exp z))
      (γ * hill α γ (Gb * Real.exp z) * (1 - hill α γ (Gb * Real.exp z))) z := by
  simp only [logistic_expression hα hGb]
  let A := (α / Gb) ^ γ
  have hA : 0 < A := Real.rpow_pos_of_pos (div_pos hα hGb) _
  have hlin : HasDerivAt (fun u : ℝ => -(γ * u)) (-γ) z := by
    exact (((hasDerivAt_id z).const_mul γ).neg).congr_deriv (by simp)
  have hden := (hlin.exp.const_mul A).const_add 1
  have hn : 1 + A * Real.exp (-(γ * z)) ≠ 0 := by positivity
  refine ((hasDerivAt_const z (1 : ℝ)).div hden hn).congr_deriv ?_
  change _ = γ * (1 / (1 + A * Real.exp (-(γ * z)))) *
    (1 - 1 / (1 + A * Real.exp (-(γ * z))))
  field_simp
  ring

theorem feedback_lipschitz {a d α γ Gb : ℝ} (ha : 0 < a) (hd : 0 < d)
    (hα : 0 < α) (hγ : 0 < γ) (hGb : 0 < Gb) (u v : ℝ) :
    |feedback a d α γ Gb u - feedback a d α γ Gb v| ≤ (a * d * γ / 4) * |u - v| := by
  let H := fun z => hill α γ (Gb * Real.exp z)
  let q := feedback a d α γ Gb
  let q' := fun z => a * d * (γ * H z * (1 - H z))
  have hq' (z : ℝ) : HasDerivAt q (q' z) z :=
    ((logistic_slope hα hGb z).sub_const (hill α γ Gb)).const_mul (a * d)
  have hcont : Continuous q := continuous_iff_continuousAt.mpr fun z => (hq' z).continuousAt
  have hbound (z : ℝ) : |q' z| ≤ a * d * γ / 4 := by
    have hn : 0 ≤ H z := hill_nonneg_local hα _
    have h1 : H z ≤ 1 := by
      rw [show H z = _ from logistic_expression hα hGb z]
      have hp := Real.rpow_pos_of_pos (div_pos hα hGb) γ
      exact (div_le_one (by positivity)).mpr
        (le_add_of_nonneg_right (mul_nonneg hp.le (Real.exp_pos _).le))
    have hq0 : 0 ≤ q' z := by
      dsimp only [q']; exact mul_nonneg (mul_nonneg ha.le hd.le)
        (mul_nonneg (mul_nonneg hγ.le hn) (sub_nonneg.mpr h1))
    have hh : H z * (1 - H z) ≤ 1 / 4 := by
      nlinarith only [sq_nonneg (H z - 1 / 2)]
    rw [abs_of_nonneg hq0]
    dsimp only [q']
    nlinarith only [mul_le_mul_of_nonneg_left hh
      (show 0 ≤ a * d * γ from by positivity)]
  change |q u - q v| ≤ (a * d * γ / 4) * |u - v|
  rcases le_total v u with huv | hvu
  · rw [abs_of_nonneg (sub_nonneg.mpr huv)]
    exact abs_sub_le_of_abs_slope huv hcont.continuousOn (fun z _ => hq' z) (fun z _ => hbound z)
  · rw [abs_sub_comm (u : ℝ), abs_of_nonneg (sub_nonneg.mpr hvu), abs_sub_comm (q u)]
    exact abs_sub_le_of_abs_slope hvu hcont.continuousOn (fun z _ => hq' z) (fun z _ => hbound z)

noncomputable def spring (a b c d α γ Gb z : ℝ) : ℝ :=
  c * (b / Gb) * (1 - Real.exp (-z)) + feedback a d α γ Gb z

noncomputable def damping (b c Gb z : ℝ) : ℝ :=
  c + (b / Gb) * Real.exp (-z)

private theorem spring_strictMono {a b c d α γ Gb : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (hα : 0 < α) (hγ : 0 < γ) (hGb : 0 < Gb) :
    StrictMono (spring a b c d α γ Gb) := by
  intro u v huv
  have he := Real.exp_lt_exp.mpr (neg_lt_neg huv)
  have hlin := mul_lt_mul_of_pos_left (sub_lt_sub_left he 1)
    (show 0 < c * (b / Gb) by positivity)
  have hmon := hill_monotone_local hα hγ
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr huv.le) hGb.le)
  have hdiff := mul_le_mul_of_nonneg_left (sub_le_sub_right hmon (hill α γ Gb))
    (mul_nonneg ha.le hd.le)
  exact add_lt_add_of_lt_of_le hlin hdiff

@[simp] theorem spring_zero (a b c d α γ Gb : ℝ) : spring a b c d α γ Gb 0 = 0 := by
  simp [spring, feedback]

theorem spring_continuous {a b c d α γ Gb : ℝ} (hα : 0 < α) (hγ : 0 < γ) :
    Continuous (spring a b c d α γ Gb) := by
  unfold spring feedback
  exact ((continuous_const.sub (Real.continuous_exp.comp continuous_id.neg)).const_mul _).add
    ((((hill_continuous_local hα hγ).comp (Real.continuous_exp.const_mul Gb)).sub
      continuous_const).const_mul _)

private theorem exp_logPosition {G : ℝ → ℝ} {Gb t : ℝ} (hGb : 0 < Gb) (hG : 0 < G t) :
    Gb * Real.exp (logPosition G Gb t) = G t := by
  rw [logPosition, Real.exp_log (div_pos hG hGb)]
  field_simp

private theorem exp_neg_logPosition {G : ℝ → ℝ} {b Gb t : ℝ}
    (hGb : 0 < Gb) (hG : 0 < G t) :
    (b / Gb) * Real.exp (-logPosition G Gb t) = b / G t := by
  rw [logPosition, Real.exp_neg, Real.exp_log (div_pos hG hGb)]
  field_simp

private theorem glucose_eq_recovery {G I : ℝ → ℝ} {a b e t Gb : ℝ}
    (hGb : 0 < Gb) (hGt : 0 < G t) (ha : a ≠ 0) (ht : 0 ≤ t) :
    (Gb * Real.exp (logPosition G Gb t),
      ((b / Gb) * Real.exp (-logPosition G Gb t) - e - velocity G I a b e t) / a) =
        (G t, I t) := by
  apply Prod.ext (exp_logPosition hGb hGt)
  change ((b / Gb) * Real.exp (-logPosition G Gb t) - e - velocity G I a b e t) / a = I t
  rw [exp_neg_logPosition hGb hGt, velocity, max_eq_left ht]
  field_simp
  ring

private theorem equilibrium_ratio {a b c d e α γ Gb Ib : ℝ}
    (heq : IsPositiveEquilibrium a b c d e α γ (Gb, Ib)) :
    b / Gb = e + a * Ib := by
  apply (div_eq_iff heq.1.ne').mpr
  have h : b - e * Gb - a * Gb * Ib = 0 := heq.2.2.1
  nlinarith only [h]

private theorem coordinate_equations {a b c d e α γ τ Gb Ib : ℝ}
    {G I : ℝ → ℝ} (hτ : 0 ≤ τ) (hsol : IsSolution a b c d e α γ τ G I)
    (hpos : ∀ t ≥ -τ, 0 < G t) (heq : IsPositiveEquilibrium a b c d e α γ (Gb, Ib)) :
    let x := logPosition G Gb
    let y := velocity G I a b e
    ContinuousOn x (Ici (-τ)) ∧ Continuous y ∧
    (∀ t > 0, HasDerivAt x (y t) t) ∧
    (∀ t > 0, HasDerivAt y (-damping b c Gb (x t) * y t - spring a b c d α γ Gb (x t) +
      (feedback a d α γ Gb (x t) - feedback a d α γ Gb (x (t - τ)))) t) := by
  let x := logPosition G Gb
  let y := velocity G I a b e
  have hGb : 0 < Gb := heq.1
  have hsub : Ici (0 : ℝ) ⊆ Ici (-τ) := fun _ h => (neg_nonpos.mpr hτ).trans h
  have hx : ContinuousOn x (Ici (-τ)) := (hsol.1.div_const Gb).log
    (fun t ht => (div_pos (hpos t ht) hGb).ne')
  have hGc := continuous_clamp_time (hsol.1.mono hsub)
  have hIc := continuous_clamp_time (hsol.2.1.mono hsub)
  have hy : Continuous y :=
    (((continuous_const.div hGc (fun t => (hpos _ (hsub (le_max_right t 0))).ne')).sub
      continuous_const).sub (hIc.const_mul a))
  have happlyY (t : ℝ) (ht : 0 ≤ t) : y t = b / G t - e - a * I t := by
    simp [y, velocity, max_eq_left ht]
  have hGder (t : ℝ) (ht : 0 < t) : HasDerivAt G (G t * y t) t := by
    have hGt := (hpos t (hsub ht.le)).ne'
    refine (hsol.2.2.2.1 t ht).congr_deriv ?_
    rw [happlyY t ht.le]
    field_simp
  refine ⟨hx, hy, fun t ht => ?_, fun t ht => ?_⟩
  · have hGt : 0 < G t := hpos t (hsub ht.le)
    refine (((hGder t ht).div_const Gb).log (div_pos hGt hGb).ne').congr_deriv ?_
    field_simp
    rfl
  · have hGt : 0 < G t := hpos t (hsub ht.le)
    have hdelay : 0 < G (t - τ) := hpos _ (by linarith)
    have hraw := (((hasDerivAt_const t b).div (hGder t ht) hGt.ne').sub_const e).sub
      ((hsol.2.2.2.2 t ht).const_mul a)
    have hraw' := hraw.congr_of_eventuallyEq (f₁ := y) (by
      filter_upwards [lt_mem_nhds ht] with u hu
      exact happlyY u hu.le)
    refine hraw'.congr_deriv ?_
    dsimp only [damping, spring, feedback, x]
    rw [exp_logPosition hGb hGt, exp_logPosition hGb hdelay,
      exp_neg_logPosition hGb hGt]
    have hterm : (0 * G t - b * (G t * y t)) / G t ^ 2 = -(b / G t) * y t := by
      field_simp; ring
    rw [hterm]
    have hyEq := happlyY t ht.le
    have hbalance : d * hill α γ Gb = c * Ib := by linarith only [heq.2.2.2]
    have hGbEq := equilibrium_ratio heq
    have hcancel : c * (b / Gb) * (1 - Real.exp (-logPosition G Gb t)) =
        c * (b / Gb) - c * (b / G t) := by
      have hh := exp_neg_logPosition (b := b) hGb hGt
      linear_combination -c * hh
    rw [hcancel]
    linear_combination c * hyEq - a * hbalance + c * hGbEq

private noncomputable def encode (a b e Gb : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (Real.log (p.1 / Gb), b / p.1 - e - a * p.2)

private noncomputable def decode (a b e Gb : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (Gb * Real.exp p.1, ((b / Gb) * Real.exp (-p.1) - e - p.2) / a)

private theorem encode_continuousAt {a b e Gb Ib : ℝ} (hGb : 0 < Gb) :
    ContinuousAt (encode a b e Gb) (Gb, Ib) := by
  have hf : ContinuousAt (fun p : ℝ × ℝ => p.1) (Gb, Ib) := continuous_fst.continuousAt
  have hs : ContinuousAt (fun p : ℝ × ℝ => p.2) (Gb, Ib) := continuous_snd.continuousAt
  exact ((hf.div_const Gb).log (div_pos hGb hGb).ne').prodMk
    (((continuousAt_const.div hf hGb.ne').sub continuousAt_const).sub (hs.const_mul a))

private theorem decode_continuous (a b e Gb : ℝ) : Continuous (decode a b e Gb) := by
  have hf := Real.continuous_exp.comp (continuous_fst : Continuous (fun p : ℝ × ℝ => p.1))
  have hg := Real.continuous_exp.comp (continuous_fst.neg :
    Continuous (fun p : ℝ × ℝ => -p.1))
  exact (hf.const_mul Gb).prodMk
    ((((hg.const_mul (b / Gb)).sub continuous_const).sub continuous_snd).div_const a)

private theorem encode_equilibrium {a b c d e α γ Gb Ib : ℝ}
    (heq : IsPositiveEquilibrium a b c d e α γ (Gb, Ib)) :
    encode a b e Gb (Gb, Ib) = (0, 0) := by
  have hGb : 0 < Gb := heq.1
  unfold encode
  simp only [div_self hGb.ne', Real.log_one, equilibrium_ratio heq]
  congr 1
  ring

private theorem decode_equilibrium {a b c d e α γ Gb Ib : ℝ} (ha : 0 < a)
    (heq : IsPositiveEquilibrium a b c d e α γ (Gb, Ib)) :
    decode a b e Gb (0, 0) = (Gb, Ib) := by
  unfold decode
  simp only [neg_zero, Real.exp_zero, mul_one, sub_zero, equilibrium_ratio heq]
  congr 1
  field_simp
  ring

private theorem stability_from_estimate {a b c d e α γ τ Gb Ib L δ : ℝ}
    (ha : 0 < a) (hτ : 0 ≤ τ)
    (heq : IsPositiveEquilibrium a b c d e α γ (Gb, Ib))
    {W : ℝ → ℝ} (hW0 : W 0 = 0) (hW : Continuous W)
    (hsmallEnergy : ∀ ε > 0, ∃ k > 0, ∀ x y, y ^ 2 / 2 + W x < k → |x| < ε ∧ |y| < ε)
    (hEstimate : ∀ {G I : ℝ → ℝ}, IsSolution a b c d e α γ τ G I →
      ∀ {M : ℝ}, (∀ u ∈ Icc (-τ) 0, |logPosition G Gb 0 - logPosition G Gb u| ≤ M) →
      ∀ t ≥ 0, (velocity G I a b e t) ^ 2 / 2 + W (logPosition G Gb t) ≤
        (velocity G I a b e 0) ^ 2 / 2 + W (logPosition G Gb 0) +
          ((L * M) ^ 2 / (2 * δ)) * τ)
    (hpositive : ∀ {G I : ℝ → ℝ}, IsSolution a b c d e α γ τ G I → ∀ t ≥ 0, 0 < G t) :
    ∀ ε > 0, ∃ r > 0, ∀ G I : ℝ → ℝ, IsSolution a b c d e α γ τ G I →
      (∀ s ∈ Icc (-τ) 0, |G s - Gb| < r ∧ |I s - Ib| < r) →
      ∀ t ≥ 0, |G t - Gb| < ε ∧ |I t - Ib| < ε := by
  intro ε hε
  obtain ⟨εxy, hεxy, hdec⟩ := Metric.continuousAt_iff.mp
    ((decode_continuous a b e Gb).continuousAt (x := ((0, 0) : ℝ × ℝ))) ε hε
  rw [decode_equilibrium ha heq] at hdec
  obtain ⟨k, hk, hxy⟩ := hsmallEnergy εxy hεxy
  let penalty := fun M : ℝ => (L * M) ^ 2 / (2 * δ) * τ
  have hpen : Continuous penalty :=
    (((continuous_id.const_mul L).pow 2).div_const _).mul_const _
  obtain ⟨M, hM, hMv⟩ := Metric.continuousAt_iff.mp
    (hpen.continuousAt (x := (0 : ℝ))) (k / 2) (by positivity)
  let m := M / 2
  have hm : 0 < m := by dsimp [m]; positivity
  have hpenm : penalty m < k / 2 := by
    have h := hMv (x := m) (by rw [Real.dist_eq, sub_zero, abs_of_pos hm]; dsimp [m]; linarith)
    have hpen0 : penalty 0 = 0 := by simp [penalty]
    rw [hpen0, Real.dist_eq, sub_zero] at h
    exact (le_abs_self _).trans_lt h
  have henc := encode_continuousAt (a := a) (b := b) (e := e) (Ib := Ib) heq.1
  obtain ⟨r₁, hr₁, hlog⟩ := Metric.continuousAt_iff.mp henc (m / 2) (by positivity)
  rw [encode_equilibrium heq] at hlog
  let energy := fun p : ℝ × ℝ => p.2 ^ 2 / 2 + W p.1
  have hE : Continuous energy := ((continuous_snd.pow 2).div_const 2).add (hW.comp continuous_fst)
  obtain ⟨r₂, hr₂, hinit⟩ := Metric.continuousAt_iff.mp
    (hE.continuousAt.comp henc) (k / 2) (by positivity)
  have h(init : ℝ × ℝ) (hi : dist init (Gb, Ib) < r₂) : energy (encode a b e Gb init) < k / 2 := by
    have h := hinit hi
    have h0 : energy (encode a b e Gb (Gb, Ib)) = 0 := by
      rw [encode_equilibrium heq]; simp [energy, hW0]
    change dist (energy (encode a b e Gb init)) (energy (encode a b e Gb (Gb, Ib))) < k / 2 at h
    rw [h0, Real.dist_eq, sub_zero] at h
    exact (le_abs_self _).trans_lt h
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun G I hsol hhist t ht => ?_⟩
  have hsDist (u : ℝ) (hu : u ∈ Icc (-τ) 0) : dist (G u, I u) (Gb, Ib) < min r₁ r₂ := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_lt_iff.mpr (hhist u hu)
  have h0mem : (0 : ℝ) ∈ Icc (-τ) 0 := ⟨neg_nonpos.mpr hτ, le_rfl⟩
  have hxs (u : ℝ) (hu : u ∈ Icc (-τ) 0) : |logPosition G Gb u| < m / 2 := by
    have hl := hlog ((hsDist u hu).trans_le (min_le_left _ _))
    rw [Prod.dist_eq, Real.dist_eq, sub_zero] at hl
    exact (le_max_left _ _).trans_lt hl
  have hbound (u : ℝ) (hu : u ∈ Icc (-τ) 0) :
      |logPosition G Gb 0 - logPosition G Gb u| ≤ m := by
    have htri := abs_sub (logPosition G Gb 0) (logPosition G Gb u)
    linarith [hxs 0 h0mem, hxs u hu]
  have hE0 := h (G 0, I 0) ((hsDist 0 h0mem).trans_le (min_le_right _ _))
  have hE0' : (velocity G I a b e 0) ^ 2 / 2 + W (logPosition G Gb 0) < k / 2 := by
    simpa [energy, encode, velocity, logPosition] using hE0
  have hEt := hEstimate hsol hbound t ht
  change _ ≤ _ + penalty m at hEt
  have hsmall : (velocity G I a b e t) ^ 2 / 2 + W (logPosition G Gb t) < k := by
    linarith
  obtain ⟨hx, hy⟩ := hxy _ _ hsmall
  have hrec : dist (logPosition G Gb t, velocity G I a b e t) (0, 0) < εxy := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
    exact max_lt_iff.mpr ⟨hx, hy⟩
  have hres := hdec hrec
  rw [show decode a b e Gb (logPosition G Gb t, velocity G I a b e t) = (G t, I t) from
    glucose_eq_recovery heq.1 (hpositive hsol t ht) ha.ne' ht,
    Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hres
  exact max_lt_iff.mp hres

/-- Sufficient delay condition for global asymptotic stability in the SDM. -/
theorem gas_of_small_delay {a b c d e α γ τ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e)
    (hα : 0 < α) (hγ : 0 < γ) (hτ : 0 ≤ τ)
    (hmargin : (a * d * γ / 4) * τ < c) :
    GASAtFittedParameters a b c d e α γ τ := by
  refine ⟨unique_equilibrium ha hb hc hd he hα hγ, ?_⟩
  rintro ⟨Gb, Ib⟩ heq
  have hGb : 0 < Gb := heq.1
  let S := spring a b c d α γ Gb
  let D := damping b c Gb
  let W := primitive S
  let L := a * d * γ / 4
  let δ := c - L * τ
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hδ : 0 < δ := sub_pos.mpr hmargin
  have hS := spring_continuous (a := a) (b := b) (c := c) (d := d) (Gb := Gb) hα hγ
  have hW := primitive_hasDerivAt hS
  have hW0 : W 0 = 0 := primitive_zero _
  have hs := spring_strictMono ha hb hc hd hα hγ hGb
  have hs0 : S 0 = 0 := spring_zero _ _ _ _ _ _ _
  have hq := feedback_lipschitz ha hd hα hγ hGb
  have hD : Continuous D :=
    continuous_const.add ((Real.continuous_exp.comp continuous_id.neg).const_mul _)
  have hDc (z : ℝ) : c ≤ D z := by
    unfold D damping
    have : 0 ≤ (b / Gb) * Real.exp (-z) := by positivity
    linarith
  have hpos {G I : ℝ → ℝ} (hsol : IsSolution a b c d e α γ τ G I) (t : ℝ) (ht : -τ ≤ t) :
      0 < G t := (solution_positive hb hd hα hτ hsol t ht).1
  have hEstimate {G I : ℝ → ℝ} (hsol : IsSolution a b c d e α γ τ G I)
      {M : ℝ} (hM : ∀ u ∈ Icc (-τ) 0, |logPosition G Gb 0 - logPosition G Gb u| ≤ M)
      (t : ℝ) (ht : 0 ≤ t) :
      (velocity G I a b e t) ^ 2 / 2 + W (logPosition G Gb t) +
        δ / 2 * squareEnergy (velocity G I a b e) t ≤
      (velocity G I a b e 0) ^ 2 / 2 + W (logPosition G Gb 0) + ((L * M) ^ 2 / (2 * δ)) * τ := by
    obtain ⟨hx, hy, hx', hy'⟩ := coordinate_equations hτ hsol (hpos hsol) heq
    have hxn := hx.mono (show Ici (0 : ℝ) ⊆ Ici (-τ) from fun _ hu => (neg_nonpos.mpr hτ).trans hu)
    have hEn := delay_equation_energy hτ hL hδ hxn hy hx' hy' hW hq
      (fun u _ => hDc (logPosition G Gb u)) hM ht
    have hmem := mul_nonneg (div_nonneg hL (by norm_num : (0 : ℝ) ≤ 2)) (memory_nonneg hτ ht hy)
    have hpen := mul_le_mul_of_nonneg_left (min_le_right t τ)
      (show 0 ≤ (L * M) ^ 2 / (2 * δ) by positivity)
    change (velocity G I a b e t) ^ 2 / 2 + W (logPosition G Gb t) +
        (L / 2) * memory τ (velocity G I a b e) t + δ / 2 * squareEnergy (velocity G I a b e) t ≤
      (velocity G I a b e 0) ^ 2 / 2 + W (logPosition G Gb 0) + ((L * M) ^ 2 / (2 * δ)) * min t τ at hEn
    linarith only [hEn, hmem, hpen]
  constructor
  · exact stability_from_estimate (L := L) (δ := δ) ha hτ heq hW0 (primitive_continuous hS)
      (fun ε hε => small_energy hW hW0 hs hs0 hε)
      (fun {G I} hsol {_} hM t ht => by
        have h := hEstimate hsol hM t ht
        obtain ⟨_, hy, _, _⟩ := coordinate_equations hτ hsol (hpos hsol) heq
        have hF : 0 ≤ squareEnergy (velocity G I a b e) t := by
          simpa only [squareEnergy_zero] using squareEnergy_mono hy ht
        linarith [mul_nonneg (show 0 ≤ δ / 2 by positivity) hF])
      (fun {_ _} hsol t ht => hpos hsol t ((neg_nonpos.mpr hτ).trans ht))
  · intro G I hsol
    obtain ⟨hx, hy, hx', hy'⟩ := coordinate_equations hτ hsol (hpos hsol) heq
    have hx0 := hx.mono (show Ici (0 : ℝ) ⊆ Ici (-τ) from fun _ hu => (neg_nonpos.mpr hτ).trans hu)
    obtain ⟨M, _, hM⟩ := exists_history_bound hτ (hx.mono (fun _ hu => hu.1))
    have conv := attractivity_of_energy hτ hL hδ hx0 hy hx' hy' hW hW0 hs hs0 hq hD (hEstimate hsol hM)
    have hconv := conv.1.prodMk_nhds conv.2
    have hrec := ((decode_continuous a b e Gb).continuousAt.tendsto).comp hconv
    rw [decode_equilibrium ha heq] at hrec
    have hp : Tendsto (fun t => (G t, I t)) atTop (𝓝 (Gb, Ib)) := by
      refine hrec.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact glucose_eq_recovery hGb (hpos hsol t ((neg_nonpos.mpr hτ).trans ht)) ha.ne' ht
    change Tendsto G atTop (𝓝 Gb) ∧ Tendsto I atTop (𝓝 Ib)
    exact ⟨continuous_fst.continuousAt.tendsto.comp hp, continuous_snd.continuousAt.tendsto.comp hp⟩

theorem proof : type_of% @statement := by
  constructor <;> apply gas_of_small_delay <;> norm_num

end Bio.glucose_insulin_sdm_global_stability

/-!
Existence and uniqueness for the glucose–insulin single-delay model
with arbitrary positive continuous histories and strictly positive delay.
-/

open Filter Set
open scoped Topology Interval

namespace Bio.glucose_insulin_sdm_global_stability

open SDMEnergy

private theorem from_hasDerivAt {f : ℝ → ℝ} (hf : Continuous f) (T t : ℝ) :
    HasDerivAt (fun v => ∫ s in T..v, f s) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable T t)
    hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

private theorem from_continuous {f : ℝ → ℝ} (hf : Continuous f) (T : ℝ) :
    Continuous (fun v => ∫ s in T..v, f s) :=
  continuous_iff_continuousAt.mpr fun t => (from_hasDerivAt hf T t).continuousAt

private noncomputable def linearFlow (T z : ℝ) (k f : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-(∫ s in T..t, k s)) *
    (z + ∫ s in T..t, Real.exp (∫ v in T..s, k v) * f s)

@[simp] private theorem linearFlow_start (T z : ℝ) (k f : ℝ → ℝ) :
    linearFlow T z k f T = z := by
  simp [linearFlow]

private theorem linearFlow_hasDerivAt {k f : ℝ → ℝ}
    (hk : Continuous k) (hf : Continuous f) (T z t : ℝ) :
    HasDerivAt (linearFlow T z k f) (f t - k t * linearFlow T z k f t) t := by
  let A := fun u => ∫ s in T..u, k s
  have hA : HasDerivAt A (k t) t := from_hasDerivAt hk T t
  have hcont : Continuous (fun u => Real.exp (A u) * f u) :=
    (Real.continuous_exp.comp (from_continuous hk T)).mul hf
  have hK := from_hasDerivAt hcont T t
  refine (hA.neg.exp.mul (hK.const_add z)).congr_deriv ?_
  change Real.exp (-(A t)) * (-k t) * (z + ∫ s in T..t, Real.exp (A s) * f s) +
    Real.exp (-(A t)) * (Real.exp (A t) * f t) =
      f t - k t * (Real.exp (-(A t)) * (z + ∫ s in T..t, Real.exp (A s) * f s))
  have hcancel : Real.exp (-(A t)) * (Real.exp (A t) * f t) = f t := by
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  rw [hcancel]
  ring

private theorem linearFlow_continuous {k f : ℝ → ℝ}
    (hk : Continuous k) (hf : Continuous f) (T z : ℝ) :
    Continuous (linearFlow T z k f) :=
  continuous_iff_continuousAt.mpr fun t => (linearFlow_hasDerivAt hk hf T z t).continuousAt

private noncomputable def splice (T : ℝ) (f g : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t ≤ T then f t else g t

private theorem splice_le {T t : ℝ} {f g : ℝ → ℝ} (ht : t ≤ T) :
    splice T f g t = f t := if_pos ht

private theorem splice_ge {T t : ℝ} {f g : ℝ → ℝ} (ht : T ≤ t) (h : f T = g T) :
    splice T f g t = g t := by
  rcases ht.eq_or_lt with he | hl
  · subst t
    rw [splice_le le_rfl, h]
  · exact if_neg (not_le_of_gt hl)

private theorem splice_continuous {T : ℝ} {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (h : f T = g T) :
    Continuous (splice T f g) :=
  Continuous.if_le hf hg continuous_id continuous_const (fun t ht => by
    change t = T at ht
    simpa only [ht] using h)

/-- The integral equation crosses the junction using continuity and adjacent integrals. -/
private theorem splice_integral {T U : ℝ} {f g left right rhs : ℝ → ℝ}
    (hT : 0 ≤ T) (hfg : f T = g T) (hg : Continuous g) (hrhs : Continuous rhs)
    (hleft : ∀ t ∈ Icc 0 T, f t = f 0 + ∫ u in 0..t, left u)
    (hRightDeriv : ∀ t ∈ Ioo T U, HasDerivAt g (right t) t)
    (hl : EqOn rhs left (Icc 0 T)) (hr : EqOn rhs right (Icc T U))
    (t : ℝ) (ht : t ∈ Icc 0 U) :
    splice T f g t = splice T f g 0 + ∫ u in 0..t, rhs u := by
  have hbefore (v : ℝ) (hv : v ∈ Icc 0 T) : f v = f 0 + ∫ u in 0..v, rhs u := by
    have h := hleft v hv
    have hi : (∫ u in 0..v, rhs u) = ∫ u in 0..v, left u := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hv.1]
      exact fun u hu => hl ⟨hu.1, hu.2.trans hv.2⟩
    rw [hi]
    exact h
  rw [splice_le hT]
  by_cases h : t ≤ T
  · rw [splice_le h]
    exact hbefore t ⟨ht.1, h⟩
  · have hTt := (le_of_not_ge h)
    rw [splice_ge hTt hfg]
    have hder : ∀ u ∈ Ioo T t, HasDerivAt g (rhs u) u := fun u hu =>
      (hRightDeriv u ⟨hu.1, hu.2.trans_le ht.2⟩).congr_deriv (hr
        ⟨hu.1.le, hu.2.le.trans ht.2⟩).symm
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hTt hg.continuousOn hder
      (hrhs.intervalIntegrable T t)
    have hcat := intervalIntegral.integral_add_adjacent_intervals
      (μ := MeasureTheory.volume) (hrhs.intervalIntegrable 0 T) (hrhs.intervalIntegrable T t)
    linarith [hbefore T ⟨hT, le_rfl⟩]

private structure Curves where
  G : ℝ → ℝ
  I : ℝ → ℝ

private structure DelaySystem where
  τ : ℝ
  b : ℝ
  c : ℝ
  production : ℝ → ℝ
  removal : ℝ → ℝ

private def glucoseRhs (p : DelaySystem) (z : Curves) (t : ℝ) : ℝ :=
  p.b - p.removal (z.I t) * z.G t

private def insulinRhs (p : DelaySystem) (z : Curves) (t : ℝ) : ℝ :=
  p.production (z.G (t - p.τ)) - p.c * z.I t

private structure IntegralSegment (p : DelaySystem) (T : ℝ) (z : Curves) : Prop where
  continuousG : Continuous z.G
  continuousI : Continuous z.I
  glucose : ∀ t ∈ Icc 0 T, z.G t = z.G 0 + ∫ u in 0..t, glucoseRhs p z u
  insulin : ∀ t ∈ Icc 0 T, z.I t = z.I 0 + ∫ u in 0..t, insulinRhs p z u

private theorem glucose_rhs_cont {p : DelaySystem} (hk : Continuous p.removal)
    {z : Curves} (hG : Continuous z.G) (hI : Continuous z.I) :
    Continuous (glucoseRhs p z) :=
  continuous_const.sub ((hk.comp hI).mul hG)

private theorem insulin_rhs_cont {p : DelaySystem} (hf : Continuous p.production)
    {z : Curves} (hG : Continuous z.G) (hI : Continuous z.I) :
    Continuous (insulinRhs p z) :=
  (hf.comp (hG.comp (continuous_id.sub continuous_const))).sub (hI.const_mul p.c)

private noncomputable def nextInsulin (p : DelaySystem) (T : ℝ) (z : Curves) : ℝ → ℝ :=
  linearFlow T (z.I T) (fun _ => p.c) (fun t => p.production (z.G (t - p.τ)))

private noncomputable def nextGlucose (p : DelaySystem) (T : ℝ) (z : Curves) : ℝ → ℝ :=
  linearFlow T (z.G T) (fun t => p.removal (nextInsulin p T z t)) (fun _ => p.b)

private noncomputable def extend (p : DelaySystem) (T : ℝ) (z : Curves) : Curves :=
  ⟨splice T z.G (nextGlucose p T z), splice T z.I (nextInsulin p T z)⟩

private theorem extend_old (p : DelaySystem) (T : ℝ) (z : Curves) (t : ℝ) (ht : t ≤ T) :
    (extend p T z).G t = z.G t ∧ (extend p T z).I t = z.I t :=
  ⟨splice_le ht, splice_le ht⟩

private theorem extend_new (p : DelaySystem) (T : ℝ) (z : Curves) (t : ℝ) (ht : T ≤ t) :
    (extend p T z).G t = nextGlucose p T z t ∧ (extend p T z).I t = nextInsulin p T z t :=
  ⟨splice_ge ht (linearFlow_start ..).symm, splice_ge ht (linearFlow_start ..).symm⟩

private theorem extend_valid {p : DelaySystem} (hd : 0 ≤ p.τ)
    (hf : Continuous p.production) (hk : Continuous p.removal)
    {T : ℝ} (hT : 0 ≤ T) {z : Curves} (hz : IntegralSegment p T z) :
    IntegralSegment p (T + p.τ) (extend p T z) := by
  let nxt := extend p T z
  have hfi : Continuous (fun t => p.production (z.G (t - p.τ))) :=
    hf.comp (hz.continuousG.comp (continuous_id.sub continuous_const))
  have hi : Continuous (nextInsulin p T z) :=
    linearFlow_continuous continuous_const hfi _ _
  have hg : Continuous (nextGlucose p T z) :=
    linearFlow_continuous (hk.comp hi) continuous_const _ _
  have hgStart : z.G T = nextGlucose p T z T := (linearFlow_start ..).symm
  have hiStart : z.I T = nextInsulin p T z T := (linearFlow_start ..).symm
  have hgc : Continuous nxt.G := splice_continuous hz.continuousG hg hgStart
  have hic : Continuous nxt.I := splice_continuous hz.continuousI hi hiStart
  have hlG : EqOn (glucoseRhs p nxt) (glucoseRhs p z) (Icc 0 T) := fun t ht => by
    obtain ⟨hg', hi'⟩ := extend_old p T z t ht.2
    simp only [glucoseRhs, nxt, hi', hg']
  have hlI : EqOn (insulinRhs p nxt) (insulinRhs p z) (Icc 0 T) := fun t ht => by
    have hg' := (extend_old p T z (t - p.τ) ((sub_le_self t hd).trans ht.2)).1
    have hi' := (extend_old p T z t ht.2).2
    simp only [insulinRhs, nxt, hg', hi']
  let rightG := fun t => p.b - p.removal (nextInsulin p T z t) * nextGlucose p T z t
  let rightI := fun t => p.production (z.G (t - p.τ)) - p.c * nextInsulin p T z t
  have hrG : EqOn (glucoseRhs p nxt) rightG (Icc T (T + p.τ)) := fun t ht => by
    obtain ⟨hg', hi'⟩ := extend_new p T z t ht.1
    simp only [glucoseRhs, nxt, rightG, hi', hg']
  have hrI : EqOn (insulinRhs p nxt) rightI (Icc T (T + p.τ)) := fun t ht => by
    have hg' := (extend_old p T z (t - p.τ) (by linarith [ht.2])).1
    have hi' := (extend_new p T z t ht.1).2
    simp only [insulinRhs, nxt, rightI, hg', hi']
  exact ⟨hgc, hic,
    splice_integral hT hgStart hg (glucose_rhs_cont hk hgc hic) hz.glucose
      (fun t _ => linearFlow_hasDerivAt (hk.comp hi) continuous_const T _ t) hlG hrG,
    splice_integral hT hiStart hi (insulin_rhs_cont hf hgc hic) hz.insulin
      (fun t _ => linearFlow_hasDerivAt continuous_const hfi T _ t) hlI hrI⟩

private noncomputable def projectHistory (τ t : ℝ) : ℝ := max (-τ) (min t 0)

private theorem projectHistory_mem {τ : ℝ} (hτ : 0 ≤ τ) (t : ℝ) :
    projectHistory τ t ∈ Icc (-τ) 0 :=
  ⟨le_max_left _ _, max_le (neg_nonpos.mpr hτ) (min_le_right _ _)⟩

private theorem projectHistory_eq {τ t : ℝ} (ht : t ∈ Icc (-τ) 0) :
    projectHistory τ t = t := by
  simp only [projectHistory, min_eq_left ht.2, max_eq_right ht.1]

private noncomputable def extendHistory (τ : ℝ) (z : Curves) : Curves :=
  ⟨fun t => z.G (projectHistory τ t), fun t => z.I (projectHistory τ t)⟩

private theorem initial_valid {p : DelaySystem} (hτ : 0 ≤ p.τ)
    {z : Curves} (hG : ContinuousOn z.G (Icc (-p.τ) 0))
    (hI : ContinuousOn z.I (Icc (-p.τ) 0)) :
    IntegralSegment p 0 (extendHistory p.τ z) := by
  have hh : Continuous (projectHistory p.τ) :=
    continuous_const.max (continuous_id.min continuous_const)
  refine ⟨hG.comp_continuous hh (projectHistory_mem hτ), hI.comp_continuous hh (projectHistory_mem hτ),
    ?_, ?_⟩
  all_goals
    intro t ht
    rw [le_antisymm ht.2 ht.1]
    simp

private noncomputable def stage (p : DelaySystem) (z : Curves) : ℕ → Curves
  | 0 => z
  | n + 1 => extend p ((n : ℝ) * p.τ) (stage p z n)

private theorem step_time (p : DelaySystem) (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) * p.τ = (n : ℝ) * p.τ + p.τ := by push_cast; ring

private theorem stage_valid {p : DelaySystem} (hτ : 0 ≤ p.τ)
    (hf : Continuous p.production) (hk : Continuous p.removal) {z : Curves}
    (hz : IntegralSegment p 0 z) (n : ℕ) :
    IntegralSegment p ((n : ℝ) * p.τ) (stage p z n) := by
  induction n with
  | zero => simpa [stage] using hz
  | succ n ih =>
    rw [step_time]
    exact extend_valid hτ hf hk (mul_nonneg (Nat.cast_nonneg n) hτ) ih

private theorem stage_compatible {p : DelaySystem} (hτ : 0 ≤ p.τ)
    (z : Curves) {n m : ℕ} (hnm : n ≤ m) {t : ℝ} (ht : t ≤ (n : ℝ) * p.τ) :
    (stage p z m).G t = (stage p z n).G t ∧ (stage p z m).I t = (stage p z n).I t := by
  induction hnm with
  | refl => exact ⟨rfl, rfl⟩
  | @step m hnm ih =>
    have hm : t ≤ (m : ℝ) * p.τ :=
      ht.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hnm) hτ)
    obtain ⟨hg, hi⟩ := extend_old p ((m : ℝ) * p.τ) (stage p z m) t hm
    exact ⟨hg.trans ih.1, hi.trans ih.2⟩

private noncomputable def stageIndex (τ t : ℝ) : ℕ := ⌈t / τ⌉₊

private theorem le_stageIndex_time {τ : ℝ} (hτ : 0 < τ) (t : ℝ) :
    t ≤ (stageIndex τ t : ℝ) * τ :=
  (div_le_iff₀ hτ).mp (Nat.le_ceil (t / τ))

private noncomputable def global (p : DelaySystem) (z : Curves) : Curves :=
  ⟨fun t => (stage p z (stageIndex p.τ t)).G t, fun t => (stage p z (stageIndex p.τ t)).I t⟩

private theorem global_eq_stage {p : DelaySystem} (hτ : 0 < p.τ) (z : Curves)
    (n : ℕ) {t : ℝ} (ht : t ≤ (n : ℝ) * p.τ) :
    (global p z).G t = (stage p z n).G t ∧ (global p z).I t = (stage p z n).I t := by
  rcases le_total n (stageIndex p.τ t) with hn | hn
  · exact stage_compatible hτ.le z hn ht
  · obtain ⟨hg, hi⟩ := stage_compatible hτ.le z hn (le_stageIndex_time hτ t)
    exact ⟨hg.symm, hi.symm⟩

private theorem global_continuous {p : DelaySystem} (hτ : 0 < p.τ)
    (hf : Continuous p.production) (hk : Continuous p.removal) {z : Curves}
    (hz : IntegralSegment p 0 z) :
    Continuous (global p z).G ∧ Continuous (global p z).I := by
  have hpatch (t : ℝ) : ∃ n : ℕ, ∀ᶠ u in 𝓝 t,
      (global p z).G u = (stage p z n).G u ∧ (global p z).I u = (stage p z n).I u := by
    refine ⟨stageIndex p.τ t + 1, ?_⟩
    have ht := le_stageIndex_time hτ t
    have ht' : t < ((stageIndex p.τ t + 1 : ℕ) : ℝ) * p.τ := by
      rw [step_time]
      linarith
    filter_upwards [gt_mem_nhds ht'] with u hu
    exact global_eq_stage hτ z _ hu.le
  constructor
  · refine continuous_iff_continuousAt.mpr fun t => ?_
    obtain ⟨n, hn⟩ := hpatch t
    exact (stage_valid hτ.le hf hk hz n).continuousG.continuousAt.congr_of_eventuallyEq
      (hn.mono fun _ hu => hu.1)
  · refine continuous_iff_continuousAt.mpr fun t => ?_
    obtain ⟨n, hn⟩ := hpatch t
    exact (stage_valid hτ.le hf hk hz n).continuousI.continuousAt.congr_of_eventuallyEq
      (hn.mono fun _ hu => hu.2)

private theorem global_integral {p : DelaySystem} (hτ : 0 < p.τ)
    (hf : Continuous p.production) (hk : Continuous p.removal) {z : Curves}
    (hz : IntegralSegment p 0 z) (t : ℝ) (ht : 0 ≤ t) :
    (global p z).G t = (global p z).G 0 + (∫ u in 0..t, glucoseRhs p (global p z) u) ∧
    (global p z).I t = (global p z).I 0 + (∫ u in 0..t, insulinRhs p (global p z) u) := by
  let n := stageIndex p.τ t
  have htn : t ≤ (n : ℝ) * p.τ := le_stageIndex_time hτ t
  obtain ⟨hg, hi⟩ := global_eq_stage hτ z n htn
  obtain ⟨hg0, hi0⟩ := global_eq_stage hτ z n (ht.trans htn)
  have hGint : (∫ u in 0..t, glucoseRhs p (global p z) u) =
      ∫ u in 0..t, glucoseRhs p (stage p z n) u := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht]
    intro u hu
    obtain ⟨hgu, hiu⟩ := global_eq_stage hτ z n (hu.2.trans htn)
    simp only [glucoseRhs, hgu, hiu]
  have hIint : (∫ u in 0..t, insulinRhs p (global p z) u) =
      ∫ u in 0..t, insulinRhs p (stage p z n) u := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht]
    intro u hu
    have hgu := (global_eq_stage hτ z n ((sub_le_self u hτ.le).trans (hu.2.trans htn))).1
    have hiu := (global_eq_stage hτ z n (hu.2.trans htn)).2
    simp only [insulinRhs, hgu, hiu]
  rw [hg, hi, hg0, hi0, hGint, hIint]
  have hs := stage_valid hτ.le hf hk hz n
  exact ⟨hs.glucose t ⟨ht, htn⟩, hs.insulin t ⟨ht, htn⟩⟩

private theorem global_derivative {p : DelaySystem} (hτ : 0 < p.τ)
    (hf : Continuous p.production) (hk : Continuous p.removal) {z : Curves}
    (hz : IntegralSegment p 0 z) :
    (∀ t > 0, HasDerivAt (global p z).G (glucoseRhs p (global p z) t) t) ∧
    (∀ t > 0, HasDerivAt (global p z).I (insulinRhs p (global p z) t) t) := by
  obtain ⟨hg, hi⟩ := global_continuous hτ hf hk hz
  constructor
  · intro t ht
    refine ((from_hasDerivAt (glucose_rhs_cont hk hg hi) 0 t).const_add ((global p z).G 0))
      |>.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds ht] with u hu
    exact (global_integral hτ hf hk hz u hu.le).1
  · intro t ht
    refine ((from_hasDerivAt (insulin_rhs_cont hf hg hi) 0 t).const_add ((global p z).I 0))
      |>.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds ht] with u hu
    exact (global_integral hτ hf hk hz u hu.le).2

/-- Initial value uniqueness on a closed interval for a linear scalar equation. -/
private theorem linear_unique {k f g source : ℝ → ℝ} (hk : Continuous k)
    {T U : ℝ} (hf : ContinuousOn f (Icc T U)) (hg : ContinuousOn g (Icc T U))
    (hinit : f T = g T)
    (hdf : ∀ t ∈ Ioo T U, HasDerivAt f (source t - k t * f t) t)
    (hdg : ∀ t ∈ Ioo T U, HasDerivAt g (source t - k t * g t) t) :
    EqOn f g (Icc T U) := by
  intro t ht
  let A := fun u => ∫ s in T..u, k s
  let w := fun u => Real.exp (A u) * (f u - g u)
  have hc : ContinuousOn w (Icc T U) :=
    ((Real.continuous_exp.comp (from_continuous hk T)).continuousOn.mul (hf.sub hg))
  have hd (u : ℝ) (hu : u ∈ Ioo T t) : HasDerivAt w 0 u := by
    have hu' : u ∈ Ioo T U := ⟨hu.1, hu.2.trans_le ht.2⟩
    refine (((from_hasDerivAt hk T u).exp).mul ((hdf u hu').sub (hdg u hu'))).congr_deriv ?_
    simp only [Pi.sub_apply]
    ring
  have hwEq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (hc.mono (Icc_subset_Icc le_rfl ht.2)) hd intervalIntegrable_const
  have hw0 : w T = 0 := by simp [w, hinit]
  rw [hw0, sub_zero, intervalIntegral.integral_const, smul_zero] at hwEq
  have hzero : Real.exp (A t) * (f t - g t) = 0 := hwEq.symm
  exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left (Real.exp_pos _).ne')

private structure Evolution (p : DelaySystem) (z : Curves) : Prop where
  continuousG : ContinuousOn z.G (Ici (-p.τ))
  continuousI : ContinuousOn z.I (Ici (-p.τ))
  glucose : ∀ t > 0, HasDerivAt z.G (glucoseRhs p z t) t
  insulin : ∀ t > 0, HasDerivAt z.I (insulinRhs p z t) t

private theorem evolution_unique {p : DelaySystem} (hτ : 0 < p.τ)
    (hk : Continuous p.removal) {z w : Curves}
    (hz : Evolution p z) (hw : Evolution p w) (hwi : Continuous w.I)
    (hHistoryG : EqOn z.G w.G (Icc (-p.τ) 0)) (hHistoryI : EqOn z.I w.I (Icc (-p.τ) 0)) :
    EqOn z.G w.G (Ici (-p.τ)) ∧ EqOn z.I w.I (Ici (-p.τ)) := by
  have hsteps (n : ℕ) :
      EqOn z.G w.G (Icc (-p.τ) ((n : ℝ) * p.τ)) ∧
      EqOn z.I w.I (Icc (-p.τ) ((n : ℝ) * p.τ)) := by
    induction n with
    | zero => simpa only [Nat.cast_zero, zero_mul] using And.intro hHistoryG hHistoryI
    | succ n ih =>
      rw [step_time]
      let T := (n : ℝ) * p.τ
      have hT : 0 ≤ T := mul_nonneg (Nat.cast_nonneg n) hτ.le
      have hTmem : T ∈ Icc (-p.τ) T := ⟨(neg_nonpos.mpr hτ.le).trans hT, le_rfl⟩
      have hdom : Icc T (T + p.τ) ⊆ Ici (-p.τ) := fun _ h => hTmem.1.trans h.1
      have hI : EqOn z.I w.I (Icc T (T + p.τ)) := by
        apply linear_unique (k := fun _ => p.c)
          (source := fun s => p.production (w.G (s - p.τ))) continuous_const
          (hz.continuousI.mono hdom) (hw.continuousI.mono hdom) (ih.2 hTmem)
        · intro s hs
          have hd : s - p.τ ∈ Icc (-p.τ) T :=
            ⟨by linarith [hs.1], by linarith [hs.2]⟩
          simpa only [insulinRhs, ih.1 hd] using hz.insulin s (hT.trans_lt hs.1)
        · exact fun s hs => hw.insulin s (hT.trans_lt hs.1)
      have hG : EqOn z.G w.G (Icc T (T + p.τ)) := by
        apply linear_unique (k := fun s => p.removal (w.I s)) (source := fun _ => p.b)
          (hk.comp hwi) (hz.continuousG.mono hdom) (hw.continuousG.mono hdom) (ih.1 hTmem)
        · intro s hs
          simpa only [glucoseRhs, hI (show s ∈ Icc T (T + p.τ) from ⟨hs.1.le, hs.2.le⟩)] using
            hz.glucose s (hT.trans_lt hs.1)
        · exact fun s hs => hw.glucose s (hT.trans_lt hs.1)
      constructor
      · intro t ht
        by_cases htT : t ≤ T
        · exact ih.1 ⟨ht.1, htT⟩
        · exact hG ⟨(lt_of_not_ge htT).le, ht.2⟩
      · intro t ht
        by_cases htT : t ≤ T
        · exact ih.2 ⟨ht.1, htT⟩
        · exact hI ⟨(lt_of_not_ge htT).le, ht.2⟩
  exact ⟨fun t ht => (hsteps (stageIndex p.τ t)).1 ⟨ht, le_stageIndex_time hτ t⟩,
    fun t ht => (hsteps (stageIndex p.τ t)).2 ⟨ht, le_stageIndex_time hτ t⟩⟩

private theorem continuous_hill_for_steps {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) :
    Continuous (hill α γ) := by
  have hnum : Continuous (fun z : ℝ => (max z 0) ^ γ) :=
    (continuous_id.max continuous_const).rpow_const (fun _ => Or.inr hγ.le)
  exact hnum.div (continuous_const.add hnum) (fun z => by
    have := Real.rpow_pos_of_pos hα γ
    have := Real.rpow_nonneg (le_max_right z 0) γ
    positivity)

/-- Every positive continuous history has a global solution, unique on its entire domain. -/
def WellPosedForPositiveHistories (a b c d e α γ τ : ℝ) : Prop :=
  ∀ g i : ℝ → ℝ,
    ContinuousOn g (Icc (-τ) 0) →
    ContinuousOn i (Icc (-τ) 0) →
    (∀ t ∈ Icc (-τ) 0, 0 < g t ∧ 0 < i t) →
    ∃ G I : ℝ → ℝ,
      IsSolution a b c d e α γ τ G I ∧
      EqOn G g (Icc (-τ) 0) ∧ EqOn I i (Icc (-τ) 0) ∧
      (∀ G' I' : ℝ → ℝ, IsSolution a b c d e α γ τ G' I' →
        EqOn G' g (Icc (-τ) 0) → EqOn I' i (Icc (-τ) 0) →
        EqOn G' G (Ici (-τ)) ∧ EqOn I' I (Ici (-τ)))

theorem well_posed_of_positive_delay {a b c d e α γ τ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hτ : 0 < τ) :
    WellPosedForPositiveHistories a b c d e α γ τ := by
  intro g i hg hi hpos
  let p : DelaySystem := ⟨τ, b, c, fun G => d * hill α γ G, fun I => e + a * I⟩
  let history : Curves := ⟨g, i⟩
  let init := extendHistory τ history
  let z := global p init
  have hτ' : 0 < p.τ := hτ
  have hf : Continuous p.production := (continuous_hill_for_steps hα hγ).const_mul d
  have hk : Continuous p.removal := continuous_const.add (continuous_id.const_mul a)
  have hinit : IntegralSegment p 0 init := initial_valid hτ.le hg hi
  obtain ⟨hGc, hIc⟩ := global_continuous hτ' hf hk hinit
  obtain ⟨hGd, hId⟩ := global_derivative hτ' hf hk hinit
  have hHistory (t : ℝ) (ht : t ∈ Icc (-τ) 0) : z.G t = g t ∧ z.I t = i t := by
    have h : t ≤ (0 : ℕ) * p.τ := by simpa using ht.2
    obtain ⟨hG, hI⟩ := global_eq_stage hτ' init 0 h
    change z.G t = g t ∧ z.I t = i t
    change z.G t = g (projectHistory τ t) at hG
    change z.I t = i (projectHistory τ t) at hI
    rw [projectHistory_eq ht] at hG hI
    exact ⟨hG, hI⟩
  have hInteraction (G I : ℝ) : b - (e + a * I) * G = b - e * G - a * G * I := by ring
  refine ⟨z.G, z.I, ⟨hGc.continuousOn, hIc.continuousOn, ?_, ?_, hId⟩,
    (fun t ht => (hHistory t ht).1), (fun t ht => (hHistory t ht).2), ?_⟩
  · intro t ht
    obtain ⟨hG, hI⟩ := hHistory t ht
    rw [hG, hI]
    exact hpos t ht
  · intro t ht
    exact (hGd t ht).congr_deriv (hInteraction _ _)
  · intro G' I' hsol hG' hI'
    let w : Curves := ⟨G', I'⟩
    have hw : Evolution p w :=
      ⟨hsol.1, hsol.2.1, (fun t ht => (hsol.2.2.2.1 t ht).congr_deriv (hInteraction _ _).symm),
        hsol.2.2.2.2⟩
    have hz : Evolution p z := ⟨hGc.continuousOn, hIc.continuousOn, hGd, hId⟩
    exact evolution_unique hτ' hk hw hz hIc
      (fun t ht => (hG' ht).trans (hHistory t ht).1.symm)
      (fun t ht => (hI' ht).trans (hHistory t ht).2.symm)

theorem fitted_have_unique_global_solutions :
    WellPosedForPositiveHistories
      (369212 / 1000000000 : ℝ) (124217 / 100000 : ℝ) (18146 / 100000 : ℝ)
      (189992 / 10000 : ℝ) (10081 / 10000000000 : ℝ) (102628 / 1000 : ℝ)
      (331137 / 100000 : ℝ) (101688 / 10000 : ℝ) ∧
    WellPosedForPositiveHistories
      (637576 / 10000000000 : ℝ) (246901 / 1000000 : ℝ) (9 / 100 : ℝ)
      (323333 / 10000 : ℝ) (1 / 20000 : ℝ) (160 : ℝ)
      (16 / 5 : ℝ) (85 / 4 : ℝ) := by
  constructor <;> apply well_posed_of_positive_delay <;> norm_num

/-- Global well-posedness for each positive continuous history, plus the full PR #120
    stability statement, on the same pair of exact parameter sets. -/
theorem fitted_well_posed_and_stable :
    (type_of% @fitted_have_unique_global_solutions) ∧ (type_of% @statement) :=
  ⟨fitted_have_unique_global_solutions, proof⟩


end Bio.glucose_insulin_sdm_global_stability
