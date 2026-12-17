import OMAStatements.S_mo_412641
namespace OMA.LeCam
open OMA.S_mo_412641 Set

variable {A X : Type} [Fintype A] [Fintype X]

private theorem law_iid (n : ℕ) {q : A → ℝ} (hq : q ∈ stdSimplex ℝ A) :
    iid n q ∈ stdSimplex ℝ (Fin n → A) := by
  refine ⟨fun x => Finset.prod_nonneg fun i _ => hq.1 _, ?_⟩
  simpa [iid, hq.2] using (Fintype.sum_pow q n).symm

private theorem avg_mem {p t : X → ℝ} (hp : p ∈ stdSimplex ℝ X) (ht : t ∈ Icc 0 1) :
    avg p t ∈ Icc 0 1 := by
  refine ⟨Finset.sum_nonneg fun i _ => mul_nonneg (hp.1 i) (ht.1 i), ?_⟩
  calc
    _ ≤ ∑ i, p i := Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (hp.1 i) (ht.2 i)
    _ = 1 := hp.2

private noncomputable def gap (p q t : X → ℝ) := ∑ i, (q i-p i)*t i

private theorem gap_eq (p q t : X → ℝ) : gap p q t = avg q t - avg p t := by
  simp [gap, avg, sub_mul, Finset.sum_sub_distrib]

private theorem gap_le (p q : X → ℝ) {t : X → ℝ} (ht : t ∈ Icc 0 1) :
    gap p q t ≤ tv p q := by
  apply Finset.sum_le_sum
  intro i _
  by_cases h : 0 ≤ q i - p i
  · rw [max_eq_left h]
    exact mul_le_of_le_one_right h (ht.2 i)
  · rw [max_eq_right (le_of_not_ge h)]
    exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) (ht.1 i)

private theorem achieves (p q : X → ℝ) : ∃ t ∈ Icc (0 : X → ℝ) 1, gap p q t = tv p q := by
  classical
  let t (i : X) : ℝ := if p i ≤ q i then 1 else 0
  refine ⟨t, ⟨fun i => by dsimp [t]; split <;> norm_num, fun i => by dsimp [t]; split <;> norm_num⟩, ?_⟩
  apply Finset.sum_congr rfl
  intro i _
  simp only [t]
  split_ifs with h
  · rw [mul_one, max_eq_left (sub_nonneg.mpr h)]
  · rw [mul_zero, max_eq_right (sub_nonpos.mpr (le_of_not_ge h))]

private theorem gap_mix_q (p q r t : X → ℝ) (a b : ℝ) (hab : a+b=1) :
    gap p (a • q + b • r) t = a * gap p q t + b * gap p r t := by
  unfold gap
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination -(p i * t i) * (congrArg (fun z => z) hab).symm

private theorem gap_mix_t (p q t u : X → ℝ) (a b : ℝ) :
    gap p q (a • t + b • u) = a * gap p q t + b * gap p q u := by
  unfold gap
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem separate (p : X → ℝ) (B : Set (X → ℝ)) (hB : B.Nonempty)
    (hlaw : B ⊆ stdSimplex ℝ X) (hsep : ∀ q ∈ convexHull ℝ B, 1/3 ≤ tv p q) :
    ∃ t ∈ Icc (0 : X → ℝ) 1, ∀ q ∈ B, 1/3 ≤ gap p q t := by
  let C := closure (convexHull ℝ B)
  let U := Icc (0 : X → ℝ) 1
  have hC : Convex ℝ C := (convex_convexHull ℝ B).closure
  have hU : Convex ℝ U := convex_Icc _ _
  have inc : B ⊆ C := (subset_convexHull ℝ B).trans subset_closure
  have kC : IsCompact C := (isCompact_stdSimplex ℝ X).of_isClosed_subset isClosed_closure
    (closure_minimal (convexHull_min hlaw (convex_stdSimplex ℝ X)) (isClosed_stdSimplex ℝ X))
  have sepC : ∀ q ∈ C, 1/3 ≤ tv p q := by
    apply closure_minimal (t := {q | 1/3 ≤ tv p q}) (fun q hq => hsep q hq)
    apply isClosed_le continuous_const
    unfold tv
    fun_prop
  obtain ⟨q,hq,t,ht,hs⟩ := Sion.exists_isSaddlePointOn (f := gap p) (hB.mono inc) hC kC
    (fun t _ => by apply ContinuousOn.lowerSemicontinuousOn; unfold gap; fun_prop)
    (fun t _ => (show ConvexOn ℝ C (fun q => gap p q t) from
      ⟨hC,fun q _ r _ a b _ _ hab => (gap_mix_q p q r t a b hab).le⟩).quasiconvexOn)
    hU (show U.Nonempty from ⟨0, le_rfl, by intro i; norm_num⟩) isCompact_Icc
    (fun q _ => by apply ContinuousOn.upperSemicontinuousOn; unfold gap; fun_prop)
    (fun q _ => (show ConcaveOn ℝ U (gap p q) from
      ⟨hU,fun t _ u _ a b _ _ _ => (gap_mix_t p q t u a b).ge⟩).quasiconcaveOn)
  obtain ⟨u,hu,heq⟩ := achieves p q
  refine ⟨t,ht, fun r hr => (sepC q hq).trans ?_⟩
  rw [← heq]
  exact hs r (inc hr) u hu
private def weight (p : X → ℝ) (x : X × X × X) := p x.1 * p x.2.1 * p x.2.2
private def tensor (f g h : X → ℝ) (x : X × X × X) := f x.1 * g x.2.1 * h x.2.2

private theorem average_tensor (p f g h : X → ℝ) :
    avg (weight p) (tensor f g h) = avg p f * avg p g * avg p h := by
  unfold avg
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  simp only [weight,tensor]
  rw [mul_assoc, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← mul_assoc, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

private theorem avg_one {p : X → ℝ} (hp : p ∈ stdSimplex ℝ X) : avg p 1 = 1 := by
  simpa [avg] using hp.2

private theorem weight_law {p : X → ℝ} (hp : p ∈ stdSimplex ℝ X) : weight p ∈ stdSimplex ℝ _ := by
  refine ⟨fun x => mul_nonneg (mul_nonneg (hp.1 _) (hp.1 _)) (hp.1 _), ?_⟩
  simpa [tensor, avg, hp.2] using average_tensor p 1 1 1

private def maj (a b c : ℝ) := a*b + a*(1-b)*c + (1-a)*b*c
private def amp (t : X → ℝ) (x : X × X × X) := maj (t x.1) (t x.2.1) (t x.2.2)
private def M (a : ℝ) := maj a a a

private theorem maj_nonneg {a b c : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1)
    (hc : c ∈ Icc 0 1) : 0 ≤ maj a b c := by
  obtain ⟨ha₀,ha₁⟩ := ha
  obtain ⟨hb₀,hb₁⟩ := hb
  obtain ⟨hc₀,hc₁⟩ := hc
  unfold maj
  positivity

private theorem amp_box {t : X → ℝ} (ht : t ∈ Icc 0 1) : amp t ∈ Icc 0 1 := by
  have H (i : X) : t i ∈ Icc 0 1 := ⟨ht.1 i, ht.2 i⟩
  constructor
  · intro x
    exact maj_nonneg (H _) (H _) (H _)
  · intro x
    change maj _ _ _ ≤ 1
    have hh (i : X) : 1 - t i ∈ Icc 0 1 := ⟨sub_nonneg.mpr (ht.2 i), sub_le_self _ (ht.1 i)⟩
    have h := maj_nonneg (hh x.1) (hh x.2.1) (hh x.2.2)
    unfold maj at *
    linarith

private theorem avg_sub {p : X → ℝ} (hp : p ∈ stdSimplex ℝ X) (t : X → ℝ) :
    avg p (fun x => 1-t x) = 1-avg p t := by
  simp [avg, mul_sub, Finset.sum_sub_distrib,hp.2]

private theorem avg_amp {p : X → ℝ} (hp : p ∈ stdSimplex ℝ X) (t : X → ℝ) :
    avg (weight p) (amp t) = M (avg p t) := by
  let s := fun i => 1-t i
  have e : (amp t) = tensor t t 1 + tensor t s t + tensor s t t := by
    funext x
    simp [amp, maj, tensor, s]
  rw [e]
  have add (u v : X × X × X → ℝ) : avg (weight p) (u + v) = avg (weight p) u + avg (weight p) v := by
    simp [avg, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  rw [add,add,average_tensor,average_tensor,average_tensor,avg_one hp,avg_sub hp t]
  simp [M,maj]

private theorem monoM {x y : ℝ} (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) (h : x ≤ y) : M x ≤ M y := by
  obtain ⟨hx₀,hx₁⟩ := hx
  obtain ⟨hy₀,hy₁⟩ := hy
  have hk : 0 ≤ 2*y*(1-y) + 2*x*(1-x) + y*(1-x) + x*(1-y) := by positivity
  have := mul_nonneg (sub_nonneg.mpr h) hk
  unfold M maj
  linarith
private theorem balanced_avg {p : X → ℝ} (hp : p ∈ stdSimplex ℝ X) (t : X → ℝ) (c : ℝ) :
    avg p (fun i => (t i + c)/2) = (avg p t + c)/2 := by
  unfold avg
  simp only [← mul_div_assoc, mul_add, ← Finset.sum_div, Finset.sum_add_distrib,
    ← Finset.sum_mul, hp.2, one_mul]

end OMA.LeCam

open OMA.S_mo_412641 OMA.LeCam Set

theorem OMA.solution : type_of% @OMA.S_mo_412641.main := by
  classical
  intro A _ D hD ε _ _ n
  let p := iid n D
  let B := iid n '' alternatives D ε
  have hp : p ∈ stdSimplex ℝ _ := law_iid n hD
  have law : B ⊆ stdSimplex ℝ _ := by
    rintro _ ⟨q,hq,rfl⟩
    exact law_iid n hq.1
  constructor
  · rintro ⟨t,ht,hnull,halt⟩ Q hQ
    have inc : B ⊆ {q | 1/3 ≤ gap p q t} := by
      rintro _ ⟨q,hq,rfl⟩
      change 1/3 ≤ gap p _ t
      rw [gap_eq]
      change avg p t ≤ 1/3 at hnull
      linarith [halt q hq]
    have hc : Convex ℝ {q | 1/3 ≤ gap p q t} := by
      intro q hq r hr a b ha hb hab
      change 1/3 ≤ gap p (a • q + b • r) t
      rw [gap_mix_q _ _ _ _ _ _ hab]
      change 1/3 ≤ gap p q t at hq
      change 1/3 ≤ gap p r t at hr
      linarith [mul_le_mul_of_nonneg_left hq ha, mul_le_mul_of_nonneg_left hr hb]
    exact (show 1/3 ≤ gap p Q t from convexHull_min inc hc hQ).trans (gap_le p Q ht)
  · intro cert
    by_cases hn : B.Nonempty
    · obtain ⟨t,ht,hs⟩ := separate p B hn law cert
      obtain ⟨q,hq⟩ := hn
      let c := 5/6 - avg p t
      have hc : c ∈ Icc 0 1 := by
        have h := hs q hq
        rw [gap_eq] at h
        have h₁ := (avg_mem (law hq) ht).2
        have h₂ := (avg_mem hp ht).1
        dsimp [c]
        constructor <;> linarith
      let u := fun i => (t i + c)/2
      have hu : u ∈ Icc 0 1 := by
        constructor
        · intro i
          change 0 ≤ (t i + c)/2
          exact div_nonneg (add_nonneg (ht.1 i) hc.1) (by norm_num)
        · intro i
          change (t i + c)/2 ≤ 1
          have hi : t i ≤ 1 := ht.2 i
          linarith [hc.2]
      have hu₀ : avg p u = 5/12 := by
        rw [show avg p u = _ from balanced_avg hp t c]
        dsimp [c]
        ring
      have hu₁ (q) (hq : q ∈ B) : 7/12 ≤ avg q u := by
        have h := hs q hq
        rw [gap_eq] at h
        rw [show avg q u = _ from balanced_avg (law hq) t c]
        dsimp [c]
        linarith
      refine ⟨amp (amp u), amp_box (amp_box hu), ?_, ?_⟩
      · change avg (weight (weight p)) _ ≤ 1/3
        rw [avg_amp (weight_law hp), avg_amp hp, hu₀]
        norm_num [M,maj]
      · intro q hq
        let r := iid n q
        have hin : r ∈ B := ⟨q,hq,rfl⟩
        have hr := law hin
        change 2/3 ≤ avg (weight (weight r)) _
        rw [avg_amp (weight_law hr), avg_amp hr]
        have he := avg_mem hr hu
        have he' := avg_mem (weight_law hr) (amp_box hu)
        rw [avg_amp hr] at he'
        have hm : M (7/12) ≤ M (avg r u) := monoM (by constructor <;> norm_num) he (hu₁ r hin)
        have hmm := monoM (by constructor <;> norm_num [M,maj] : M (7/12) ∈ Icc 0 1) he' hm
        exact (by norm_num [M,maj] : (2:ℝ)/3 ≤ M (M (7/12))).trans hmm
    · refine ⟨0, ⟨le_rfl,by intro i; norm_num⟩, by simp [avg], ?_⟩
      intro q hq
      exact (hn ⟨iid n q,q,hq,rfl⟩).elim
