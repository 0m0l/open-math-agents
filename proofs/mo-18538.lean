import OMAStatements.S_mo_18538
import Mathlib

open OMA.S_mo_18538
open Module

namespace OMA.P_mo_18538

def gain (f : ℚ → ℚ) (a : ℚ) : List ℚ → ℚ
  | [] => 0
  | b :: bs => (b-a)*f b + gain f b bs

lemma gain_cmp (f g : ℚ → ℚ) (a : ℚ) (bs : List ℚ)
    (hs : (a::bs).Pairwise (· < ·)) (h : ∀ q ∈ bs, f q ≤ g q) :
    gain f a bs ≤ gain g a bs ∧
      (gain f a bs = gain g a bs → ∀ q ∈ bs, f q = g q) := by
  induction bs generalizing a with
  | nil => simp [gain]
  | cons b bs ih =>
    have hab : a < b := (List.pairwise_cons.mp hs).1 b (by simp)
    have hb := h b (by simp)
    obtain ⟨hle, heq⟩ := ih b (List.pairwise_cons.mp hs).2 (fun q hq => h q (by simp [hq]))
    have hm := mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hab.le)
    simp only [gain]
    constructor
    · linarith
    · intro e q hq
      have em : (b-a)*f b = (b-a)*g b := by linarith
      have ef : f b = g b := by
        exact mul_left_cancel₀ (sub_ne_zero.mpr hab.ne') em
      have eg : gain f b bs = gain g b bs := by linarith
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ef
      · exact heq eg q hq

lemma gain_add (f g : ℚ → ℚ) (a : ℚ) (bs : List ℚ) :
    gain (fun q => f q + g q) a bs = gain f a bs + gain g a bs := by
  induction bs generalizing a with
  | nil => simp [gain]
  | cons b bs ih => simp only [gain, ih]; ring

lemma gain_mul (f : ℚ → ℚ) (c a : ℚ) (bs : List ℚ) :
    gain (fun q => c*f q) a bs = c*gain f a bs := by
  induction bs generalizing a with
  | nil => simp [gain]
  | cons b bs ih => simp only [gain, ih]; ring

lemma gain_congr (f g : ℚ → ℚ) (a : ℚ) (bs : List ℚ)
    (h : ∀ q ∈ bs, f q = g q) : gain f a bs = gain g a bs := by
  induction bs generalizing a with
  | nil => rfl
  | cons b bs ih =>
    simp only [gain, h b (by simp), ih b (fun q hq => h q (by simp [hq]))]

lemma gain_shift (f : ℚ → ℚ) (a c : ℚ) (bs : List ℚ) :
    gain (fun q => f (q-c)) (a+c) (bs.map (·+c)) = gain f a bs := by
  induction bs generalizing a with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons, gain, add_sub_cancel_right, ih]
    ring

lemma gain_zero (a : ℚ) (bs : List ℚ) : gain (fun _ => 0) a bs = 0 := by
  induction bs generalizing a with
  | nil => rfl
  | cons b bs ih => simp [gain, ih]

lemma gain_step (a t : ℚ) (bs : List ℚ) (hs : (a::bs).Pairwise (· < ·))
    (ht : t ∈ a::bs) :
    gain (fun q => if q ≤ t then 1 else 0) a bs = t-a := by
  induction bs generalizing a with
  | nil => simp at ht; simp [ht, gain]
  | cons b bs ih =>
    have hab := (List.pairwise_cons.mp hs).1 b (by simp)
    rcases List.mem_cons.mp ht with rfl | ht
    · have hz : gain (fun q => if q ≤ t then 1 else 0) t (b::bs) =
          gain (fun _ => 0) t (b::bs) := gain_congr _ _ _ _ (fun q hq => by
            have := (List.pairwise_cons.mp hs).1 q hq
            simp [not_le.mpr this])
      rw [hz]
      rw [gain_zero, sub_self]
    · have hbt : b ≤ t := by
        rcases List.mem_cons.mp ht with rfl | ht
        · exact le_rfl
        · exact ((List.pairwise_cons.mp (List.pairwise_cons.mp hs).2).1 t ht).le
      simp only [gain, if_pos hbt, mul_one, ih b (List.pairwise_cons.mp hs).2 ht]
      ring

section
variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V]
  [AddCommGroup W] [Module K W] [Module.Finite K W]

noncomputable def dim (S : Submodule K V) : ℚ := finrank K S

@[simp] lemma dim_bot : dim (⊥ : Submodule K V) = 0 := by simp [dim]

lemma dim_mono {S T : Submodule K V} (h : S ≤ T) : dim S ≤ dim T := by
  unfold dim
  exact_mod_cast Submodule.finrank_mono h

lemma dim_pos {S : Submodule K V} (h : S ≠ ⊥) : 0 < dim S := by
  have : finrank K S ≠ 0 := fun e => h (Submodule.finrank_eq_zero.mp e)
  unfold dim
  exact_mod_cast Nat.pos_of_ne_zero this

lemma degree (F : ℚ → Submodule K V) (a : ℚ) (bs : List ℚ) :
    filDeg F (a::bs) = a*dim (F a) + gain (fun q => dim (F q)) a bs := by
  induction bs generalizing a with
  | nil => simp [filDeg, dim, gain]
  | cons b bs ih => rw [filDeg, ih]; simp [gain, dim]; ring

lemma slope_single (S : Submodule K V) (F : ℚ → Submodule K V) (a : ℚ) (bs : List ℚ) :
    multiSlope S [F] (a::bs) = filDeg (subFil S F) (a::bs) / dim S := by
  simp [multiSlope, multiDeg, dim]

lemma single_norm (S : Submodule K V) (F : ℚ → Submodule K V) (a : ℚ) (bs : List ℚ)
    (h : F a = ⊤) (hn : S ≠ ⊥) :
    multiSlope S [F] (a::bs) = a + gain (fun q => dim (S ⊓ F q) / dim S) a bs := by
  rw [slope_single, degree]
  simp only [subFil, h, inf_top_eq]
  have he := gain_mul (fun q => dim (S ⊓ F q)) (dim S)⁻¹ a bs
  simp only [div_eq_mul_inv, mul_comm (dim S)⁻¹] at he ⊢
  rw [he]
  field_simp [(dim_pos hn).ne']

lemma shift_slope (S : Submodule K V) (F : ℚ → Submodule K V) (a c : ℚ) (bs : List ℚ)
    (h : F a = ⊤) (hn : S ≠ ⊥) :
    multiSlope S [shiftFil c F] ((a::bs).map (·+c)) =
      multiSlope S [F] (a::bs) + c := by
  rw [List.map_cons, single_norm S _ _ _ (by simpa [shiftFil]) hn, single_norm S F a bs h hn]
  simp only [shiftFil]
  rw [gain_shift (fun q => dim (S ⊓ F q) / dim S) a c bs]
  ring

lemma collapse (F : ℚ → Submodule K V) (a : ℚ) (bs : List ℚ)
    (hp : (⊤ : Submodule K V) ≠ ⊥)
    (h : IsValidFil F (a::bs)) (ss : IsSemistable [F] (a::bs)) :
    ∃ t ∈ a::bs, multiSlope ⊤ [F] (a::bs) = t ∧
      (∀ q ∈ a::bs, q ≤ t → F q = ⊤) ∧ (∀ q ∈ a::bs, t < q → F q = ⊥) := by
  classical
  have ha : F a = ⊤ := h.2.2 a rfl
  let s := (a::bs).toFinset.filter (fun q => F q ≠ ⊥)
  have hn : s.Nonempty := ⟨a, by simp [s, ha, hp]⟩
  let t := s.max' hn
  have ht := Finset.mem_filter.mp (s.max'_mem hn)
  have htm : t ∈ a::bs := List.mem_toFinset.mp ht.1
  have hbot : ∀ q ∈ a::bs, t < q → F q = ⊥ := by
    intro q hq hlt
    by_contra hne
    have hh : q ∈ s := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hq, hne⟩
    exact (not_le.mpr hlt) (s.le_max' q hh)
  have H : ∀ q ∈ a::bs, dim (F t ⊓ F q) / dim (F t) = if q ≤ t then 1 else 0 := by
    intro q hq
    split_ifs with hqt
    · rw [inf_eq_left.mpr (h.2.1 q t hqt), div_self (dim_pos ht.2).ne']
    · rw [hbot q hq (lt_of_not_ge hqt), inf_bot_eq, dim_bot, zero_div]
  have Hle : ∀ q ∈ bs, dim ((⊤ : Submodule K V) ⊓ F q) / dim (⊤ : Submodule K V) ≤
      if q ≤ t then 1 else 0 := by
    intro q hq
    split_ifs with hqt
    · apply (div_le_iff₀ (dim_pos hp)).2
      simpa using dim_mono (show (⊤ ⊓ F q) ≤ (⊤ : Submodule K V) from le_top)
    · rw [hbot q (by simp [hq]) (lt_of_not_ge hqt), inf_bot_eq, dim_bot, zero_div]
  obtain ⟨hle, heq⟩ := gain_cmp _ _ a bs h.1 Hle
  have hs := ss (F t) ht.2
  rw [single_norm _ _ _ _ ha ht.2, single_norm _ _ _ _ ha hp,
    gain_congr _ _ _ _ (fun q hq => H q (by simp [hq])), gain_step _ _ _ h.1 htm] at hs
  have hg := gain_step a t bs h.1 htm
  have e : gain (fun q => dim ((⊤ : Submodule K V) ⊓ F q) / dim (⊤ : Submodule K V)) a bs =
      gain (fun q => if q ≤ t then 1 else 0) a bs := by linarith
  refine ⟨t, htm, ?_, ?_, hbot⟩
  · rw [single_norm _ _ _ _ ha hp, e, hg]; ring
  · intro q hq hqt
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ha
    have hh := heq e q hq
    rw [if_pos hqt, top_inf_eq, div_eq_iff (dim_pos hp).ne', one_mul] at hh
    apply Submodule.eq_of_le_of_finrank_eq le_top
    unfold dim at hh
    exact_mod_cast hh

lemma deg_bot (Fs : List (ℚ → Submodule K V)) (qs : List ℚ) :
    multiDeg (Fs.map (subFil (⊥ : Submodule K V))) qs = 0 := by
  have z : ∀ F : ℚ → Submodule K V, filDeg (subFil ⊥ F) qs = 0 := by
    intro F
    cases qs with
    | nil => rfl
    | cons a bs =>
      rw [degree]
      simp only [subFil, bot_inf_eq, dim_bot, gain_zero, mul_zero, add_zero]
  induction Fs with
  | nil => rfl
  | cons F Fs ih => simpa [multiDeg, z] using ih

lemma semi_bound (Fs : List (ℚ → Submodule K V)) (qs : List ℚ)
    (ss : IsSemistable Fs qs) (S : Submodule K V) :
    multiDeg (Fs.map (subFil S)) qs ≤ multiSlope ⊤ Fs qs * dim S := by
  by_cases h : S = ⊥
  · subst S; simp [deg_bot]
  · exact (div_le_iff₀ (dim_pos h)).mp (ss S h)

lemma map_dim (T : V →ₗ[K] W) (S : Submodule K V) :
    dim S = dim (LinearMap.ker T ⊓ S) + dim (S.map T) := by
  have h := (T.domRestrict S).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype, inf_comm S] at h
  unfold dim
  exact_mod_cast (by omega : finrank K S = finrank K (↑(LinearMap.ker T ⊓ S) : Type) + finrank K (S.map T))

set_option maxHeartbeats 1000000 in
lemma map_deg (T : V →ₗ[K] W) (Fs : List (ℚ → Submodule K V)) (Gs : List (ℚ → Submodule K W))
    (a : ℚ) (bs : List ℚ) (hs : (a::bs).Pairwise (· < ·))
    (hf : ∀ F ∈ Fs, F a = ⊤) (hg : ∀ G ∈ Gs, G a = ⊤)
    (hm : List.Forall₂ (fun F G => ∀ q, Submodule.map T (F q) ≤ G q) Fs Gs) :
    multiDeg (Fs.map (subFil (⊤ : Submodule K V))) (a::bs) ≤
      multiDeg (Fs.map (subFil (LinearMap.ker T))) (a::bs) +
      multiDeg (Gs.map (subFil (LinearMap.range T))) (a::bs) := by
  induction hm with
  | nil => simp [multiDeg]
  | cons hfg hrest ih =>
    rename_i F G Fs Gs
    have fa := hf F (by simp)
    have ga := hg G (by simp)
    have hr := ih (fun F h => hf F (by simp [h])) (fun G h => hg G (by simp [h]))
    have hq : ∀ q, dim (F q) ≤ dim (LinearMap.ker T ⊓ F q) + dim (LinearMap.range T ⊓ G q) := by
      intro q
      rw [map_dim T (F q)]
      have hl : (F q).map T ≤ LinearMap.range T ⊓ G q :=
        le_inf (by rw [← LinearMap.range_domRestrict]; exact LinearMap.range_domRestrict_le_range _ _) (hfg q)
      have hl' := dim_mono hl
      linarith only [hl']
    have hd : dim (F a) = dim (LinearMap.ker T ⊓ F a) + dim (LinearMap.range T ⊓ G a) := by
      rw [fa, ga, inf_top_eq, inf_top_eq, map_dim T ⊤, Submodule.map_top, inf_top_eq]
    have hc := (gain_cmp (fun q => dim (F q))
      (fun q => dim (LinearMap.ker T ⊓ F q) + dim (LinearMap.range T ⊓ G q))
      a bs hs (fun q _ => hq q)).1
    rw [gain_add] at hc
    simp only [multiDeg, List.map_cons, List.sum_cons, List.map_map] at hr ⊢
    simp only [Function.comp_apply, degree, subFil, top_inf_eq] at hr ⊢
    linarith [congrArg (fun x => a*x) hd]

lemma map_conclusion (T : V →ₗ[K] W) (Fs : List (ℚ → Submodule K V)) (Gs : List (ℚ → Submodule K W))
    (a : ℚ) (bs : List ℚ) (hs : (a::bs).Pairwise (· < ·))
    (hf : ∀ F ∈ Fs, F a = ⊤) (hg : ∀ G ∈ Gs, G a = ⊤)
    (hm : List.Forall₂ (fun F G => ∀ q, Submodule.map T (F q) ≤ G q) Fs Gs)
    (sF : IsSemistable Fs (a::bs)) (sG : IsSemistable Gs (a::bs))
    (hp : (⊤ : Submodule K V) ≠ ⊥) :
    let μ := multiSlope (⊤ : Submodule K V) Fs (a::bs)
    let ν := multiSlope (⊤ : Submodule K W) Gs (a::bs)
    (ν < μ → T = 0) ∧ (μ = 0 → ν = 0 →
      (LinearMap.ker T ≠ ⊥ → multiSlope (LinearMap.ker T) Fs (a::bs) = 0) ∧
      (LinearMap.range T ≠ ⊥ → multiSlope (LinearMap.range T) Gs (a::bs) = 0)) := by
  dsimp
  have hdeg := map_deg T Fs Gs a bs hs hf hg hm
  have hk := semi_bound Fs (a::bs) sF (LinearMap.ker T)
  have hr := semi_bound Gs (a::bs) sG (LinearMap.range T)
  have hd := map_dim T (⊤ : Submodule K V)
  rw [inf_top_eq, Submodule.map_top] at hd
  have ht : multiSlope (⊤ : Submodule K V) Fs (a::bs) * dim (⊤ : Submodule K V) =
      multiDeg (Fs.map (subFil (⊤ : Submodule K V))) (a::bs) := by
    exact (div_mul_cancel₀ _ (dim_pos hp).ne')
  rw [← ht, hd, mul_add] at hdeg
  constructor
  · intro h
    by_contra hne
    have hpos := dim_pos (show LinearMap.range T ≠ ⊥ from fun e => hne (LinearMap.range_eq_bot.mp e))
    nlinarith [mul_pos (sub_pos.mpr h) hpos]
  · intro h1 h2
    rw [h1, zero_mul] at hk
    rw [h2, zero_mul] at hr
    rw [h1, zero_mul, zero_mul, add_zero] at hdeg
    constructor <;> intro hn <;> unfold multiSlope <;> change _ / dim _ = 0
    · have he : multiDeg (Fs.map (subFil (LinearMap.ker T))) (a::bs) = 0 := by linarith
      simp [he]
    · have he : multiDeg (Gs.map (subFil (LinearMap.range T))) (a::bs) = 0 := by linarith
      simp [he]

end

end OMA.P_mo_18538

open OMA.P_mo_18538

theorem OMA.solution : type_of% @OMA.S_mo_18538.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K V _ _ _ _ F qs c hp hn hv
    cases qs with
    | nil => contradiction
    | cons a bs =>
      have ht : (⊤ : Submodule K V) ≠ ⊥ := by
        intro h; have := congrArg (fun S : Submodule K _ => finrank K S) h; simp at this; omega
      have ha := hv.2.2 a rfl
      refine ⟨shift_slope _ F a c bs ha ht, ?_⟩
      constructor <;> intro ss S hS <;> specialize ss S hS
      · rw [shift_slope _ F a c bs ha hS, shift_slope _ F a c bs ha ht] at ss
        linarith
      · rw [shift_slope _ F a c bs ha hS, shift_slope _ F a c bs ha ht]
        linarith
  · intro K V _ _ _ _ F qs hp hn hv ss
    cases qs with
    | nil => contradiction
    | cons a bs =>
      apply collapse F a bs _ hv ss
      intro h; have := congrArg (fun S : Submodule K _ => finrank K S) h; simp at this; omega
  · intro K V W _ _ _ _ _ _ _ Fs Gs qs T hp hwp hn hf hg hm sf sg
    cases qs with
    | nil => contradiction
    | cons a bs =>
      have ha : ∀ F ∈ Fs, F a = ⊤ := fun F h => (hf F h).2.2 a rfl
      have hb : ∀ G ∈ Gs, G a = ⊤ := fun G h => (hg G h).2.2 a rfl
      by_cases hfs : Fs = []
      · subst Fs
        cases hm
        simp [multiSlope, multiDeg]
      · obtain ⟨F,hF⟩ := List.exists_mem_of_ne_nil Fs hfs
        apply map_conclusion T Fs Gs a bs (hf F hF).1 ha hb hm sf sg
        intro h; have := congrArg (fun S : Submodule K _ => finrank K S) h; simp at this; omega
  · intro K _
    dsimp
    have hdim : finrank K (Fin 2 → K) = 2 := by simp [Module.finrank_pi]
    have h1 : finrank K (line1 K) = 1 := by
      let f := (LinearMap.proj (R := K) (φ := fun _ : Fin 2 => K) (1 : Fin 2))
      have hr : LinearMap.range f = ⊤ := LinearMap.range_eq_top.mpr (fun y => ⟨fun _ => y, by simp [f]⟩)
      have hn := f.finrank_range_add_finrank_ker
      rw [hr, finrank_top, finrank_self, hdim] at hn
      exact (by omega : finrank K (LinearMap.ker f) = 1)
    have h2 : finrank K (line2 K) = 1 := by
      let f := (LinearMap.proj (R := K) (φ := fun _ : Fin 2 => K) (0 : Fin 2))
      have hr : LinearMap.range f = ⊤ := LinearMap.range_eq_top.mpr (fun y => ⟨fun _ => y, by simp [f]⟩)
      have hn := f.finrank_range_add_finrank_ker
      rw [hr, finrank_top, finrank_self, hdim] at hn
      exact (by omega : finrank K (LinearMap.ker f) = 1)
    have h3 : finrank K (line3 K) = 1 := by
      let f := (LinearMap.proj (R := K) (φ := fun _ : Fin 2 => K) (0 : Fin 2) -
        LinearMap.proj (R := K) (φ := fun _ : Fin 2 => K) (1 : Fin 2))
      have hr : LinearMap.range f = ⊤ := LinearMap.range_eq_top.mpr (fun y =>
        ⟨fun i => if i = 0 then y else 0, by simp [f]⟩)
      have hn := f.finrank_range_add_finrank_ker
      rw [hr, finrank_top, finrank_self, hdim] at hn
      exact (by omega : finrank K (LinearMap.ker f) = 1)
    have dis12 : Disjoint (line1 K) (line2 K) := by
      rw [Submodule.disjoint_def]
      intro x hx hy
      have hxa : x 1 = 0 := by simpa [line1] using hx
      have hxb : x 0 = 0 := by simpa [line2] using hy
      funext i
      fin_cases i <;> simp_all
    have dis13 : Disjoint (line1 K) (line3 K) := by
      rw [Submodule.disjoint_def]
      intro x hx hy
      have hxa : x 1 = 0 := by simpa [line1] using hx
      have hxb : x 0 - x 1 = 0 := by simpa [line3] using hy
      funext i
      fin_cases i <;> simp_all
    have dis23 : Disjoint (line2 K) (line3 K) := by
      rw [Submodule.disjoint_def]
      intro x hx hy
      have hxa : x 0 = 0 := by simpa [line2] using hx
      have hxb : x 0 - x 1 = 0 := by simpa [line3] using hy
      funext i
      fin_cases i <;> simp_all
    have formula (S L : Submodule K (Fin 2 → K)) :
        filDeg (subFil S (lineFil L)) [-1,1] = -dim S + 2*dim (S ⊓ L) := by
      rw [degree]
      simp only [gain]
      have ha : subFil S (lineFil L) (-1) = S := by norm_num [subFil, lineFil]
      have hb : subFil S (lineFil L) 1 = S ⊓ L := by norm_num [subFil, lineFil]
      rw [ha, hb]
      ring
    have s2 (S : Submodule K (Fin 2 → K)) :
        multiSlope S [lineFil (line1 K), lineFil (line2 K)] [-1,1] =
          (-2*dim S+2*(dim (S ⊓ line1 K)+dim (S ⊓ line2 K)))/dim S := by
      simp only [multiSlope, multiDeg, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, formula]
      change _ / dim S = _
      congr 1
      ring
    have s3 (S : Submodule K (Fin 2 → K)) :
        multiSlope S [lineFil (line1 K), lineFil (line2 K), lineFil (line3 K)] [-1,1] =
          (-3*dim S+2*(dim (S ⊓ line1 K)+dim (S ⊓ line2 K)+dim (S ⊓ line3 K)))/dim S := by
      simp only [multiSlope, multiDeg, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, formula]
      change _ / dim S = _
      congr 1
      ring
    have top2 : multiSlope (⊤ : Submodule K (Fin 2 → K)) [lineFil (line1 K), lineFil (line2 K)] [-1,1] = 0 := by
      rw [s2]; simp only [top_inf_eq]; norm_num [dim, hdim, h1, h2]
    have top3 : multiSlope (⊤ : Submodule K (Fin 2 → K)) [lineFil (line1 K), lineFil (line2 K), lineFil (line3 K)] [-1,1] = 0 := by
      rw [s3]; simp only [top_inf_eq]; norm_num [dim, hdim, h1, h2, h3]
    have pair (S L M : Submodule K (Fin 2 → K)) (h : Disjoint L M) :
        dim (S ⊓ L) + dim (S ⊓ M) ≤ dim S := by
      have hd : Disjoint (S ⊓ L) (S ⊓ M) := h.mono inf_le_right inf_le_right
      have he := Submodule.finrank_sup_add_finrank_inf_eq (S ⊓ L) (S ⊓ M)
      rw [hd.eq_bot, finrank_bot, add_zero] at he
      have hb := dim_mono (show (S ⊓ L) ⊔ (S ⊓ M) ≤ S from sup_le inf_le_left inf_le_left)
      have e : dim ((S ⊓ L) ⊔ (S ⊓ M)) = dim (S ⊓ L) + dim (S ⊓ M) := by
        unfold dim
        exact_mod_cast he
      linarith only [e, hb]
    refine ⟨top2, ?_, ?_, ?_, ?_, ?_, top3, ?_⟩
    · intro S hn
      rw [top2, s2]
      apply div_nonpos_of_nonpos_of_nonneg _ (dim_pos hn).le
      linarith [pair S _ _ dis12]
    · norm_num [lineFil]
      intro h; have := congrArg (fun S : Submodule K _ => finrank K S) h; simp [h1, hdim] at this
    · norm_num [lineFil]
      intro h; have := congrArg (fun S : Submodule K _ => finrank K S) h; simp [h1] at this
    · norm_num [lineFil]
      intro h; have := congrArg (fun S : Submodule K _ => finrank K S) h; simp [h2, hdim] at this
    · norm_num [lineFil]
      intro h; have := congrArg (fun S : Submodule K _ => finrank K S) h; simp [h2] at this
    · intro S hn ht
      rw [s3]
      apply div_neg_of_neg_of_pos _ (dim_pos hn)
      have hS : finrank K S = 1 := by
        have hp := Submodule.finrank_le S
        have hne : finrank K S ≠ 2 := fun h => ht (Submodule.eq_top_of_finrank_eq (h.trans hdim.symm))
        have hz : finrank K S ≠ 0 := fun h => hn (Submodule.finrank_eq_zero.mp h)
        omega
      have p12 := pair S _ _ dis12
      have p13 := pair S _ _ dis13
      have p23 := pair S _ _ dis23
      unfold dim at *
      have a12 : finrank K (↑(S ⊓ line1 K) : Type) + finrank K (↑(S ⊓ line2 K) : Type) ≤ 1 := by exact_mod_cast (hS ▸ p12)
      have a13 : finrank K (↑(S ⊓ line1 K) : Type) + finrank K (↑(S ⊓ line3 K) : Type) ≤ 1 := by exact_mod_cast (hS ▸ p13)
      have a23 : finrank K (↑(S ⊓ line2 K) : Type) + finrank K (↑(S ⊓ line3 K) : Type) ≤ 1 := by exact_mod_cast (hS ▸ p23)
      have hsum : finrank K (↑(S ⊓ line1 K) : Type) + finrank K (↑(S ⊓ line2 K) : Type) + finrank K (↑(S ⊓ line3 K) : Type) ≤ 1 := by omega
      have hr : (finrank K (↑(S ⊓ line1 K) : Type) : ℚ) + finrank K (↑(S ⊓ line2 K) : Type) + finrank K (↑(S ⊓ line3 K) : Type) ≤ 1 := by exact_mod_cast hsum
      rw [hS]
      norm_num
      linarith only [hr]
