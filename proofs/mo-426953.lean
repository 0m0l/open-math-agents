import OMAStatements.S_mo_426953

open OMA.S_mo_426953
open Finset

namespace OMA.P_mo_426953

lemma interval_choice (L U : Finset ℝ) (h : ∀ l ∈ L, ∀ u ∈ U, l ≤ u) :
    ∃ x, (∀ l ∈ L, l ≤ x) ∧ (∀ u ∈ U, x ≤ u) := by
  classical
  by_cases hl : L.Nonempty
  · exact ⟨L.max' hl, fun l hl' => L.le_max' l hl', fun u hu => Finset.max'_le _ _ _ (fun l hl' => h l hl' u hu)⟩
  · by_cases hu : U.Nonempty
    · exact ⟨U.min' hu, fun l hl' => (hl ⟨l, hl'⟩).elim, fun u hu' => U.min'_le u hu'⟩
    · exact ⟨0, fun l hl' => (hl ⟨l, hl'⟩).elim, fun u hu' => (hu ⟨u, hu'⟩).elim⟩

lemma potential {V : Type} [DecidableEq V] (D : V → V → ℝ → Prop)
    (transD : ∀ i j k x y, D i j x → D j k y → D i k (x+y))
    (loopD : ∀ i x, D i i x → 0 ≤ x) (S : Finset V) (E : V → V → Finset ℝ)
    (hE : ∀ i j x, x ∈ E i j → D i j x) :
    ∃ p : V → ℝ, ∀ i ∈ S, ∀ j ∈ S, ∀ x ∈ E i j, p i - p j ≤ x := by
  classical
  induction S using Finset.induction_on generalizing E with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | @insert v S hv ih =>
    let F (i j : V) := E i j ∪ (E i v).biUnion (fun x => (E v j).image (fun y => x+y))
    have hF : ∀ i j x, x ∈ F i j → D i j x := by
      intro i j x hx
      simp only [F, mem_union, mem_biUnion, mem_image] at hx
      rcases hx with hx | ⟨a, ha, b, hb, rfl⟩
      · exact hE i j x hx
      · exact transD i v j a b (hE i v a ha) (hE v j b hb)
    obtain ⟨p, hp⟩ := ih F hF
    let L := S.biUnion (fun i => (E i v).image (fun x => p i - x))
    let U := S.biUnion (fun j => (E v j).image (fun y => p j + y))
    obtain ⟨z, hzL, hzU⟩ := interval_choice L U (by
      intro l hl u hu
      simp only [L, U, mem_biUnion, mem_image] at hl hu
      obtain ⟨i, hi, x, hx, rfl⟩ := hl
      obtain ⟨j, hj, y, hy, rfl⟩ := hu
      have h := hp i hi j hj (x+y) (by simp only [F, mem_union, mem_biUnion, mem_image]; exact Or.inr ⟨x,hx,y,hy,rfl⟩)
      linarith)
    refine ⟨fun i => if i = v then z else p i, ?_⟩
    intro i hi j hj x hx
    by_cases hiv : i = v
    · subst i
      by_cases hjv : j = v
      · subst j
        simpa using loopD v x (hE v v x hx)
      · have hjS := (mem_insert.mp hj).resolve_left hjv
        have h := hzU (p j+x) (by simp only [U, mem_biUnion, mem_image]; exact ⟨j,hjS,x,hx,rfl⟩)
        simp [hjv]; linarith
    · have hiS := (mem_insert.mp hi).resolve_left hiv
      by_cases hjv : j = v
      · subst j
        have h := hzL (p i-x) (by simp only [L, mem_biUnion, mem_image]; exact ⟨i,hiS,x,hx,rfl⟩)
        simp [hiv]; linarith
      · have hjS := (mem_insert.mp hj).resolve_left hjv
        simpa [hiv,hjv] using hp i hiS j hjS x (mem_union_left _ hx)

variable {V : Type} [Fintype V] [DecidableEq V]

def divg (d : V → V → ℝ) (k : V) := (∑ j, d k j) - ∑ i, d i k

def signs (q f d : V → V → ℝ) := ∀ i j, (f i j = 0 → 0 ≤ d i j) ∧ (f i j = q i j → d i j ≤ 0)

def dir (c q f : V → V → ℝ) (i j : V) (x : ℝ) :=
  ∃ d : V → V → ℝ, signs q f d ∧ (∀ k, divg d k = (if k=i then 1 else 0) - (if k=j then 1 else 0)) ∧ cost c d ≤ x

lemma dir_trans (c q f : V → V → ℝ) : ∀ i j k x y, dir c q f i j x → dir c q f j k y → dir c q f i k (x+y) := by
  rintro i j k x y ⟨d, hd, hv, hc⟩ ⟨e, he, hw, hcost⟩
  refine ⟨fun a b => d a b + e a b, fun a b => ⟨fun h => add_nonneg ((hd a b).1 h) ((he a b).1 h), fun h => add_nonpos ((hd a b).2 h) ((he a b).2 h)⟩, ?_, ?_⟩
  · intro a
    have h₁ := hv a; have h₂ := hw a
    simp only [divg, Finset.sum_add_distrib] at *
    linarith
  · simp only [cost, add_mul, Finset.sum_add_distrib] at *
    linarith

lemma perturb {s t : V} {b : ℝ} {q f d : V → V → ℝ} (hf : Feasible s t b q f)
    (hd : signs q f d) (hv : ∀ k, divg d k = 0) : ∃ e : ℝ, 0 < e ∧ Feasible s t b q (fun i j => f i j + e*d i j) := by
  classical
  let u (ij : V × V) := min (if d ij.1 ij.2 < 0 then f ij.1 ij.2 / (-d ij.1 ij.2) else 1)
    (if 0 < d ij.1 ij.2 then (q ij.1 ij.2 - f ij.1 ij.2) / d ij.1 ij.2 else 1)
  have hu (ij : V × V) : 0 < u ij := by
    have h := hf.1 ij.1 ij.2
    have H := hd ij.1 ij.2
    simp only [u, lt_min_iff]
    constructor <;> split_ifs with h' <;> try norm_num
    · exact div_pos (by by_contra! h''; have := H.1 (le_antisymm h'' h.1); linarith) (by linarith)
    · exact div_pos (by by_contra! h''; have := H.2 (le_antisymm h.2 (by linarith)); linarith) h'
  let A := insert 1 (univ.image u)
  have hA : A.Nonempty := ⟨1, mem_insert_self _ _⟩
  let e := A.min' hA
  have he : 0 < e := by
    have hm := A.min'_mem hA
    change e ∈ A at hm
    simp only [A, mem_insert, mem_image, mem_univ, true_and] at hm
    rcases hm with h | ⟨ij,h⟩
    · rw [h]; norm_num
    · rw [← h]; exact hu ij
  have hel (i j : V) : e ≤ u (i,j) := A.min'_le _ (mem_insert_of_mem (mem_image_of_mem u (mem_univ (i,j))))
  refine ⟨e, he, ?_, ?_⟩
  · intro i j
    have h := hf.1 i j
    have h' := hel i j
    simp only [u, le_min_iff] at h'
    constructor
    · by_cases hn : d i j < 0
      · simp [hn] at h'
        have := (le_div_iff₀ (neg_pos.mpr hn)).mp h'.1
        linarith
      · exact add_nonneg h.1 (mul_nonneg he.le (le_of_not_gt hn))
    · by_cases hp : 0 < d i j
      · simp [hp] at h'
        have := (le_div_iff₀ hp).mp h'.2
        linarith
      · have := mul_nonpos_of_nonneg_of_nonpos he.le (le_of_not_gt hp)
        linarith
  · intro k
    have h := hf.2 k
    have h' := hv k
    simp only [divg] at h'
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [show (∑ j, d k j) = ∑ i, d i k by linarith]
    linarith

lemma edge_dir {c q f : V → V → ℝ} (i j : V) (a : ℝ)
    (ha : a = 1 ∧ f i j < q i j ∨ a = -1 ∧ 0 < f i j) :
    ∃ d : V → V → ℝ, signs q f d ∧ (∀ k, divg d k = a * ((if k=i then 1 else 0) - (if k=j then 1 else 0))) ∧ cost c d = a * c i j := by
  classical
  refine ⟨fun k l => if k=i ∧ l=j then a else 0, ?_, ?_, ?_⟩
  · intro k l
    by_cases h : k=i ∧ l=j
    · obtain ⟨rfl,rfl⟩ := h
      rcases ha with ⟨rfl,h⟩ | ⟨rfl,h⟩
      · simp only [and_self, if_true]
        exact ⟨fun _ => by norm_num, fun he => by linarith⟩
      · simp only [and_self, if_true]
        exact ⟨fun he => by linarith, fun _ => by norm_num⟩
    · simp [h]
  · intro k
    have h₁ : (∑ l, if k=i ∧ l=j then a else 0) = if k=i then a else 0 := by
      by_cases h : k=i <;> simp only [h, true_and, false_and, if_true, if_false, Finset.sum_ite_eq', Finset.mem_univ, sum_const_zero]
    have h₂ : (∑ l, if l=i ∧ k=j then a else 0) = if k=j then a else 0 := by
      by_cases h : k=j <;> simp only [h, and_true, and_false, if_true, if_false, Finset.sum_ite_eq', Finset.mem_univ, sum_const_zero]
    unfold divg
    rw [h₁,h₂]
    split_ifs <;> ring
  · simp only [cost, ite_mul, zero_mul, ite_and, Finset.sum_ite_irrel, Finset.sum_ite_eq', Finset.mem_univ, if_true, sum_const_zero]

lemma cert {s t : V} {b : ℝ} {c q f : V → V → ℝ} (hf : Feasible s t b q f)
    (ho : ∀ g, Feasible s t b q g → cost c f ≤ cost c g) :
    ∃ p : V → ℝ, (∀ i j, 0 < c i j - p i + p j → f i j = 0) ∧ (∀ i j, c i j - p i + p j < 0 → f i j = q i j) := by
  classical
  have hloop : ∀ i x, dir c q f i i x → 0 ≤ x := by
    rintro i x ⟨d, hd, hv, hc⟩
    obtain ⟨e, he, hg⟩ := perturb hf hd (by simpa using hv)
    have h := ho _ hg
    simp only [cost, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum] at h
    have h' : 0 ≤ e * cost c d := by unfold cost; linarith
    exact (nonneg_of_mul_nonneg_right h' he).trans hc
  let E (i j : V) : Finset ℝ := (if f i j < q i j then {c i j} else ∅) ∪ (if 0 < f j i then {-c j i} else ∅)
  have hE : ∀ i j x, x ∈ E i j → dir c q f i j x := by
    intro i j x hx
    simp only [E, mem_union] at hx
    rcases hx with hx | hx
    · split_ifs at hx with h
      · have hx' : x = c i j := by simpa using hx
        subst x
        obtain ⟨d, hd, hv, hc⟩ := edge_dir (c:=c) i j 1 (Or.inl ⟨rfl,h⟩)
        exact ⟨d,hd,by simpa using hv,by simpa using hc.le⟩
      · simp at hx
    · split_ifs at hx with h
      · have hx' : x = -c j i := by simpa using hx
        subst x
        obtain ⟨d, hd, hv, hc⟩ := edge_dir (c:=c) j i (-1) (Or.inr ⟨rfl,h⟩)
        exact ⟨d,hd,by intro k; rw [hv]; ring,by simpa using hc.le⟩
      · simp at hx
  obtain ⟨p,hp⟩ := potential (dir c q f) (dir_trans c q f) hloop univ E hE
  refine ⟨p, ?_, ?_⟩
  · intro i j h
    by_contra hn
    have hpos := lt_of_le_of_ne (hf.1 i j).1 (Ne.symm hn)
    have hh := hp j (mem_univ _) i (mem_univ _) (-c i j) (by simp [E,hpos])
    linarith
  · intro i j h
    by_contra hn
    have hlt := lt_of_le_of_ne (hf.1 i j).2 hn
    have hh := hp i (mem_univ _) j (mem_univ _) (c i j) (by simp [E,hlt])
    linarith

lemma balance {s t : V} {b : ℝ} {q f : V → V → ℝ} (hst : s ≠ t) (hf : Feasible s t b q f) (p : V → ℝ) :
    (∑ i, ∑ j, f i j * (p i - p j)) = b * (p s - p t) := by
  calc
    _ = ∑ i, ((∑ j, f i j) - ∑ j, f j i) * p i := by
      simp only [mul_sub, sub_mul, sum_sub_distrib, sum_mul]
      rw [Finset.sum_comm (f := fun i j => f i j * p j)]
    _ = _ := by
      have h (i : V) : (if i = s then b else if i = t then -b else 0) =
          (if i = s then b else 0) - (if i = t then b else 0) := by
        by_cases hs : i = s <;> by_cases ht : i = t
        · exact (hst (hs.symm.trans ht)).elim
        all_goals simp [hs,ht,hst,Ne.symm hst]
      simp_rw [hf.2, h, sub_mul, sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      ring

lemma gap {s t : V} {b : ℝ} {c q f : V → V → ℝ} (hst : s ≠ t) (hf : Feasible s t b q f) (p : V → ℝ) :
    cost c f - dualObj s t b c q p = ∑ i, ∑ j, (f i j * (c i j - p i + p j) - min 0 (c i j - p i + p j) * q i j) := by
  unfold cost dualObj
  simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib] at *
  have h := balance hst hf p
  simp only [mul_sub, sum_sub_distrib] at h
  linarith

lemma term_nonneg {x y r : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) : 0 ≤ x*r - min 0 r*y := by
  by_cases h : 0 ≤ r
  · simp [min_eq_left h, mul_nonneg hx h]
  · rw [min_eq_right (le_of_not_ge h)]
    have := mul_nonneg (sub_nonneg.mpr hy) (neg_nonneg.mpr (le_of_not_ge h))
    nlinarith

lemma weak {s t : V} {b : ℝ} {c q f : V → V → ℝ} (hst : s ≠ t) (hf : Feasible s t b q f) (p : V → ℝ) : dualObj s t b c q p ≤ cost c f := by
  apply sub_nonneg.mp
  rw [gap hst hf]
  exact sum_nonneg fun i _ => sum_nonneg fun j _ => term_nonneg (hf.1 i j).1 (hf.1 i j).2

lemma equality_of_cert {s t : V} {b : ℝ} {c q f : V → V → ℝ} (hst : s ≠ t) (hf : Feasible s t b q f) (p : V → ℝ)
    (hp : (∀ i j, 0 < c i j - p i + p j → f i j = 0) ∧ (∀ i j, c i j - p i + p j < 0 → f i j = q i j)) : dualObj s t b c q p = cost c f := by
  have h := gap (c:=c) hst hf p
  have hz : ∀ i j, f i j * (c i j - p i + p j) - min 0 (c i j - p i + p j) * q i j = 0 := by
    intro i j
    rcases lt_trichotomy (c i j - p i + p j) 0 with h | h | h
    · rw [hp.2 i j h, min_eq_right h.le]; ring
    · simp [h]
    · rw [hp.1 i j h, min_eq_left h.le]; ring
  simp_rw [hz, sum_const_zero] at h
  linarith

end OMA.P_mo_426953

open OMA.P_mo_426953

theorem OMA.solution : type_of% @OMA.S_mo_426953.main := by
  intro V _ _ s t hst b c q
  refine ⟨fun f p hf => weak hst hf p, ?_, ?_⟩
  · intro f hf
    constructor
    · exact cert hf
    · rintro ⟨p,hp⟩ g hg
      rw [← equality_of_cert hst hf p hp]
      exact weak hst hg p
  · intro f hf
    constructor
    · intro h
      obtain ⟨p,hp⟩ := cert hf h
      exact ⟨p,equality_of_cert hst hf p hp⟩
    · rintro ⟨p,hp⟩ g hg
      rw [← hp]
      exact weak hst hg p
