import OMAStatements.S_is_the_strict_simplicial_complexity_of_every_odd_dimensional_p_0106
import Mathlib.Tactic

open OMA.S_is_the_strict_simplicial_complexity_of_every_odd_dimensional_p_0106

namespace SCred

variable {m : ℕ}

def face (φ : Fin m → Fin m × Fin m) (v : Fin m) : Finset (Fin m × Fin m) :=
  (Finset.univ.erase v).image φ

def gface (w : Fin m → Fin m) (v : Fin m) : Finset (Fin m × Fin m) :=
  face (fun u => (u, w u)) v

def tface (w : Fin m → Fin m) (v : Fin m) : Finset (Fin m × Fin m) :=
  face (fun u => (w u, u)) v

lemma step (D : Set (Finset (Fin m × Fin m))) (φ : Fin m → Fin m × Fin m)
    (hall : ∀ v, face φ v ∈ D) (f g : Fin m × Fin m → Fin m)
    (hf : ∀ u, f (φ u) = u)
    (hc : ∀ S ∈ D, S.image f ∪ S.image g ∈ bdry m) : ∀ u, g (φ u) = u := by
  intro u
  by_contra hne
  have h := hc _ (hall (g (φ u)))
  apply h.2
  rw [Finset.eq_univ_iff_forall]
  intro x
  rw [Finset.mem_union]
  by_cases hx : x = g (φ u)
  · right
    rw [Finset.mem_image]
    refine ⟨φ u, ?_, hx.symm⟩
    unfold face
    rw [Finset.mem_image]
    refine ⟨u, ?_, rfl⟩
    rw [Finset.mem_erase]
    exact ⟨fun h => hne h.symm, Finset.mem_univ _⟩
  · left
    rw [Finset.mem_image]
    refine ⟨φ x, ?_, hf x⟩
    unfold face
    rw [Finset.mem_image]
    refine ⟨x, ?_, rfl⟩
    rw [Finset.mem_erase]
    exact ⟨hx, Finset.mem_univ _⟩

lemma graph_rigid (D : Set (Finset (Fin m × Fin m))) (w : Fin m → Fin m)
    (hD : IsDomain (bdry m) D) (hall : ∀ v, gface w v ∈ D) : ∀ u, w u = u := by
  obtain ⟨_, l, f, h0, hl, hc⟩ := hD
  have key : ∀ i, i ≤ l → ∀ u, f i (u, w u) = u := by
    intro i
    induction i with
    | zero => intro _ u; rw [h0]
    | succ i ih =>
      intro hi u
      exact step D (fun u => (u, w u)) hall (f i) (f (i + 1)) (ih (by omega))
        (hc i (by omega)) u
  intro u
  have h := key l le_rfl u
  rw [hl] at h
  exact h

lemma tgraph_rigid (D : Set (Finset (Fin m × Fin m))) (w : Fin m → Fin m)
    (hD : IsDomain (bdry m) D) (hall : ∀ v, tface w v ∈ D) : ∀ u, w u = u := by
  obtain ⟨_, l, f, h0, hl, hc⟩ := hD
  have key : ∀ j, j ≤ l → ∀ u, f (l - j) (w u, u) = u := by
    intro j
    induction j with
    | zero => intro _ u; simp [hl]
    | succ j ih =>
      intro hj u
      have hstep : ∀ S ∈ D, S.image (f (l - j)) ∪ S.image (f (l - (j + 1))) ∈ bdry m := by
        intro S hS
        have h := hc (l - (j + 1)) (by omega) S hS
        have e : l - (j + 1) + 1 = l - j := by omega
        rw [e, Finset.union_comm] at h
        exact h
      exact step D (fun u => (w u, u)) hall (f (l - j)) (f (l - (j + 1))) (ih (by omega))
        hstep u
  intro u
  have h := key l le_rfl u
  simp only [Nat.sub_self] at h
  rw [h0] at h
  exact h

lemma face_nonempty {k : ℕ} (φ : Fin (k + 2) → Fin (k + 2) × Fin (k + 2)) (v : Fin (k + 2)) :
    (face φ v).Nonempty := by
  unfold face
  apply Finset.Nonempty.image
  have h1 : (1 : ℕ) < (Finset.univ : Finset (Fin (k + 2))).card := by
    simp
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_ne h1 v
  exact ⟨x, Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩⟩

theorem reduction (k : ℕ) (D₁ D₂ : Set (Finset (Fin (k + 2) × Fin (k + 2))))
    (h₁ : IsDomain (bdry (k + 2)) D₁) (h₂ : IsDomain (bdry (k + 2)) D₂)
    (hcov : ∀ S ∈ orderedProduct (bdry (k + 2)), S ∈ D₁ ∨ S ∈ D₂) :
    ∃ P Q : Set (Finset (Fin (k + 2) × Fin (k + 2))),
      (∀ w : Fin (k + 2) → Fin (k + 2), w ≠ id →
        (∃ v, gface w v ∈ P) ∧ (∃ v, gface w v ∈ Q) ∧
        (∃ v, tface w v ∈ P) ∧ (∃ v, tface w v ∈ Q)) ∧
      (∀ s ∈ P, ∀ t ∈ Q, ∀ S ∈ orderedProduct (bdry (k + 2)), s ⊆ S → t ⊆ S → False) := by
  refine ⟨{s | s.Nonempty ∧ s ∉ D₁}, {s | s.Nonempty ∧ s ∉ D₂}, ?_, ?_⟩
  · intro w hw
    have hne : ¬ ∀ u, w u = u := fun h => hw (funext h)
    refine ⟨?_, ?_, ?_, ?_⟩
    · by_contra hcon
      push Not at hcon
      apply hne
      apply graph_rigid D₁ w h₁
      intro v
      by_contra hv
      exact hcon v ⟨face_nonempty _ v, hv⟩
    · by_contra hcon
      push Not at hcon
      apply hne
      apply graph_rigid D₂ w h₂
      intro v
      by_contra hv
      exact hcon v ⟨face_nonempty _ v, hv⟩
    · by_contra hcon
      push Not at hcon
      apply hne
      apply tgraph_rigid D₁ w h₁
      intro v
      by_contra hv
      exact hcon v ⟨face_nonempty _ v, hv⟩
    · by_contra hcon
      push Not at hcon
      apply hne
      apply tgraph_rigid D₂ w h₂
      intro v
      by_contra hv
      exact hcon v ⟨face_nonempty _ v, hv⟩
  · rintro s ⟨hs, hs1⟩ t ⟨ht, ht2⟩ S hS hsS htS
    rcases hcov S hS with h | h
    · exact hs1 (h₁.1.2 S h s hs hsS)
    · exact ht2 (h₂.1.2 S h t ht htS)

lemma mem_gface {w : Fin m → Fin m} {a : Fin m} {p : Fin m × Fin m} :
    p ∈ gface w a ↔ ∃ u, u ≠ a ∧ p = (u, w u) := by
  unfold gface face
  simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
  constructor
  · rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, rfl⟩
  · rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, rfl⟩

lemma mem_tface {w : Fin m → Fin m} {a : Fin m} {p : Fin m × Fin m} :
    p ∈ tface w a ↔ ∃ u, u ≠ a ∧ p = (w u, u) := by
  unfold tface face
  simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
  constructor
  · rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, rfl⟩
  · rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, rfl⟩

def Compat (s t : Finset (Fin m × Fin m)) : Prop :=
  ∃ S ∈ orderedProduct (bdry m), s ⊆ S ∧ t ⊆ S

lemma compat_HT (g h : Fin m → Fin m) (a b : Fin m)
    (hne : ∃ u, u ≠ a)
    (hg : ∀ u u', u ≠ a → u' ≠ a → u ≤ u' → g u ≤ g u')
    (hh : ∀ t t', t ≠ b → t' ≠ b → t ≤ t' → h t ≤ h t')
    (hgh : ∀ u t, u ≠ a → t ≠ b → (u ≤ h t ∧ g u ≤ t) ∨ (h t ≤ u ∧ t ≤ g u))
    (ha : ∀ t, t ≠ b → h t ≠ a) (hb : ∀ u, u ≠ a → g u ≠ b) :
    Compat (gface g a) (tface h b) := by
  obtain ⟨u₀, hu₀⟩ := hne
  have hmem : (u₀, g u₀) ∈ gface g a ∪ tface h b :=
    Finset.mem_union_left _ (mem_gface.mpr ⟨u₀, hu₀, rfl⟩)
  refine ⟨gface g a ∪ tface h b, ⟨⟨_, hmem⟩, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩,
    Finset.subset_union_left, Finset.subset_union_right⟩
  · intro p hp q hq _
    show p ≤ q ∨ q ≤ p
    rw [Finset.mem_coe, Finset.mem_union] at hp hq
    rcases hp with hp | hp <;> rcases hq with hq | hq
    · obtain ⟨u, hu, rfl⟩ := mem_gface.mp hp
      obtain ⟨u', hu', rfl⟩ := mem_gface.mp hq
      rcases le_total u u' with h1 | h1
      · left; exact Prod.mk_le_mk.mpr ⟨h1, hg u u' hu hu' h1⟩
      · right; exact Prod.mk_le_mk.mpr ⟨h1, hg u' u hu' hu h1⟩
    · obtain ⟨u, hu, rfl⟩ := mem_gface.mp hp
      obtain ⟨t, ht, rfl⟩ := mem_tface.mp hq
      rcases hgh u t hu ht with h1 | h1
      · left; exact Prod.mk_le_mk.mpr h1
      · right; exact Prod.mk_le_mk.mpr h1
    · obtain ⟨t, ht, rfl⟩ := mem_tface.mp hp
      obtain ⟨u, hu, rfl⟩ := mem_gface.mp hq
      rcases hgh u t hu ht with h1 | h1
      · right; exact Prod.mk_le_mk.mpr h1
      · left; exact Prod.mk_le_mk.mpr h1
    · obtain ⟨t, ht, rfl⟩ := mem_tface.mp hp
      obtain ⟨t', ht', rfl⟩ := mem_tface.mp hq
      rcases le_total t t' with h1 | h1
      · left; exact Prod.mk_le_mk.mpr ⟨hh t t' ht ht' h1, h1⟩
      · right; exact Prod.mk_le_mk.mpr ⟨hh t' t ht' ht h1, h1⟩
  · exact ⟨_, Finset.mem_image_of_mem Prod.fst hmem⟩
  · intro heq
    have hmem' : a ∈ (gface g a ∪ tface h b).image Prod.fst := heq ▸ Finset.mem_univ a
    obtain ⟨p, hp, hpa⟩ := Finset.mem_image.mp hmem'
    rcases Finset.mem_union.mp hp with hp | hp
    · obtain ⟨u, hu, rfl⟩ := mem_gface.mp hp
      exact hu hpa
    · obtain ⟨t, ht, rfl⟩ := mem_tface.mp hp
      exact ha t ht hpa
  · exact ⟨_, Finset.mem_image_of_mem Prod.snd hmem⟩
  · intro heq
    have hmem' : b ∈ (gface g a ∪ tface h b).image Prod.snd := heq ▸ Finset.mem_univ b
    obtain ⟨p, hp, hpb⟩ := Finset.mem_image.mp hmem'
    rcases Finset.mem_union.mp hp with hp | hp
    · obtain ⟨u, hu, rfl⟩ := mem_gface.mp hp
      exact hb u hu hpb
    · obtain ⟨t, ht, rfl⟩ := mem_tface.mp hp
      exact ht hpb

lemma compat_HH (g g' : Fin m → Fin m) (a r : Fin m)
    (hne : ∃ u, u ≠ a)
    (hg : ∀ u u', u ≠ a → u' ≠ a → u ≤ u' → g u ≤ g u')
    (hg' : ∀ u u', u ≠ a → u' ≠ a → u ≤ u' → g' u ≤ g' u')
    (hgg : ∀ u u', u ≠ a → u' ≠ a → u < u' → g u ≤ g' u' ∧ g' u ≤ g u')
    (hr : ∀ u, u ≠ a → g u ≠ r ∧ g' u ≠ r) :
    Compat (gface g a) (gface g' a) := by
  obtain ⟨u₀, hu₀⟩ := hne
  have hmem : (u₀, g u₀) ∈ gface g a ∪ gface g' a :=
    Finset.mem_union_left _ (mem_gface.mpr ⟨u₀, hu₀, rfl⟩)
  refine ⟨gface g a ∪ gface g' a, ⟨⟨_, hmem⟩, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩,
    Finset.subset_union_left, Finset.subset_union_right⟩
  · intro p hp q hq _
    show p ≤ q ∨ q ≤ p
    rw [Finset.mem_coe, Finset.mem_union] at hp hq
    rcases hp with hp | hp <;> rcases hq with hq | hq
    · obtain ⟨u, hu, rfl⟩ := mem_gface.mp hp
      obtain ⟨u', hu', rfl⟩ := mem_gface.mp hq
      rcases le_total u u' with h1 | h1
      · left; exact Prod.mk_le_mk.mpr ⟨h1, hg u u' hu hu' h1⟩
      · right; exact Prod.mk_le_mk.mpr ⟨h1, hg u' u hu' hu h1⟩
    · obtain ⟨u, hu, rfl⟩ := mem_gface.mp hp
      obtain ⟨u', hu', rfl⟩ := mem_gface.mp hq
      rcases lt_trichotomy u u' with h1 | h1 | h1
      · left; exact Prod.mk_le_mk.mpr ⟨h1.le, (hgg u u' hu hu' h1).1⟩
      · subst h1
        rcases le_total (g u) (g' u) with h2 | h2
        · left; exact Prod.mk_le_mk.mpr ⟨le_rfl, h2⟩
        · right; exact Prod.mk_le_mk.mpr ⟨le_rfl, h2⟩
      · right; exact Prod.mk_le_mk.mpr ⟨h1.le, (hgg u' u hu' hu h1).2⟩
    · obtain ⟨u, hu, rfl⟩ := mem_gface.mp hp
      obtain ⟨u', hu', rfl⟩ := mem_gface.mp hq
      rcases lt_trichotomy u u' with h1 | h1 | h1
      · left; exact Prod.mk_le_mk.mpr ⟨h1.le, (hgg u u' hu hu' h1).2⟩
      · subst h1
        rcases le_total (g' u) (g u) with h2 | h2
        · left; exact Prod.mk_le_mk.mpr ⟨le_rfl, h2⟩
        · right; exact Prod.mk_le_mk.mpr ⟨le_rfl, h2⟩
      · right; exact Prod.mk_le_mk.mpr ⟨h1.le, (hgg u' u hu' hu h1).1⟩
    · obtain ⟨u, hu, rfl⟩ := mem_gface.mp hp
      obtain ⟨u', hu', rfl⟩ := mem_gface.mp hq
      rcases le_total u u' with h1 | h1
      · left; exact Prod.mk_le_mk.mpr ⟨h1, hg' u u' hu hu' h1⟩
      · right; exact Prod.mk_le_mk.mpr ⟨h1, hg' u' u hu' hu h1⟩
  · exact ⟨_, Finset.mem_image_of_mem Prod.fst hmem⟩
  · intro heq
    have hmem' : a ∈ (gface g a ∪ gface g' a).image Prod.fst := heq ▸ Finset.mem_univ a
    obtain ⟨p, hp, hpa⟩ := Finset.mem_image.mp hmem'
    rcases Finset.mem_union.mp hp with hp | hp
    · obtain ⟨u, hu, rfl⟩ := mem_gface.mp hp
      exact hu hpa
    · obtain ⟨u, hu, rfl⟩ := mem_gface.mp hp
      exact hu hpa
  · exact ⟨_, Finset.mem_image_of_mem Prod.snd hmem⟩
  · intro heq
    have hmem' : r ∈ (gface g a ∪ gface g' a).image Prod.snd := heq ▸ Finset.mem_univ r
    obtain ⟨p, hp, hpr⟩ := Finset.mem_image.mp hmem'
    rcases Finset.mem_union.mp hp with hp | hp
    · obtain ⟨u, hu, rfl⟩ := mem_gface.mp hp
      exact (hr u hu).1 hpr
    · obtain ⟨u, hu, rfl⟩ := mem_gface.mp hp
      exact (hr u hu).2 hpr

section stepmaps
variable {k : ℕ}

def cl (x : ℕ) : Fin (k + 2) := ⟨min x (k + 1), by omega⟩

lemma cl_val (x : ℕ) : ((cl x : Fin (k + 2)) : ℕ) = min x (k + 1) := rfl

def mp (f : ℕ → ℕ) : Fin (k + 2) → Fin (k + 2) := fun u => cl (f u.val)

lemma mp_val (f : ℕ → ℕ) (u : Fin (k + 2)) :
    ((mp f u : Fin (k + 2)) : ℕ) = min (f u.val) (k + 1) := rfl

def st (c i d : ℕ) : ℕ → ℕ := fun u => if u < i then c else d

lemma exists_ne' (a : Fin (k + 2)) : ∃ u, u ≠ a := by
  by_cases h : a.val = 0
  · exact ⟨cl 1, fun e => by have := congrArg Fin.val e; simp only [cl_val] at this; omega⟩
  · exact ⟨cl 0, fun e => by have := congrArg Fin.val e; simp only [cl_val] at this; omega⟩

lemma Compat.symm' {m : ℕ} {s t : Finset (Fin m × Fin m)} (h : Compat s t) : Compat t s := by
  obtain ⟨S, hS, h1, h2⟩ := h
  exact ⟨S, hS, h2, h1⟩

lemma cHT (f h : ℕ → ℕ) (a b : Fin (k + 2))
    (hf : ∀ u u' : ℕ, u ≤ u' → f u ≤ f u') (hh : ∀ t t' : ℕ, t ≤ t' → h t ≤ h t')
    (H : ∀ u t : ℕ, u < k + 2 → t < k + 2 → u ≠ a.val → t ≠ b.val →
      ((u ≤ min (h t) (k + 1) ∧ min (f u) (k + 1) ≤ t) ∨
        (min (h t) (k + 1) ≤ u ∧ t ≤ min (f u) (k + 1))) ∧
      min (h t) (k + 1) ≠ a.val ∧ min (f u) (k + 1) ≠ b.val) :
    Compat (gface (mp f) a) (tface (mp h) b) := by
  apply compat_HT
  · exact exists_ne' _
  · intro u u' _ _ huu
    have := hf u.val u'.val (Fin.le_def.mp huu)
    simp only [Fin.le_def, mp_val]; omega
  · intro t t' _ _ htt
    have := hh t.val t'.val (Fin.le_def.mp htt)
    simp only [Fin.le_def, mp_val]; omega
  · intro u t hu ht
    have := (H u.val t.val u.isLt t.isLt (Fin.val_ne_of_ne hu) (Fin.val_ne_of_ne ht)).1
    simp only [Fin.le_def, mp_val]; omega
  · intro t ht e
    have hx := (H (if a.val = 0 then 1 else 0) t.val (by split_ifs <;> omega) t.isLt
      (by split_ifs <;> omega) (Fin.val_ne_of_ne ht)).2.1
    have e' := congrArg Fin.val e
    rw [mp_val] at e'
    exact hx e'
  · intro u hu e
    have hx := (H u.val (if b.val = 0 then 1 else 0) u.isLt (by split_ifs <;> omega)
      (Fin.val_ne_of_ne hu) (by split_ifs <;> omega)).2.2
    have e' := congrArg Fin.val e
    rw [mp_val] at e'
    exact hx e'

lemma cHH (f g : ℕ → ℕ) (a : Fin (k + 2)) (r : ℕ) (hr : r ≤ k + 1)
    (hf : ∀ u u' : ℕ, u ≤ u' → f u ≤ f u') (hg : ∀ u u' : ℕ, u ≤ u' → g u ≤ g u')
    (H : ∀ u u' : ℕ, u < u' → u' < k + 2 → u ≠ a.val → u' ≠ a.val →
      min (f u) (k + 1) ≤ min (g u') (k + 1) ∧ min (g u) (k + 1) ≤ min (f u') (k + 1))
    (R : ∀ u : ℕ, u < k + 2 → u ≠ a.val → min (f u) (k + 1) ≠ r ∧ min (g u) (k + 1) ≠ r) :
    Compat (gface (mp f) a) (gface (mp g) a) := by
  apply compat_HH (mp f) (mp g) a (cl r)
  · exact exists_ne' _
  · intro u u' _ _ huu
    have := hf u.val u'.val (Fin.le_def.mp huu)
    simp only [Fin.le_def, mp_val]; omega
  · intro u u' _ _ huu
    have := hg u.val u'.val (Fin.le_def.mp huu)
    simp only [Fin.le_def, mp_val]; omega
  · intro u u' hu hu' huu
    have := H u.val u'.val (Fin.lt_def.mp huu) u'.isLt (Fin.val_ne_of_ne hu) (Fin.val_ne_of_ne hu')
    simp only [Fin.le_def, mp_val]; omega
  · intro u hu
    have := R u.val u.isLt (Fin.val_ne_of_ne hu)
    constructor
    · intro e
      have e' := congrArg Fin.val e
      rw [mp_val, cl_val] at e'
      omega
    · intro e
      have e' := congrArg Fin.val e
      rw [mp_val, cl_val] at e'
      omega

lemma st_ne_id (c i d : ℕ) (hk : 1 ≤ k) : (mp (st c i d) : Fin (k + 2) → Fin (k + 2)) ≠ id := by
  intro e
  by_cases hi : i ≤ 1
  · have e1 := congrArg Fin.val (congrFun e (⟨1, by omega⟩ : Fin (k + 2)))
    have e2 := congrArg Fin.val (congrFun e (⟨2, by omega⟩ : Fin (k + 2)))
    simp only [mp_val, st, id] at e1 e2
    split_ifs at e1 e2 <;> omega
  · have e1 := congrArg Fin.val (congrFun e (⟨0, by omega⟩ : Fin (k + 2)))
    have e2 := congrArg Fin.val (congrFun e (⟨1, by omega⟩ : Fin (k + 2)))
    simp only [mp_val, st, id] at e1 e2
    split_ifs at e1 e2 <;> omega

structure Cfg (A B : Set (Finset (Fin (k + 2) × Fin (k + 2)))) : Prop where
  gA : ∀ w : Fin (k + 2) → Fin (k + 2), w ≠ id → ∃ v, gface w v ∈ A
  gB : ∀ w : Fin (k + 2) → Fin (k + 2), w ≠ id → ∃ v, gface w v ∈ B
  tA : ∀ w : Fin (k + 2) → Fin (k + 2), w ≠ id → ∃ v, tface w v ∈ A
  tB : ∀ w : Fin (k + 2) → Fin (k + 2), w ≠ id → ∃ v, tface w v ∈ B
  inc : ∀ s ∈ A, ∀ t ∈ B, ¬ Compat s t

lemma Cfg.swap {A B : Set (Finset (Fin (k + 2) × Fin (k + 2)))} (h : Cfg A B) : Cfg B A :=
  ⟨h.gB, h.gA, h.tB, h.tA, fun s hs t ht hst => h.inc t ht s hs hst.symm'⟩

lemma Cfg.no {A B : Set (Finset (Fin (k + 2) × Fin (k + 2)))} (h : Cfg A B)
    {s t : Finset (Fin (k + 2) × Fin (k + 2))} (hs : s ∈ A) (ht : t ∈ B) (hst : Compat s t) :
    False := h.inc s hs t ht hst

lemma Cfg.no' {A B : Set (Finset (Fin (k + 2) × Fin (k + 2)))} (h : Cfg A B)
    {s t : Finset (Fin (k + 2) × Fin (k + 2))} (hs : s ∈ A) (ht : t ∈ B) (hst : Compat t s) :
    False := h.inc s hs t ht hst.symm'

lemma K1 (c : ℕ) (a b : Fin (k + 2)) (hc : c ≤ k) (ha1 : 1 ≤ a.val) (ha2 : a.val ≤ k)
    (hb : b.val = c + 1) :
    Compat (gface (mp (st 0 1 c)) a) (tface (mp (st 0 (c + 1) (k + 1))) b) := by
  apply cHT
  · intro u u' h; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega
  · intro t t' h; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega
  · intro u t hu ht hua htb; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega

lemma K2 (c : ℕ) (a b : Fin (k + 2)) (hc : c + 1 ≤ k) (ha1 : 1 ≤ a.val) (ha2 : a.val ≤ k)
    (hb : b.val = c + 1) :
    Compat (gface (mp (st c (k + 1) (k + 1))) a) (tface (mp (st 0 (c + 1) (k + 1))) b) := by
  apply cHT
  · intro u u' h; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega
  · intro t t' h; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega
  · intro u t hu ht hua htb; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega

lemma K3 (c : ℕ) (v : Fin (k + 2)) (hk : 1 ≤ k) (hc : c ≤ k) (hv : v.val = k + 1) :
    Compat (gface (mp (st c (k + 1) (k + 1))) v) (gface (mp (st 0 1 c)) v) := by
  apply cHH _ _ _ (k + 1) (by omega)
  · intro u u' h; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega
  · intro u u' h; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega
  · intro u u' h1 h2 h3 h4; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega
  · intro u h1 h2; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega

lemma K4 (c : ℕ) (v : Fin (k + 2)) (hk : 1 ≤ k) (hc : 1 ≤ c) (hc' : c ≤ k) (hv : v.val = 0) :
    Compat (gface (mp (st 0 1 c)) v) (gface (mp (st c (k + 1) (k + 1))) v) := by
  apply cHH _ _ _ 0 (by omega)
  · intro u u' h; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega
  · intro u u' h; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega
  · intro u u' h1 h2 h3 h4; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega
  · intro u h1 h2; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega

lemma K5 (c : ℕ) (a b : Fin (k + 2)) (hc : c ≤ k) (ha1 : 1 ≤ a.val) (ha2 : a.val ≤ k)
    (hb0 : b.val ≠ 0) (hbc : b.val ≠ c) :
    Compat (gface (mp (st 0 1 c)) a) (tface (mp (st 0 c (k + 1))) b) := by
  apply cHT
  · intro u u' h; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega
  · intro t t' h; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega
  · intro u t hu ht hua htb; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega

lemma K6 (c : ℕ) (a b : Fin (k + 2)) (hc1 : 1 ≤ c) (hc : c ≤ k) (ha1 : 1 ≤ a.val)
    (ha2 : a.val ≤ k) (hb : b.val = 0) :
    Compat (gface (mp (st c (k + 1) (k + 1))) a) (tface (mp (st 0 c (k + 1))) b) := by
  apply cHT
  · intro u u' h; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega
  · intro t t' h; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega
  · intro u t hu ht hua htb; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega

lemma selfH (c i d : ℕ) (v : Fin (k + 2)) (hk : 1 ≤ k) (hcd : c ≤ d) :
    Compat (gface (mp (st c i d)) v) (gface (mp (st c i d)) v) := by

  have hr : ∃ r, r ≤ k + 1 ∧ r ≠ min c (k + 1) ∧ r ≠ min d (k + 1) := by
    by_cases h0 : min c (k + 1) ≠ 0 ∧ min d (k + 1) ≠ 0
    · exact ⟨0, by omega, by omega, by omega⟩
    · by_cases h1 : min c (k + 1) ≠ 1 ∧ min d (k + 1) ≠ 1
      · exact ⟨1, by omega, by omega, by omega⟩
      · exact ⟨2, by omega, by omega, by omega⟩
  obtain ⟨r, hr1, hr2, hr3⟩ := hr
  apply cHH _ _ _ r hr1
  · intro u u' h; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega
  · intro u u' h; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega
  · intro u u' h1 h2 h3 h4; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega
  · intro u h1 h2; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega

theorem Ystep {A B : Set (Finset (Fin (k + 2) × Fin (k + 2)))} (hC : Cfg A B) (c : ℕ)
    (hk : 1 ≤ k) (hc1 : 1 ≤ c) (hck' : c + 1 ≤ k)
    (hY : tface (mp (st 0 c (k + 1))) (cl c) ∉ A)
    (ha : gface (mp (st 0 1 c)) (cl (k + 1)) ∉ A)
    (hf : gface (mp (st c (k + 1) (k + 1))) (cl 0) ∉ A) :
    tface (mp (st 0 (c + 1) (k + 1))) (cl (c + 1)) ∉ B := by
  intro hYn
  have hck : c ≤ k := by omega
  have hbn : ((cl (c + 1) : Fin (k + 2)) : ℕ) = c + 1 := by rw [cl_val]; omega

  obtain ⟨v1, hv1⟩ := hC.gA (mp (st 0 1 c)) (st_ne_id _ _ _ hk)
  have h1 : v1.val = 0 := by
    by_contra h0
    by_cases ht : v1.val = k + 1
    · have : v1 = cl (k + 1) := Fin.ext (by rw [cl_val]; omega)
      subst this; exact ha hv1
    · have := v1.isLt
      exact hC.no hv1 hYn (K1 c v1 _ hck (by omega) (by omega) hbn)

  obtain ⟨v2, hv2⟩ := hC.gA (mp (st c (k + 1) (k + 1))) (st_ne_id _ _ _ hk)
  have h2 : v2.val = k + 1 := by
    by_contra h0
    by_cases ht : v2.val = 0
    · have : v2 = cl 0 := Fin.ext (by rw [cl_val]; omega)
      subst this; exact hf hv2
    · have := v2.isLt
      exact hC.no hv2 hYn (K2 c v2 _ hck' (by omega) (by omega) hbn)

  obtain ⟨v3, hv3⟩ := hC.gB (mp (st 0 1 c)) (st_ne_id _ _ _ hk)
  have h3 : 1 ≤ v3.val ∧ v3.val ≤ k := by
    by_contra h0
    by_cases ht : v3.val = 0
    · have : v3 = v1 := Fin.ext (by omega)
      subst this
      exact hC.no hv1 hv3 (selfH _ _ _ _ hk (by omega))
    · have := v3.isLt
      have h3' : v3.val = k + 1 := by omega
      have : v3 = v2 := Fin.ext (by omega)
      subst this
      exact hC.no hv2 hv3 (K3 c v3 hk hck h3')

  obtain ⟨w1, hw1⟩ := hC.tA (mp (st 0 c (k + 1))) (st_ne_id _ _ _ hk)
  have h4 : w1.val = 0 := by
    by_contra h0
    by_cases ht : w1.val = c
    · have : w1 = cl c := Fin.ext (by rw [cl_val]; omega)
      subst this; exact hY hw1
    · exact hC.no' hw1 hv3 (K5 c v3 w1 hck h3.1 h3.2 h0 ht)

  obtain ⟨v4, hv4⟩ := hC.gB (mp (st c (k + 1) (k + 1))) (st_ne_id _ _ _ hk)
  by_cases ht : v4.val = k + 1
  · have : v4 = v2 := Fin.ext (by omega)
    subst this
    exact hC.no hv2 hv4 (selfH _ _ _ _ hk (by omega))
  · by_cases ht0 : v4.val = 0
    · have : v4 = v1 := Fin.ext (by omega)
      subst this
      exact hC.no hv1 hv4 (K4 c v4 hk hc1 hck ht0)
    · have := v4.isLt
      exact hC.no' hw1 hv4 (K6 c v4 w1 hc1 hck (by omega) (by omega) h4)

end stepmaps

section steps
variable {k : ℕ}

lemma gface_congr {w w' : Fin (k + 2) → Fin (k + 2)} {a : Fin (k + 2)}
    (h : ∀ u, u ≠ a → w u = w' u) : gface w a = gface w' a := by
  ext p
  rw [mem_gface, mem_gface]
  constructor
  · rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, by rw [h u hu]⟩
  · rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, by rw [h u hu]⟩

lemma HT (c i d c' i' d' : ℕ) (a b : Fin (k + 2)) (h1 : c ≤ d) (h2 : c' ≤ d')
    (H : ∀ u t : ℕ, u < k + 2 → t < k + 2 → u ≠ a.val → t ≠ b.val →
      ((u ≤ min (st c' i' d' t) (k + 1) ∧ min (st c i d u) (k + 1) ≤ t) ∨
        (min (st c' i' d' t) (k + 1) ≤ u ∧ t ≤ min (st c i d u) (k + 1))) ∧
      min (st c' i' d' t) (k + 1) ≠ a.val ∧ min (st c i d u) (k + 1) ≠ b.val) :
    Compat (gface (mp (st c i d)) a) (tface (mp (st c' i' d')) b) := by
  apply cHT
  · intro u u' h; simp only [st]; split_ifs <;> omega
  · intro t t' h; simp only [st]; split_ifs <;> omega
  · exact H

theorem Astep {A B : Set (Finset (Fin (k + 2) × Fin (k + 2)))} (hC : Cfg A B) (c : ℕ)
    (hk : 1 ≤ k) (hc : c + 2 ≤ k)
    (hY : tface (mp (st 0 (c + 1) (k + 1))) (cl (c + 1)) ∉ A)
    (ha : gface (mp (st 0 1 c)) (cl (k + 1)) ∉ B) :
    gface (mp (st 0 1 (c + 2))) (cl (k + 1)) ∉ B := by
  intro hG
  have hT : ((cl (k + 1) : Fin (k + 2)) : ℕ) = k + 1 := by rw [cl_val, min_self]
  obtain ⟨w4, hw4⟩ := hC.tA (mp (st 0 (c + 2) k)) (st_ne_id _ _ _ hk)
  have h4 : w4.val = 0 ∨ w4.val = c + 2 := by
    by_contra h
    exact hC.no' hw4 hG (HT _ _ _ _ _ _ _ _ (by omega) (by omega) (by
      intro u t hu ht hua htb; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega))
  obtain ⟨w6, hw6⟩ := hC.tA (mp (st 1 (c + 2) k)) (st_ne_id _ _ _ hk)
  have h6 : w6.val = 0 ∨ w6.val = c + 2 := by
    by_contra h
    exact hC.no' hw6 hG (HT _ _ _ _ _ _ _ _ (by omega) (by omega) (by
      intro u t hu ht hua htb; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega))
  obtain ⟨v3, hv3⟩ := hC.gB (mp (st (c + 1) (k + 1) (k + 1))) (st_ne_id _ _ _ hk)
  have h3 : v3.val = 0 ∨ v3.val = k := by
    by_contra h
    have := v3.isLt
    exact hC.no' hw4 hv3 (HT _ _ _ _ _ _ _ _ (by omega) (by omega) (by
      intro u t hu ht hua htb; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega))
  rcases h3 with h3 | h3
  · exact hC.no' hw6 hv3 (HT _ _ _ _ _ _ _ _ (by omega) (by omega) (by
      intro u t hu ht hua htb; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega))
  · obtain ⟨w5, hw5⟩ := hC.tA (mp (st 0 (c + 1) (k + 1))) (st_ne_id _ _ _ hk)
    have h5 : w5.val = k + 1 := by
      by_contra h
      by_cases hY' : w5.val = c + 1
      · have : w5 = cl (c + 1) := Fin.ext (by rw [cl_val]; omega)
        subst this; exact hY hw5
      · have := w5.isLt
        exact hC.no' hw5 hv3 (HT _ _ _ _ _ _ _ _ (by omega) (by omega) (by
      intro u t hu ht hua htb; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega))
    obtain ⟨v1, hv1⟩ := hC.gB (mp (st 0 1 c)) (st_ne_id _ _ _ hk)
    have h1 : v1.val = 0 := by
      by_contra h
      by_cases hT' : v1.val = k + 1
      · have : v1 = cl (k + 1) := Fin.ext (by rw [hT]; exact hT')
        subst this; exact ha hv1
      · have := v1.isLt
        exact hC.no' hw5 hv1 (HT _ _ _ _ _ _ _ _ (by omega) (by omega) (by
      intro u t hu ht hua htb; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega))
    obtain ⟨v2, hv2⟩ := hC.gB (mp (st (c + 1) 0 (c + 1))) (st_ne_id _ _ _ hk)
    have h2 : v2.val = 0 := by
      by_contra h
      by_cases hT' : v2.val = k + 1
      · exact hC.no' hw4 hv2 (HT _ _ _ _ _ _ _ _ (by omega) (by omega) (by
      intro u t hu ht hua htb; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega))
      · have := v2.isLt
        exact hC.no' hw5 hv2 (HT _ _ _ _ _ _ _ _ (by omega) (by omega) (by
      intro u t hu ht hua htb; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega))
    obtain ⟨w7, hw7⟩ := hC.tA (mp (st 1 (c + 1) (k + 1))) (st_ne_id _ _ _ hk)
    have h7 : w7.val = c := by
      by_contra h
      exact hC.no' hw7 hv1 (HT _ _ _ _ _ _ _ _ (by omega) (by omega) (by
      intro u t hu ht hua htb; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega))
    exact hC.no' hw7 hv2 (HT _ _ _ _ _ _ _ _ (by omega) (by omega) (by
      intro u t hu ht hua htb; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega))

theorem Fstep {A B : Set (Finset (Fin (k + 2) × Fin (k + 2)))} (hC : Cfg A B) (c : ℕ)
    (hk : 1 ≤ k) (hc1 : 1 ≤ c) (hc : c + 2 ≤ k)
    (hY : tface (mp (st 0 (c + 1) (k + 1))) (cl (c + 1)) ∉ A)
    (hf : gface (mp (st c (k + 1) (k + 1))) (cl 0) ∉ B) :
    gface (mp (st (c + 2) (k + 1) (k + 1))) (cl 0) ∉ B := by
  intro hG
  have hZ : ((cl 0 : Fin (k + 2)) : ℕ) = 0 := by rw [cl_val]; omega
  obtain ⟨w6, hw6⟩ := hC.tA (mp (st 1 (c + 2) k)) (st_ne_id _ _ _ hk)
  have h6 : w6.val = c + 2 ∨ w6.val = k + 1 := by
    by_contra h
    have := w6.isLt
    exact hC.no' hw6 hG (HT _ _ _ _ _ _ _ _ (by omega) (by omega) (by
      intro u t hu ht hua htb; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega))
  obtain ⟨v1, hv1⟩ := hC.gB (mp (st 0 1 (c + 1))) (st_ne_id _ _ _ hk)
  have h1t : v1.val ≠ k + 1 := by
    intro h
    exact hC.no' hw6 hv1 (HT _ _ _ _ _ _ _ _ (by omega) (by omega) (by
      intro u t hu ht hua htb; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega))
  by_cases h10 : v1.val = 0
  · obtain ⟨w7, hw7⟩ := hC.tA (mp (st 1 (c + 1) (k + 1))) (st_ne_id _ _ _ hk)
    by_cases h7 : w7.val = c + 1
    · exact hC.no' hw7 hG (HT _ _ _ _ _ _ _ _ (by omega) (by omega) (by
      intro u t hu ht hua htb; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega))
    · exact hC.no' hw7 hv1 (HT _ _ _ _ _ _ _ _ (by omega) (by omega) (by
      intro u t hu ht hua htb; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega))
  · have hv1lt := v1.isLt
    obtain ⟨w5, hw5⟩ := hC.tA (mp (st 0 (c + 1) (k + 1))) (st_ne_id _ _ _ hk)
    have h5 : w5.val = 0 := by
      by_contra h
      by_cases hY' : w5.val = c + 1
      · have : w5 = cl (c + 1) := Fin.ext (by rw [cl_val]; omega)
        subst this; exact hY hw5
      · exact hC.no' hw5 hv1 (HT _ _ _ _ _ _ _ _ (by omega) (by omega) (by
      intro u t hu ht hua htb; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega))
    obtain ⟨v2, hv2⟩ := hC.gB (mp (st c (k + 1) (k + 1))) (st_ne_id _ _ _ hk)
    have h2 : v2.val = k + 1 := by
      by_contra h
      by_cases h20 : v2.val = 0
      · have : v2 = cl 0 := Fin.ext (by rw [hZ]; exact h20)
        subst this; exact hf hv2
      · have := v2.isLt
        exact hC.no' hw5 hv2 (HT _ _ _ _ _ _ _ _ (by omega) (by omega) (by
      intro u t hu ht hua htb; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega))
    obtain ⟨v3, hv3⟩ := hC.gB (mp (st (c + 1) 0 (c + 1))) (st_ne_id _ _ _ hk)
    have h3 : v3.val = k + 1 := by
      by_contra h
      by_cases h30 : v3.val = 0
      · obtain ⟨w7, hw7⟩ := hC.tA (mp (st 1 (c + 1) (k + 1))) (st_ne_id _ _ _ hk)
        by_cases h7 : w7.val = c + 1
        · exact hC.no' hw7 hG (HT _ _ _ _ _ _ _ _ (by omega) (by omega) (by
      intro u t hu ht hua htb; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega))
        · exact hC.no' hw7 hv3 (HT _ _ _ _ _ _ _ _ (by omega) (by omega) (by
      intro u t hu ht hua htb; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega))
      · have := v3.isLt
        exact hC.no' hw5 hv3 (HT _ _ _ _ _ _ _ _ (by omega) (by omega) (by
      intro u t hu ht hua htb; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega))
    obtain ⟨w4, hw4⟩ := hC.tA (mp (st 0 (c + 2) k)) (st_ne_id _ _ _ hk)
    by_cases h4 : w4.val = c + 1
    · exact hC.no' hw4 hv2 (HT _ _ _ _ _ _ _ _ (by omega) (by omega) (by
      intro u t hu ht hua htb; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega))
    · exact hC.no' hw4 hv3 (HT _ _ _ _ _ _ _ _ (by omega) (by omega) (by
      intro u t hu ht hua htb; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega))

end steps

section stage2
variable {k : ℕ}

def e3 (k c : ℕ) : ℕ → ℕ := fun u => if u < 1 then 0 else if u < k + 1 then c else k + 1

lemma HT3 (c c' i' d' : ℕ) (a b : Fin (k + 2)) (h1 : c ≤ k + 1) (h2 : c' ≤ d')
    (H : ∀ u t : ℕ, u < k + 2 → t < k + 2 → u ≠ a.val → t ≠ b.val →
      ((u ≤ min (st c' i' d' t) (k + 1) ∧ min (e3 k c u) (k + 1) ≤ t) ∨
        (min (st c' i' d' t) (k + 1) ≤ u ∧ t ≤ min (e3 k c u) (k + 1))) ∧
      min (st c' i' d' t) (k + 1) ≠ a.val ∧ min (e3 k c u) (k + 1) ≠ b.val) :
    Compat (gface (mp (e3 k c)) a) (tface (mp (st c' i' d')) b) := by
  apply cHT
  · intro u u' h; simp only [e3]; split_ifs <;> omega
  · intro t t' h; simp only [st]; split_ifs <;> omega
  · exact H

lemma e3_ne_id (c : ℕ) (hk : 2 ≤ k) : (mp (e3 k c) : Fin (k + 2) → Fin (k + 2)) ≠ id := by
  intro e
  have e1 := congrArg Fin.val (congrFun e (⟨1, by omega⟩ : Fin (k + 2)))
  have e2 := congrArg Fin.val (congrFun e (⟨2, by omega⟩ : Fin (k + 2)))
  simp only [mp_val, e3, id] at e1 e2
  split_ifs at e1 e2 <;> omega

theorem L1 {A B : Set (Finset (Fin (k + 2) × Fin (k + 2)))} (hC : Cfg A B) (j : ℕ)
    (hk : 1 ≤ k) (hj : j ≤ k + 1)
    (hY : tface (mp (st 0 j (k + 1))) (cl j) ∉ A)
    (v : Fin (k + 2)) (hv1 : 1 ≤ v.val) (hv2 : v.val ≤ k) :
    gface (mp (st j 0 j)) v ∉ B := by
  intro hx
  obtain ⟨w, hw⟩ := hC.tA (mp (st 0 j (k + 1))) (st_ne_id _ _ _ hk)
  by_cases h : w.val = j
  · have : w = cl j := Fin.ext (by rw [cl_val]; omega)
    subst this; exact hY hw
  · exact hC.no' hw hx (HT _ _ _ _ _ _ _ _ (by omega) (by omega) (by
      intro u t hu ht hua htb; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega))

lemma U1 {A B : Set (Finset (Fin (k + 2) × Fin (k + 2)))} (hC : Cfg A B) (d : ℕ)
    (hk : 1 ≤ k) (hd1 : 1 ≤ d) (hd : d + 1 ≤ k) (a : Fin (k + 2)) (ha : 2 ≤ a.val)
    (ha' : a.val ≤ k) (hE : gface (mp (e3 k (d + 1))) a ∈ A) (v : Fin (k + 2))
    (hv : v.val = 0) : gface (mp (st d 0 d)) v ∉ A := by
  intro hx
  obtain ⟨w, hw⟩ := hC.tB (mp (st 1 (d + 1) (k + 1))) (st_ne_id _ _ _ hk)
  by_cases h : w.val = d
  · exact hC.no hE hw (HT3 _ _ _ _ _ _ (by omega) (by omega) (by
      intro u t hu ht hua htb; simp only [st, e3]; split_ifs <;> (try simp only [min_self]) <;> omega))
  · exact hC.no hx hw (HT _ _ _ _ _ _ _ _ (by omega) (by omega) (by
      intro u t hu ht hua htb; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega))

lemma U2 {A B : Set (Finset (Fin (k + 2) × Fin (k + 2)))} (hC : Cfg A B) (d : ℕ)
    (hk : 1 ≤ k) (hd1 : 1 ≤ d) (hd : d + 1 ≤ k) (a : Fin (k + 2)) (ha : 1 ≤ a.val)
    (ha' : a.val + 1 ≤ k) (hE : gface (mp (e3 k (d + 1))) a ∈ A) (v : Fin (k + 2))
    (hv : v.val = k + 1) : gface (mp (st d 0 d)) v ∉ A := by
  intro hx
  obtain ⟨w, hw⟩ := hC.tB (mp (st 0 (d + 1) k)) (st_ne_id _ _ _ hk)
  by_cases h : w.val = d
  · exact hC.no hE hw (HT3 _ _ _ _ _ _ (by omega) (by omega) (by
      intro u t hu ht hua htb; simp only [st, e3]; split_ifs <;> (try simp only [min_self]) <;> omega))
  · exact hC.no hx hw (HT _ _ _ _ _ _ _ _ (by omega) (by omega) (by
      intro u t hu ht hua htb; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega))

lemma U2r {A B : Set (Finset (Fin (k + 2) × Fin (k + 2)))} (hC : Cfg A B) (c : ℕ)
    (hk : 1 ≤ k) (hc1 : 1 ≤ c) (hc : c + 1 ≤ k) (a : Fin (k + 2)) (ha : 2 ≤ a.val)
    (ha' : a.val ≤ k) (hE : gface (mp (e3 k c)) a ∈ A) (v : Fin (k + 2))
    (hv : v.val = 0) : gface (mp (st (c + 1) 0 (c + 1))) v ∉ A := by
  intro hx
  obtain ⟨w, hw⟩ := hC.tB (mp (st 1 (c + 1) (k + 1))) (st_ne_id _ _ _ hk)
  by_cases h : w.val = c + 1
  · exact hC.no hE hw (HT3 _ _ _ _ _ _ (by omega) (by omega) (by
      intro u t hu ht hua htb; simp only [st, e3]; split_ifs <;> (try simp only [min_self]) <;> omega))
  · exact hC.no hx hw (HT _ _ _ _ _ _ _ _ (by omega) (by omega) (by
      intro u t hu ht hua htb; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega))

lemma Eface {A B : Set (Finset (Fin (k + 2) × Fin (k + 2)))} (hC : Cfg A B) (d : ℕ)
    (hk : 3 ≤ k) (hd1 : 1 ≤ d) (hd : d + 2 ≤ k)
    (hx : ∀ v : Fin (k + 2), 1 ≤ v.val → v.val ≤ k → gface (mp (st d 0 d)) v ∉ A)
    (hf : gface (mp (st (d + 1) (k + 1) (k + 1))) (cl 0) ∉ A)
    (ha : gface (mp (st 0 1 (d + 1))) (cl (k + 1)) ∉ A)
    (hex1 : ∀ v : Fin (k + 2), v.val = 1 → gface (mp (e3 k (d + 1))) v ∉ A) :
    ∃ v : Fin (k + 2), v.val = k ∧ gface (mp (e3 k (d + 1))) v ∈ A := by
  obtain ⟨v, hv⟩ := hC.gA (mp (e3 k (d + 1))) (e3_ne_id _ (by omega))
  refine ⟨v, ?_, hv⟩
  by_contra hne
  have hvlt := v.isLt
  by_cases h0 : v.val = 0
  · have hv0 : v = cl 0 := Fin.ext (by rw [cl_val]; omega)
    subst hv0
    apply hf
    have : gface (mp (st (d + 1) (k + 1) (k + 1))) (cl 0 : Fin (k + 2)) =
        gface (mp (e3 k (d + 1))) (cl 0) := by
      apply gface_congr
      intro u hu
      have hu' := Fin.val_ne_of_ne hu
      have := u.isLt
      apply Fin.ext
      simp only [mp_val, st, e3]
      split_ifs <;> omega
    rw [this]; exact hv
  · by_cases ht : v.val = k + 1
    · have hvt : v = cl (k + 1) := Fin.ext (by rw [cl_val, min_self]; exact ht)
      subst hvt
      apply ha
      have : gface (mp (st 0 1 (d + 1))) (cl (k + 1) : Fin (k + 2)) =
          gface (mp (e3 k (d + 1))) (cl (k + 1)) := by
        apply gface_congr
        intro u hu
        have hu' := Fin.val_ne_of_ne hu
        have := u.isLt
        apply Fin.ext
        simp only [mp_val, st, e3]
        split_ifs <;> omega
      rw [this]; exact hv
    · by_cases h1 : v.val = 1
      · exact hex1 v h1 hv
      ·
        obtain ⟨u, hu⟩ := hC.gA (mp (st d 0 d)) (st_ne_id _ _ _ (by omega))
        have hult := u.isLt
        by_cases hu0 : u.val = 0
        · exact U1 hC d (by omega) hd1 (by omega) v (by omega) (by omega) hv u hu0 hu
        · by_cases hut : u.val = k + 1
          · exact U2 hC d (by omega) hd1 (by omega) v (by omega) (by omega) hv u hut hu
          · exact hx u (by omega) (by omega) hu

theorem Stage2 {A B : Set (Finset (Fin (k + 2) × Fin (k + 2)))} (hC : Cfg A B) (m : ℕ)
    (hkm : k = 2 * m + 3)
    (hx : ∀ i, 2 * i + 1 ≤ k → ∀ v : Fin (k + 2), 1 ≤ v.val → v.val ≤ k →
      gface (mp (st (2 * i + 1) 0 (2 * i + 1))) v ∉ A)
    (hf : ∀ i, 2 * i + 3 ≤ k → gface (mp (st (2 * i + 2) (k + 1) (k + 1))) (cl 0) ∉ A)
    (ha : ∀ i, 2 * i + 3 ≤ k → gface (mp (st 0 1 (2 * i + 2))) (cl (k + 1)) ∉ A)
    (h1 : ∀ v : Fin (k + 2), v.val = k + 1 → gface (mp (st 1 0 1)) v ∈ A)
    (hkt : ∀ v : Fin (k + 2), v.val = k + 1 → gface (mp (st k 0 k)) v ∉ A) : False := by
  have hk3 : 3 ≤ k := by omega
  have key : ∀ i, 2 * i + 3 ≤ k →
      ∃ v : Fin (k + 2), v.val = k ∧ gface (mp (e3 k (2 * i + 2))) v ∈ A := by
    intro i
    induction i with
    | zero =>
      intro hi
      apply Eface hC 1 hk3 (by omega) (by omega) (hx 0 (by omega)) (hf 0 (by omega))
        (ha 0 (by omega))
      intro v hv hE
      have hT : ((cl (k + 1) : Fin (k + 2)) : ℕ) = k + 1 := by rw [cl_val, min_self]
      exact U2 hC 1 (by omega) (by omega) (by omega) v (by omega) (by omega) hE (cl (k + 1)) hT
        (h1 _ hT)
    | succ i ih =>
      intro hi
      obtain ⟨vk, hvk, hEk⟩ := ih (by omega)
      have e1 : 2 * (i + 1) + 2 = (2 * (i + 1) + 1) + 1 := by omega
      rw [e1]
      apply Eface hC (2 * (i + 1) + 1) hk3 (by omega) (by omega) (hx (i + 1) (by omega))
      · have := hf (i + 1) (by omega)
        rw [e1] at this; exact this
      · have := ha (i + 1) (by omega)
        rw [e1] at this; exact this
      · intro v hv hE

        obtain ⟨u, hu⟩ := hC.gA (mp (st (2 * (i + 1) + 1) 0 (2 * (i + 1) + 1)))
          (st_ne_id _ _ _ (by omega))
        have hult := u.isLt
        by_cases hu0 : u.val = 0
        · have e2 : 2 * (i + 1) + 1 = (2 * i + 2) + 1 := by omega
          rw [e2] at hu
          exact U2r hC (2 * i + 2) (by omega) (by omega) (by omega) vk (by omega) (by omega) hEk
            u hu0 hu
        · by_cases hut : u.val = k + 1
          · exact U2 hC (2 * (i + 1) + 1) (by omega) (by omega) (by omega) v (by omega) (by omega)
              hE u hut hu
          · exact hx (i + 1) (by omega) u (by omega) (by omega) hu

  obtain ⟨vk, hvk, hEk⟩ := key m (by omega)
  obtain ⟨u, hu⟩ := hC.gA (mp (st k 0 k)) (st_ne_id _ _ _ (by omega))
  have hult := u.isLt
  by_cases hu0 : u.val = 0
  · have e2 : k = (2 * m + 2) + 1 := by omega
    have hu' : gface (mp (st ((2 * m + 2) + 1) 0 ((2 * m + 2) + 1))) u ∈ A := by
      rw [← e2]; exact hu
    exact U2r hC (2 * m + 2) (by omega) (by omega) (by omega) vk (by omega) (by omega) hEk u hu0
      hu'
  · by_cases hut : u.val = k + 1
    · exact hkt u hut hu
    · have e3' : k = 2 * (m + 1) + 1 := by omega
      have hu' : gface (mp (st (2 * (m + 1) + 1) 0 (2 * (m + 1) + 1))) u ∈ A := by
        rw [← e3']; exact hu
      exact hx (m + 1) (by omega) u (by omega) (by omega) hu'

end stage2

section base
variable {k : ℕ}

lemma HH (c i d c' i' d' : ℕ) (a : Fin (k + 2)) (r : ℕ) (hr : r ≤ k + 1) (h1 : c ≤ d)
    (h2 : c' ≤ d')
    (H : ∀ u u' : ℕ, u < u' → u' < k + 2 → u ≠ a.val → u' ≠ a.val →
      min (st c i d u) (k + 1) ≤ min (st c' i' d' u') (k + 1) ∧
      min (st c' i' d' u) (k + 1) ≤ min (st c i d u') (k + 1))
    (R : ∀ u : ℕ, u < k + 2 → u ≠ a.val →
      min (st c i d u) (k + 1) ≠ r ∧ min (st c' i' d' u) (k + 1) ≠ r) :
    Compat (gface (mp (st c i d)) a) (gface (mp (st c' i' d')) a) := by
  apply cHH _ _ _ r hr
  · intro u u' h; simp only [st]; split_ifs <;> omega
  · intro u u' h; simp only [st]; split_ifs <;> omega
  · exact H
  · exact R

lemma Compat.selfl {m : ℕ} {s t : Finset (Fin m × Fin m)} (h : Compat s t) : Compat s s := by
  obtain ⟨S, hS, h1, _⟩ := h
  exact ⟨S, hS, h1, h1⟩

theorem Top {A B : Set (Finset (Fin (k + 2) × Fin (k + 2)))} (hC : Cfg A B) (p : ℕ)
    (hk : 3 ≤ k) (hp : p + 1 = k)
    (hf : gface (mp (st p (k + 1) (k + 1))) (cl 0) ∉ A)
    (hY : tface (mp (st 0 k (k + 1))) (cl k) ∉ B)
    (v : Fin (k + 2)) (hv : v.val = k + 1) : gface (mp (st k 0 k)) v ∉ A := by
  intro hx
  have hk1 : 1 ≤ k := by omega
  obtain ⟨we, hwe⟩ := hC.tB (mp (st 0 (k + 1) k)) (st_ne_id _ _ _ hk1)
  have he : we.val = k := by
    by_contra h
    have := we.isLt
    exact hC.no hx hwe (HT _ _ _ _ _ _ _ _ (by omega) (by omega) (by
      intro u t hu ht hua htb; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega))
  obtain ⟨vd, hvd⟩ := hC.gA (mp (st p (k + 1) (k + 1))) (st_ne_id _ _ _ hk1)
  have hd : vd.val = k := by
    by_contra h
    have := vd.isLt
    by_cases h0 : vd.val = 0
    · have : vd = cl 0 := Fin.ext (by rw [cl_val]; omega)
      subst this; exact hf hvd
    · exact hC.no hvd hwe (HT _ _ _ _ _ _ _ _ (by omega) (by omega) (by
      intro u t hu ht hua htb; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega))
  obtain ⟨vb, hvb⟩ := hC.gA (mp (st 0 1 (k + 1))) (st_ne_id _ _ _ hk1)
  have hb : vb.val = 0 ∨ vb.val = k := by
    by_contra h
    have := vb.isLt
    exact hC.no hvb hwe (HT _ _ _ _ _ _ _ _ (by omega) (by omega) (by
      intro u t hu ht hua htb; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega))
  obtain ⟨vc, hvc⟩ := hC.gA (mp (st 1 1 (k + 1))) (st_ne_id _ _ _ hk1)
  have hc' : vc.val = 0 ∨ vc.val = k := by
    by_contra h
    have := vc.isLt
    exact hC.no hvc hwe (HT _ _ _ _ _ _ _ _ (by omega) (by omega) (by
      intro u t hu ht hua htb; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega))
  obtain ⟨wg, hwg⟩ := hC.tB (mp (st 1 0 1)) (st_ne_id _ _ _ hk1)
  have hg : wg.val = k + 1 := by
    by_contra h
    have := wg.isLt
    rcases hb with hb | hb
    · exact hC.no hvb hwg (HT _ _ _ _ _ _ _ _ (by omega) (by omega) (by
      intro u t hu ht hua htb; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega))
    · by_cases hw0 : wg.val = 0
      · rcases hc' with hc' | hc'
        · exact hC.no hvc hwg (HT _ _ _ _ _ _ _ _ (by omega) (by omega) (by
      intro u t hu ht hua htb; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega))
        · exact hC.no hvc hwg (HT _ _ _ _ _ _ _ _ (by omega) (by omega) (by
      intro u t hu ht hua htb; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega))
      · exact hC.no hvb hwg (HT _ _ _ _ _ _ _ _ (by omega) (by omega) (by
      intro u t hu ht hua htb; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega))
  obtain ⟨va, hva⟩ := hC.gA (mp (st 0 2 k)) (st_ne_id _ _ _ hk1)
  have ha : va.val = 1 := by
    by_contra h
    have := va.isLt
    exact hC.no hva hwg (HT _ _ _ _ _ _ _ _ (by omega) (by omega) (by
      intro u t hu ht hua htb; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega))
  obtain ⟨wf, hwf⟩ := hC.tB (mp (st 0 k (k + 1))) (st_ne_id _ _ _ hk1)
  have := wf.isLt
  by_cases hfk : wf.val = k
  · have : wf = cl k := Fin.ext (by rw [cl_val]; omega)
    subst this; exact hY hwf
  · by_cases hf0 : wf.val = 0
    · exact hC.no hvd hwf (HT _ _ _ _ _ _ _ _ (by omega) (by omega) (by
      intro u t hu ht hua htb; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega))
    · exact hC.no hva hwf (HT _ _ _ _ _ _ _ _ (by omega) (by omega) (by
      intro u t hu ht hua htb; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega))

lemma baseR {A B : Set (Finset (Fin (k + 2) × Fin (k + 2)))} (hC : Cfg A B) (hk : 1 ≤ k)
    (hB0 : gface (mp (st 0 0 0)) (cl (k + 1)) ∈ B) :
    tface (mp (st 0 0 (k + 1))) (cl 0 : Fin (k + 2)) ∈ B := by
  have hT : ((cl (k + 1) : Fin (k + 2)) : ℕ) = k + 1 := by rw [cl_val, min_self]
  obtain ⟨v, hv⟩ := hC.gA (mp (st 0 0 0)) (st_ne_id _ _ _ hk)
  have hvt : v.val ≠ k + 1 := by
    intro h
    have : v = cl (k + 1) := Fin.ext (by rw [hT]; exact h)
    subst this
    exact hC.no hv hB0 (selfH _ _ _ _ hk (by omega))
  obtain ⟨w, hw⟩ := hC.tB (mp (st 0 0 (k + 1))) (st_ne_id _ _ _ hk)
  have hw0 : w.val = 0 := by
    by_contra h
    have := v.isLt
    exact hC.no hv hw (HT _ _ _ _ _ _ _ _ (by omega) (by omega) (by
      intro u t hu ht hua htb; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega))
  have : w = cl 0 := Fin.ext (by rw [cl_val]; omega)
  subst this; exact hw

lemma baseX1 {A B : Set (Finset (Fin (k + 2) × Fin (k + 2)))} (hC : Cfg A B) (hk : 1 ≤ k)
    (hR : tface (mp (st 0 0 (k + 1))) (cl 0 : Fin (k + 2)) ∈ B)
    (v : Fin (k + 2)) (hv : v.val = k + 1) : gface (mp (st 1 0 1)) v ∈ A := by
  have hZ : ((cl 0 : Fin (k + 2)) : ℕ) = 0 := by rw [cl_val]; omega
  obtain ⟨u, hu⟩ := hC.gA (mp (st 1 0 1)) (st_ne_id _ _ _ hk)
  have hut : u.val = k + 1 := by
    by_contra h
    have := u.isLt
    exact hC.no hu hR (HT _ _ _ _ _ _ _ _ (by omega) (by omega) (by
      intro u t hu ht hua htb; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega))
  have : u = v := Fin.ext (by omega)
  subst this; exact hu

lemma baseF1 {A B : Set (Finset (Fin (k + 2) × Fin (k + 2)))} (hC : Cfg A B) (hk : 2 ≤ k)
    (hB0 : gface (mp (st 0 0 0)) (cl (k + 1)) ∈ B) :
    gface (mp (st 1 (k + 1) (k + 1))) (cl 0 : Fin (k + 2)) ∉ B := by
  intro h
  have hT : ((cl (k + 1) : Fin (k + 2)) : ℕ) = k + 1 := by rw [cl_val, min_self]
  have hZ : ((cl 0 : Fin (k + 2)) : ℕ) = 0 := by rw [cl_val]; omega
  obtain ⟨w, hw⟩ := hC.tA (mp (st 0 1 k)) (st_ne_id _ _ _ (by omega))
  by_cases hw0 : w.val = 0
  · exact hC.no' hw h (HT _ _ _ _ _ _ _ _ (by omega) (by omega) (by
      intro u t hu ht hua htb; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega))
  · exact hC.no' hw hB0 (HT _ _ _ _ _ _ _ _ (by omega) (by omega) (by
      intro u t hu ht hua htb; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega))

lemma baseA1 {A B : Set (Finset (Fin (k + 2) × Fin (k + 2)))} (hC : Cfg A B) (hk : 2 ≤ k)
    (hX1 : ∀ v : Fin (k + 2), v.val = k + 1 → gface (mp (st 1 0 1)) v ∈ A) :
    gface (mp (st 0 1 1)) (cl (k + 1) : Fin (k + 2)) ∉ B := by
  intro h
  have hT : ((cl (k + 1) : Fin (k + 2)) : ℕ) = k + 1 := by rw [cl_val, min_self]
  exact hC.no (hX1 _ hT) h (HH _ _ _ _ _ _ _ 2 (by omega) (by omega) (by omega) (by
      intro u u' h1 h2 h3 h4; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega) (by
      intro u h1 h2; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega))

lemma baseY1 {A B : Set (Finset (Fin (k + 2) × Fin (k + 2)))} (hC : Cfg A B) (hk : 3 ≤ k)
    (hB0 : gface (mp (st 0 0 0)) (cl (k + 1)) ∈ B)
    (hX1 : ∀ v : Fin (k + 2), v.val = k + 1 → gface (mp (st 1 0 1)) v ∈ A) :
    tface (mp (st 0 1 (k + 1))) (cl 1 : Fin (k + 2)) ∉ B := by
  intro hY1
  have hT : ((cl (k + 1) : Fin (k + 2)) : ℕ) = k + 1 := by rw [cl_val, min_self]
  have h1v : ((cl 1 : Fin (k + 2)) : ℕ) = 1 := by rw [cl_val]; omega
  have hk1 : 1 ≤ k := by omega
  obtain ⟨v, hv⟩ := hC.gA (mp (st 0 (k + 1) (k + 1))) (st_ne_id _ _ _ hk1)
  have hv0 : v.val = 0 := by
    by_contra h
    have := v.isLt
    by_cases ht : v.val = k + 1
    · have : v = cl (k + 1) := Fin.ext (by rw [hT]; exact ht)
      subst this
      exact hC.no hv hB0 (HH _ _ _ _ _ _ _ 1 (by omega) (by omega) (by omega) (by
      intro u u' h1 h2 h3 h4; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega) (by
      intro u h1 h2; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega))
    · exact hC.no hv hY1 (HT _ _ _ _ _ _ _ _ (by omega) (by omega) (by
      intro u t hu ht hua htb; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega))
  obtain ⟨v', hv'⟩ := hC.gA (mp (st 0 (k + 1) k)) (st_ne_id _ _ _ hk1)
  have hv0' : v'.val = 0 := by
    by_contra h
    have := v'.isLt
    by_cases ht : v'.val = k + 1
    · have : v' = cl (k + 1) := Fin.ext (by rw [hT]; exact ht)
      subst this
      exact hC.no hv' hB0 (HH _ _ _ _ _ _ _ 1 (by omega) (by omega) (by omega) (by
      intro u u' h1 h2 h3 h4; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega) (by
      intro u h1 h2; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega))
    · exact hC.no hv' hY1 (HT _ _ _ _ _ _ _ _ (by omega) (by omega) (by
      intro u t hu ht hua htb; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega))
  obtain ⟨w, hw⟩ := hC.tB (mp (st 1 1 k)) (st_ne_id _ _ _ hk1)
  have := w.isLt
  by_cases hw0 : w.val = 0
  · exact hC.no (hX1 _ hT) hw (HT _ _ _ _ _ _ _ _ (by omega) (by omega) (by
      intro u t hu ht hua htb; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega))
  · by_cases hwt : w.val = k + 1
    · exact hC.no hv' hw (HT _ _ _ _ _ _ _ _ (by omega) (by omega) (by
      intro u t hu ht hua htb; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega))
    · exact hC.no hv hw (HT _ _ _ _ _ _ _ _ (by omega) (by omega) (by
      intro u t hu ht hua htb; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega))

lemma corner {A B : Set (Finset (Fin (k + 2) × Fin (k + 2)))} (hC : Cfg A B) (hk : 1 ≤ k) :
    gface (mp (st 0 0 0)) (cl (k + 1) : Fin (k + 2)) ∈ B ∨
      gface (mp (st 0 0 0)) (cl (k + 1) : Fin (k + 2)) ∈ A := by
  have hT : ((cl (k + 1) : Fin (k + 2)) : ℕ) = k + 1 := by rw [cl_val, min_self]
  have hZ : ((cl 0 : Fin (k + 2)) : ℕ) = 0 := by rw [cl_val]; omega
  obtain ⟨v, hv⟩ := hC.gA (mp (st 0 0 0)) (st_ne_id _ _ _ hk)
  obtain ⟨v', hv'⟩ := hC.gB (mp (st 0 0 0)) (st_ne_id _ _ _ hk)
  by_cases h : v.val = k + 1
  · right
    have : v = cl (k + 1) := Fin.ext (by rw [hT]; exact h)
    subst this; exact hv
  · by_cases h' : v'.val = k + 1
    · left
      have : v' = cl (k + 1) := Fin.ext (by rw [hT]; exact h')
      subst this; exact hv'
    · exfalso
      have := v.isLt
      have := v'.isLt

      obtain ⟨w, hw⟩ := hC.tB (mp (st 0 0 (k + 1))) (st_ne_id _ _ _ hk)
      have hw0 : w.val = 0 := by
        by_contra hne
        exact hC.no hv hw (HT _ _ _ _ _ _ _ _ (by omega) (by omega) (by
      intro u t hu ht hua htb; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega))
      obtain ⟨w', hw'⟩ := hC.tA (mp (st 0 0 (k + 1))) (st_ne_id _ _ _ hk)
      have hw0' : w'.val = 0 := by
        by_contra hne
        exact hC.no' hw' hv' (HT _ _ _ _ _ _ _ _ (by omega) (by omega) (by
      intro u t hu ht hua htb; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega))
      have : w' = w := Fin.ext (by omega)
      subst this

      obtain ⟨u, hu⟩ := hC.gA (mp (st 1 0 1)) (st_ne_id _ _ _ hk)
      have hut : u.val = k + 1 := by
        by_contra hne
        have := u.isLt
        exact hC.no hu hw (HT _ _ _ _ _ _ _ _ (by omega) (by omega) (by
      intro u t hu ht hua htb; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega))
      have hcomp : Compat (tface (mp (st 0 0 (k + 1))) w') (gface (mp (st 1 0 1)) (cl 0)) :=
        Compat.symm' (HT _ _ _ _ _ _ _ _ (by omega) (by omega) (by
      intro u t hu ht hua htb; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega))
      exact hC.no hw' hw hcomp.selfl

end base

section f2
variable {k : ℕ}

lemma tface_congr {w w' : Fin (k + 2) → Fin (k + 2)} {a : Fin (k + 2)}
    (h : ∀ u, u ≠ a → w u = w' u) : tface w a = tface w' a := by
  ext p
  rw [mem_tface, mem_tface]
  constructor
  · rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, by rw [h u hu]⟩
  · rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, by rw [h u hu]⟩

lemma swap_mem {m : ℕ} {S : Finset (Fin m × Fin m)} (hS : S ∈ orderedProduct (bdry m)) :
    S.image Prod.swap ∈ orderedProduct (bdry m) := by
  obtain ⟨hne, hch, hf, hs⟩ := hS
  refine ⟨hne.image _, ?_, ?_, ?_⟩
  · intro p hp q hq hpq
    rw [Finset.mem_coe, Finset.mem_image] at hp hq
    obtain ⟨p', hp', rfl⟩ := hp
    obtain ⟨q', hq', rfl⟩ := hq
    have hne' : p' ≠ q' := fun e => hpq (by rw [e])
    rcases hch (Finset.mem_coe.mpr hp') (Finset.mem_coe.mpr hq') hne' with h | h
    · left
      have h' := Prod.le_def.mp h
      exact Prod.le_def.mpr ⟨h'.2, h'.1⟩
    · right
      have h' := Prod.le_def.mp h
      exact Prod.le_def.mpr ⟨h'.2, h'.1⟩
  · rw [Finset.image_image]
    have e : (Prod.fst ∘ Prod.swap : Fin m × Fin m → Fin m) = Prod.snd := by
      funext p; rfl
    rw [e]; exact hs
  · rw [Finset.image_image]
    have e : (Prod.snd ∘ Prod.swap : Fin m × Fin m → Fin m) = Prod.fst := by
      funext p; rfl
    rw [e]; exact hf

lemma tface_eq_swap {m : ℕ} (w : Fin m → Fin m) (v : Fin m) :
    tface w v = (gface w v).image Prod.swap := by
  unfold tface gface face
  rw [Finset.image_image]
  rfl

lemma compat_swap {m : ℕ} {w w' : Fin m → Fin m} {v : Fin m}
    (h : Compat (gface w v) (gface w' v)) : Compat (tface w v) (tface w' v) := by
  obtain ⟨S, hS, h1, h2⟩ := h
  refine ⟨S.image Prod.swap, swap_mem hS, ?_, ?_⟩
  · rw [tface_eq_swap]; exact Finset.image_subset_image h1
  · rw [tface_eq_swap]; exact Finset.image_subset_image h2

theorem baseF2' {A B : Set (Finset (Fin (k + 2) × Fin (k + 2)))} (hC : Cfg A B) (hk : 3 ≤ k)
    (hR : tface (mp (st 0 0 (k + 1))) (cl 0 : Fin (k + 2)) ∈ B)
    (hY1 : tface (mp (st 0 1 (k + 1))) (cl 1 : Fin (k + 2)) ∉ B)
    (hA1 : gface (mp (st 0 1 1)) (cl (k + 1) : Fin (k + 2)) ∉ B)
    (hY2 : tface (mp (st 0 2 (k + 1))) (cl 2 : Fin (k + 2)) ∉ A) :
    gface (mp (st 2 (k + 1) (k + 1))) (cl 0 : Fin (k + 2)) ∉ A := by
  intro hf2
  have hk1 : 1 ≤ k := by omega
  have hT : ((cl (k + 1) : Fin (k + 2)) : ℕ) = k + 1 := by rw [cl_val, min_self]
  have hZ : ((cl 0 : Fin (k + 2)) : ℕ) = 0 := by rw [cl_val]; omega
  have h2v : ((cl 2 : Fin (k + 2)) : ℕ) = 2 := by rw [cl_val]; omega
  obtain ⟨w5, hw5⟩ := hC.tB (mp (st 1 2 k)) (st_ne_id _ _ _ hk1)
  have h5 : w5.val = 2 ∨ w5.val = k + 1 := by
    by_contra h
    have := w5.isLt
    exact hC.no hf2 hw5 (HT _ _ _ _ _ _ _ _ (by omega) (by omega) (by
      intro u t hu ht hua htb; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega))
  obtain ⟨v1, hv1⟩ := hC.gA (mp (st 0 1 1)) (st_ne_id _ _ _ hk1)
  obtain ⟨w6, hw6⟩ := hC.tB (mp (st 1 2 (k + 1))) (st_ne_id _ _ _ hk1)
  have h6 : w6.val = 2 ∨ w6.val = k + 1 := by
    by_contra h
    have := w6.isLt
    exact hC.no hf2 hw6 (HT _ _ _ _ _ _ _ _ (by omega) (by omega) (by
      intro u t hu ht hua htb; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega))
  have h1 : v1.val = 1 := by
    by_contra h
    have := v1.isLt
    by_cases h0 : v1.val = 0
    · exact hC.no hv1 hR (HT _ _ _ _ _ _ _ _ (by omega) (by omega) (by
      intro u t hu ht hua htb; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega))
    · by_cases ht : v1.val = k + 1
      · exact hC.no hv1 hw5 (HT _ _ _ _ _ _ _ _ (by omega) (by omega) (by
      intro u t hu ht hua htb; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega))
      · exact hC.no hv1 hw6 (HT _ _ _ _ _ _ _ _ (by omega) (by omega) (by
      intro u t hu ht hua htb; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega))
  obtain ⟨wG, hwG⟩ := hC.tB (mp (st 0 2 (k + 1))) (st_ne_id _ _ _ hk1)
  have hG0 : wG.val = 0 := by
    by_contra h
    by_cases hg1 : wG.val = 1
    · apply hY1
      have hw : wG = cl 1 := Fin.ext (by rw [cl_val]; omega)
      subst hw
      have e : tface (mp (st 0 1 (k + 1))) (cl 1 : Fin (k + 2)) =
          tface (mp (st 0 2 (k + 1))) (cl 1) := by
        apply tface_congr
        intro u hu
        have hu' := Fin.val_ne_of_ne hu
        simp only [cl_val] at hu'
        have := u.isLt
        apply Fin.ext
        simp only [mp_val, st]
        split_ifs <;> omega
      rw [e]; exact hwG
    · exact hC.no hv1 hwG (HT _ _ _ _ _ _ _ _ (by omega) (by omega) (by
      intro u t hu ht hua htb; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega))
  have hΛΛ : Compat (gface (mp (st 0 1 1)) v1) (gface (mp (st 0 1 1)) v1) :=
    selfH _ _ _ _ hk1 (by omega)
  obtain ⟨vM, hvM⟩ := hC.gA (mp (st 1 2 2)) (st_ne_id _ _ _ hk1)
  have hM : vM.val = 0 ∨ vM.val = k + 1 := by
    by_contra h
    have := vM.isLt
    exact hC.no hvM hwG (HT _ _ _ _ _ _ _ _ (by omega) (by omega) (by
      intro u t hu ht hua htb; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega))
  have hΘΘ : Compat (tface (mp (st 0 2 (k + 1))) wG) (tface (mp (st 0 2 (k + 1))) wG) := by
    have hc : Compat (gface (mp (st 1 2 2)) (cl 2 : Fin (k + 2)))
        (tface (mp (st 0 2 (k + 1))) wG) := (HT _ _ _ _ _ _ _ _ (by omega) (by omega) (by
      intro u t hu ht hua htb; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega))
    exact hc.symm'.selfl
  obtain ⟨wW, hwW⟩ := hC.tB (mp (st 2 2 (k + 1))) (st_ne_id _ _ _ hk1)
  have hW : wW.val = 0 ∨ wW.val = 1 := by
    by_contra h
    have := wW.isLt
    exact hC.no hv1 hwW (HT _ _ _ _ _ _ _ _ (by omega) (by omega) (by
      intro u t hu ht hua htb; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega))
  obtain ⟨vG, hvG⟩ := hC.tA (mp (st 0 2 (k + 1))) (st_ne_id _ _ _ hk1)
  have hvG0 : vG.val ≠ 0 := by
    intro h
    have : vG = wG := Fin.ext (by omega)
    subst this
    exact hC.no hvG hwG hΘΘ
  have hvG2 : vG.val ≠ 2 := by
    intro h
    have : vG = cl 2 := Fin.ext (by rw [h2v]; exact h)
    subst this
    exact hY2 hvG
  have hvGlt := vG.isLt
  obtain ⟨va, hva⟩ := hC.gB (mp (st 0 1 2)) (st_ne_id _ _ _ hk1)
  have hva0 : va.val ≠ 0 := by
    intro h
    have : va = cl 0 := Fin.ext (by rw [hZ]; exact h)
    subst this
    exact hC.no hf2 hva (HH _ _ _ _ _ _ _ 0 (by omega) (by omega) (by omega) (by
      intro u u' h1 h2 h3 h4; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega) (by
      intro u h1 h2; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega))
  have hvalt := va.isLt
  obtain ⟨vq, hvq⟩ := hC.gB (mp (st 0 1 1)) (st_ne_id _ _ _ hk1)
  have hvqt : vq.val ≠ k + 1 := by
    intro h
    have : vq = cl (k + 1) := Fin.ext (by rw [hT]; exact h)
    subst this
    exact hA1 hvq
  have hvq1 : vq.val ≠ 1 := by
    intro h
    have : vq = v1 := Fin.ext (by omega)
    subst this
    exact hC.no hv1 hvq hΛΛ
  have hvqlt := vq.isLt
  obtain ⟨vp, hvp⟩ := hC.tA (mp (st 1 2 (k + 1))) (st_ne_id _ _ _ hk1)
  have hvplt := vp.isLt
  rcases hM with hM | hM
  ·
    have hW1 : wW.val = 1 := by
      rcases hW with hW | hW
      · exact (hC.no hvM hwW (HT _ _ _ _ _ _ _ _ (by omega) (by omega) (by
      intro u t hu ht hua htb; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega))).elim
      · exact hW
    have hvG1 : vG.val ≠ 1 := by
      intro h
      have : vG = wW := Fin.ext (by omega)
      subst this
      exact hC.no hvG hwW (compat_swap (HH _ _ _ _ _ _ _ 1 (by omega) (by omega) (by omega) (by
      intro u u' h1 h2 h3 h4; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega) (by
      intro u h1 h2; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega)))
    have hvq0 : vq.val = 0 := by
      by_contra h
      exact hC.no' hvG hvq (HT _ _ _ _ _ _ _ _ (by omega) (by omega) (by
      intro u t hu ht hua htb; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega))
    by_cases hp1 : vp.val = 1
    · have : vp = wW := Fin.ext (by omega)
      subst this
      exact hC.no hvp hwW (compat_swap (HH _ _ _ _ _ _ _ 0 (by omega) (by omega) (by omega) (by
      intro u u' h1 h2 h3 h4; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega) (by
      intro u h1 h2; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega)))
    · exact hC.no' hvp hvq (HT _ _ _ _ _ _ _ _ (by omega) (by omega) (by
      intro u t hu ht hua htb; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega))
  ·
    have hvat : va.val ≠ k + 1 := by
      intro h
      have : va = vM := Fin.ext (by omega)
      subst this
      exact hC.no hvM hva (HH _ _ _ _ _ _ _ 3 (by omega) (by omega) (by omega) (by
      intro u u' h1 h2 h3 h4; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega) (by
      intro u h1 h2; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega))
    rcases hW with hW | hW
    · by_cases hq0 : vq.val = 0
      · have hp1 : vp.val = 1 := by
          by_contra h
          exact hC.no' hvp hvq (HT _ _ _ _ _ _ _ _ (by omega) (by omega) (by
      intro u t hu ht hua htb; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega))
        have hva1 : va.val = 1 := by
          by_contra h
          exact hC.no' hvp hva (HT _ _ _ _ _ _ _ _ (by omega) (by omega) (by
      intro u t hu ht hua htb; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega))
        exact hC.no' hvG hva (HT _ _ _ _ _ _ _ _ (by omega) (by omega) (by
      intro u t hu ht hua htb; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega))
      · have hvG1 : vG.val = 1 := by
          by_contra h
          exact hC.no' hvG hvq (HT _ _ _ _ _ _ _ _ (by omega) (by omega) (by
      intro u t hu ht hua htb; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega))
        have hp1 : vp.val = 1 := by
          by_contra h
          by_cases hp0 : vp.val = 0
          · have : vp = wW := Fin.ext (by omega)
            subst this
            exact hC.no hvp hwW (compat_swap (HH _ _ _ _ _ _ _ 0 (by omega) (by omega) (by omega) (by
      intro u u' h1 h2 h3 h4; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega) (by
      intro u h1 h2; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega)))
          · exact hC.no' hvp hvq (HT _ _ _ _ _ _ _ _ (by omega) (by omega) (by
      intro u t hu ht hua htb; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega))
        by_cases ha1 : va.val = 1
        · exact hC.no' hvG hva (HT _ _ _ _ _ _ _ _ (by omega) (by omega) (by
      intro u t hu ht hua htb; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega))
        · exact hC.no' hvp hva (HT _ _ _ _ _ _ _ _ (by omega) (by omega) (by
      intro u t hu ht hua htb; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega))
    · have hvG1 : vG.val ≠ 1 := by
        intro h
        have : vG = wW := Fin.ext (by omega)
        subst this
        exact hC.no hvG hwW (compat_swap (HH _ _ _ _ _ _ _ 1 (by omega) (by omega) (by omega) (by
      intro u u' h1 h2 h3 h4; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega) (by
      intro u h1 h2; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega)))
      exact hC.no' hvG hva (HT _ _ _ _ _ _ _ _ (by omega) (by omega) (by
      intro u t hu ht hua htb; simp only [st]; split_ifs <;> (try simp only [min_self]) <;> omega))

end f2

section final
variable {k : ℕ}

def T3 (X : Set (Finset (Fin (k + 2) × Fin (k + 2)))) (j : ℕ) : Prop :=
  tface (mp (st 0 j (k + 1))) (cl j) ∉ X ∧ gface (mp (st 0 1 j)) (cl (k + 1)) ∉ X ∧
    gface (mp (st j (k + 1) (k + 1))) (cl 0) ∉ X

lemma stepUp {A B : Set (Finset (Fin (k + 2) × Fin (k + 2)))} (hC : Cfg A B) (c : ℕ)
    (hk : 1 ≤ k) (hc1 : 1 ≤ c) (hc : c + 2 ≤ k) (h0 : T3 A c) (h1 : T3 B (c + 1)) :
    T3 A (c + 2) :=
  ⟨Ystep hC.swap (c + 1) hk (by omega) (by omega) h1.1 h1.2.1 h1.2.2,
    Astep hC.swap c hk hc h1.1 h0.2.1,
    Fstep hC.swap c hk hc1 hc h1.1 h0.2.2⟩

theorem normalized {A B : Set (Finset (Fin (k + 2) × Fin (k + 2)))} (hC : Cfg A B) (m : ℕ)
    (hkm : k = 2 * m + 3) (hB0 : gface (mp (st 0 0 0)) (cl (k + 1)) ∈ B) : False := by
  have hk3 : 3 ≤ k := by omega
  have hR := baseR hC (by omega) hB0
  have hX1 := baseX1 hC (by omega) hR
  have hY1 := baseY1 hC hk3 hB0 hX1
  have hA1 := baseA1 hC (by omega) hX1
  have hF1 := baseF1 hC (by omega) hB0
  have hY2 : tface (mp (st 0 2 (k + 1))) (cl 2 : Fin (k + 2)) ∉ A :=
    Ystep hC.swap 1 (by omega) (by omega) (by omega) hY1 hA1 hF1
  have hF2 := baseF2' hC hk3 hR hY1 hA1 hY2
  have hA0 : gface (mp (st 0 1 0)) (cl (k + 1) : Fin (k + 2)) ∉ A := by
    intro h
    have e : (mp (st 0 1 0) : Fin (k + 2) → Fin (k + 2)) = mp (st 0 0 0) := by
      funext u
      apply Fin.ext
      simp only [mp_val, st]
      split_ifs <;> rfl
    rw [e] at h
    exact hC.no h hB0 (selfH _ _ _ _ (by omega) (by omega))
  have G : ∀ j, 1 ≤ j → j ≤ k → (j % 2 = 1 → T3 B j) ∧ (j % 2 = 0 → T3 A j) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj1 hjk
      by_cases h1 : j = 1
      · subst h1
        exact ⟨fun _ => ⟨hY1, hA1, hF1⟩, fun h => by omega⟩
      · by_cases h2 : j = 2
        · subst h2
          refine ⟨fun h => by omega, fun _ => ⟨?_, ?_, hF2⟩⟩
          · exact Ystep hC.swap 1 (by omega) (by omega) (by omega) hY1 hA1 hF1
          · exact Astep hC.swap 0 (by omega) (by omega) hY1 hA0
        · obtain ⟨c, rfl⟩ : ∃ c, j = c + 2 := ⟨j - 2, by omega⟩
          have i0 := ih c (by omega) (by omega) (by omega)
          have i1 := ih (c + 1) (by omega) (by omega) (by omega)
          constructor
          · intro hp
            exact stepUp hC.swap c (by omega) (by omega) hjk (i0.1 (by omega)) (i1.2 (by omega))
          · intro hp
            exact stepUp hC c (by omega) (by omega) hjk (i0.2 (by omega)) (i1.1 (by omega))
  apply Stage2 hC m hkm
  · intro i hi v hv1 hv2
    exact L1 hC.swap (2 * i + 1) (by omega) (by omega)
      ((G (2 * i + 1) (by omega) hi).1 (by omega)).1 v hv1 hv2
  · intro i hi
    exact ((G (2 * i + 2) (by omega) (by omega)).2 (by omega)).2.2
  · intro i hi
    exact ((G (2 * i + 2) (by omega) (by omega)).2 (by omega)).2.1
  · exact hX1
  · intro v hv
    exact Top hC (k - 1) hk3 (by omega)
      ((G (k - 1) (by omega) (by omega)).2 (by omega)).2.2
      ((G k (by omega) le_rfl).1 (by omega)).1 v hv

theorem core_final (k : ℕ) (hk : 3 ≤ k) (hodd : Odd k) :
    ¬ ∃ P Q : Set (Finset (Fin (k + 2) × Fin (k + 2))),
      (∀ w : Fin (k + 2) → Fin (k + 2), w ≠ id →
        (∃ v, gface w v ∈ P) ∧ (∃ v, gface w v ∈ Q) ∧
        (∃ v, tface w v ∈ P) ∧ (∃ v, tface w v ∈ Q)) ∧
      (∀ s ∈ P, ∀ t ∈ Q, ∀ S ∈ orderedProduct (bdry (k + 2)), s ⊆ S → t ⊆ S → False) := by
  rintro ⟨P, Q, hS, hI⟩
  obtain ⟨m', hm'⟩ := hodd
  have hC : Cfg P Q :=
    ⟨fun w hw => (hS w hw).1, fun w hw => (hS w hw).2.1, fun w hw => (hS w hw).2.2.1,
      fun w hw => (hS w hw).2.2.2, fun s hs t ht hst => by
        obtain ⟨S, hSp, h1, h2⟩ := hst
        exact hI s hs t ht S hSp h1 h2⟩
  rcases corner hC (by omega) with h | h
  · exact normalized hC (m' - 1) (by omega) h
  · exact normalized hC.swap (m' - 1) (by omega) h

theorem main_final :
    ∀ n : ℕ, 3 ≤ n → Odd n →
      ¬ ∃ D₁ D₂ : Set (Finset (Fin (n + 2) × Fin (n + 2))),
        IsDomain (bdry (n + 2)) D₁ ∧ IsDomain (bdry (n + 2)) D₂ ∧
          ∀ S ∈ orderedProduct (bdry (n + 2)), S ∈ D₁ ∨ S ∈ D₂ := by
  rintro n hn hodd ⟨D₁, D₂, h₁, h₂, hcov⟩
  exact core_final n hn hodd (reduction n D₁ D₂ h₁ h₂ hcov)

end final

end SCred

theorem OMA.solution : type_of% @OMA.S_is_the_strict_simplicial_complexity_of_every_odd_dimensional_p_0106.main := by
  exact SCred.main_final
