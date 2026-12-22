import OMAStatements.S_mo_232311
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace OMA.S_mo_232311

open Finset

def flip {n : ℕ} (i : Fin n) (x : Vertex n) : Vertex n := fun k => if k = i then !x k else x k

def par {n : ℕ} (x : Vertex n) : ZMod 2 := ∑ k, if x k then 1 else 0

lemma flip_self {n : ℕ} (i : Fin n) (x : Vertex n) : flip i x i = !x i := by simp [flip]
lemma flip_ne {n : ℕ} {i k : Fin n} (x : Vertex n) (h : k ≠ i) : flip i x k = x k := by simp [flip, h]
lemma flip_flip {n : ℕ} (i : Fin n) (x : Vertex n) : flip i (flip i x) = x := by
  funext k; by_cases h : k = i <;> simp [flip, h]
lemma flip_ne_self {n : ℕ} (i : Fin n) (x : Vertex n) : flip i x ≠ x := by
  intro h; have := congrFun h i; simp [flip] at this
lemma flip_comm {n : ℕ} (i j : Fin n) (x : Vertex n) : flip i (flip j x) = flip j (flip i x) := by
  funext k; by_cases h : k = i <;> by_cases h' : k = j
  · subst h; subst h'; rfl
  · subst h; simp [flip, h']
  · subst h'; simp [flip, h]
  · simp [flip, h, h']

lemma zmod2_aux (b : Bool) : ((if (!b) = true then 1 else 0 : ZMod 2)) = (if b = true then 1 else 0) + 1 := by
  cases b <;> decide

lemma par_flip {n : ℕ} (i : Fin n) (x : Vertex n) : par (flip i x) = par x + 1 := by
  unfold par
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  rw [flip_self, zmod2_aux]
  have : ∑ k ∈ univ.erase i, (if flip i x k = true then (1 : ZMod 2) else 0)
      = ∑ k ∈ univ.erase i, (if x k = true then (1 : ZMod 2) else 0) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [flip_ne x (Finset.ne_of_mem_erase hk)]
  rw [this, add_right_comm]

lemma zmod2_ne {a b : ZMod 2} (h : a ≠ b) : a = b + 1 := by
  revert a b; decide

lemma zmod2_add_one_ne (a : ZMod 2) : a + 1 ≠ a := by revert a; decide
lemma zmod2_add_one_add_one (a : ZMod 2) : a + 1 + 1 = a := by revert a; decide

lemma mem_denote {n : ℕ} (t : Term n) (y : Vertex n) :
    y ∈ Term.denote t ↔ ∀ k, t k = none ∨ t k = some (y k) := by
  simp [Term.denote]

lemma mem_dnf_denote {n : ℕ} (d : DNF n) (y : Vertex n) :
    y ∈ DNF.denote d ↔ ∃ t ∈ d, y ∈ Term.denote t := by
  simp [DNF.denote]

lemma dnf_denote_union {n : ℕ} (d e : DNF n) :
    DNF.denote (d ∪ e) = DNF.denote d ∪ DNF.denote e := by
  ext y; simp only [mem_dnf_denote, Finset.mem_union]
  constructor
  · rintro ⟨t, ht | ht, hy⟩
    · exact Or.inl ⟨t, ht, hy⟩
    · exact Or.inr ⟨t, ht, hy⟩
  · rintro (⟨t, ht, hy⟩ | ⟨t, ht, hy⟩)
    · exact ⟨t, Or.inl ht, hy⟩
    · exact ⟨t, Or.inr ht, hy⟩

lemma dnf_denote_empty {n : ℕ} : DNF.denote (∅ : DNF n) = ∅ := by
  ext y; simp [mem_dnf_denote]

lemma dnf_denote_single {n : ℕ} (t : Term n) : DNF.denote ({t} : DNF n) = Term.denote t := by
  ext y; simp [mem_dnf_denote]

lemma agree {n : ℕ} {t : Term n} {y z : Vertex n} (hy : y ∈ Term.denote t) (hz : z ∈ Term.denote t)
    {k : Fin n} (hk : t k ≠ none) : y k = z k := by
  rw [mem_denote] at hy hz
  rcases hy k with h | h
  · exact absurd h hk
  rcases hz k with h' | h'
  · exact absurd h' hk
  rw [h] at h'; exact Option.some_injective _ h'

lemma flip_mem {n : ℕ} {t : Term n} {y : Vertex n} (hy : y ∈ Term.denote t) {k : Fin n}
    (hk : t k = none) : flip k y ∈ Term.denote t := by
  rw [mem_denote] at hy ⊢
  intro j
  by_cases h : j = k
  · subst h; exact Or.inl hk
  · rw [flip_ne y h]; exact hy j

lemma witness {n : ℕ} (t : Term n) : ∃ x, x ∈ Term.denote t := by
  refine ⟨fun k => (t k).getD false, ?_⟩
  rw [mem_denote]; intro k
  cases t k <;> simp

lemma two_points {n : ℕ} {t : Term n} {i : Fin n} (hfree : ∀ k, t k = none → k = i)
    {y z : Vertex n} (hy : y ∈ Term.denote t) (hz : z ∈ Term.denote t) : z = y ∨ z = flip i y := by
  by_cases hi : z i = y i
  · left; funext k
    by_cases hk : k = i
    · subst hk; exact hi
    · exact agree hz hy (fun h => hk (hfree k h))
  · right; funext k
    by_cases hk : k = i
    · subst hk; rw [flip_self]; cases h1 : z k <;> cases h2 : y k <;> simp_all
    · rw [flip_ne y hk]; exact agree hz hy (fun h => hk (hfree k h))

def Cov {n : ℕ} (X : Finset (Vertex n)) (k : ℕ) : Prop := ∃ d : DNF n, DNF.denote d = X ∧ d.card ≤ k

lemma cov_union {n : ℕ} {X Y : Finset (Vertex n)} {k l : ℕ} (hX : Cov X k) (hY : Cov Y l) :
    Cov (X ∪ Y) (k + l) := by
  obtain ⟨d, hd, hdk⟩ := hX
  obtain ⟨e, he, hel⟩ := hY
  exact ⟨d ∪ e, by rw [dnf_denote_union, hd, he], (Finset.card_union_le _ _).trans (by omega)⟩

lemma cov_mono {n : ℕ} {X : Finset (Vertex n)} {k l : ℕ} (hX : Cov X k) (h : k ≤ l) : Cov X l := by
  obtain ⟨d, hd, hdk⟩ := hX; exact ⟨d, hd, hdk.trans h⟩

lemma cov_empty {n : ℕ} : Cov (∅ : Finset (Vertex n)) 0 := ⟨∅, dnf_denote_empty, by simp⟩

def pt {n : ℕ} (x : Vertex n) : Term n := fun k => some (x k)
def edge {n : ℕ} (x : Vertex n) (i : Fin n) : Term n := fun k => if k = i then none else some (x k)

lemma denote_pt {n : ℕ} (x : Vertex n) : Term.denote (pt x) = {x} := by
  ext y; rw [mem_denote, Finset.mem_singleton]
  constructor
  · intro h; funext k; rcases h k with h | h
    · simp [pt] at h
    · simp [pt] at h; exact h.symm
  · rintro rfl k; right; rfl

lemma edge_free {n : ℕ} (x : Vertex n) (i : Fin n) : ∀ k, edge x i k = none → k = i := by
  intro k hk; by_contra h; simp [edge, h] at hk

lemma mem_edge_self {n : ℕ} (x : Vertex n) (i : Fin n) : x ∈ Term.denote (edge x i) := by
  rw [mem_denote]; intro k; by_cases h : k = i <;> simp [edge, h]

lemma denote_edge {n : ℕ} (x : Vertex n) (i : Fin n) : Term.denote (edge x i) = {x, flip i x} := by
  ext y; rw [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hy; exact two_points (edge_free x i) (mem_edge_self x i) hy
  · rintro (rfl | rfl)
    · exact mem_edge_self _ _
    · exact flip_mem (mem_edge_self x i) (by simp [edge])

lemma cov_pair {n : ℕ} (s : Finset (Vertex n)) (x : Vertex n) (i : Fin n) :
    Cov (s ∩ {x, flip i x}) 1 := by
  have hne : x ≠ flip i x := (flip_ne_self i x).symm
  by_cases h1 : x ∈ s <;> by_cases h2 : flip i x ∈ s
  · refine ⟨{edge x i}, ?_, by simp⟩
    rw [dnf_denote_single, denote_edge]; ext y; simp; rintro (rfl | rfl) <;> assumption
  · refine ⟨{pt x}, ?_, by simp⟩
    rw [dnf_denote_single, denote_pt]; ext y; simp; constructor
    · rintro rfl; exact ⟨h1, Or.inl rfl⟩
    · rintro ⟨hy, rfl | rfl⟩
      · rfl
      · exact absurd hy h2
  · refine ⟨{pt (flip i x)}, ?_, by simp⟩
    rw [dnf_denote_single, denote_pt]; ext y; simp; constructor
    · rintro rfl; exact ⟨h2, Or.inr rfl⟩
    · rintro ⟨hy, rfl | rfl⟩
      · exact absurd hy h1
      · rfl
  · refine ⟨∅, ?_, by simp⟩
    rw [dnf_denote_empty]; ext y; simp; intro hy
    exact ⟨fun h => h1 (h ▸ hy), fun h => h2 (h ▸ hy)⟩

def freeC {n : ℕ} (t : Term n) : Finset (Fin n) := univ.filter fun k => t k = none

lemma mem_freeC {n : ℕ} (t : Term n) (k : Fin n) : k ∈ freeC t ↔ t k = none := by simp [freeC]

lemma mem_upd {n : ℕ} {t : Term n} {i : Fin n} (hi : t i = none) (b : Bool) (y : Vertex n) :
    y ∈ Term.denote (Function.update t i (some b)) ↔ y ∈ Term.denote t ∧ y i = b := by
  rw [mem_denote, mem_denote]
  constructor
  · intro h
    refine ⟨fun k => ?_, ?_⟩
    · by_cases hk : k = i
      · subst hk; left; exact hi
      · have := h k; rwa [Function.update_of_ne hk] at this
    · have := h i; simp at this; exact this.symm
  · rintro ⟨h, rfl⟩ k
    by_cases hk : k = i
    · subst hk; right; simp
    · rw [Function.update_of_ne hk]; exact h k

lemma freeC_upd {n : ℕ} (t : Term n) (i : Fin n) (b : Bool) :
    freeC (Function.update t i (some b)) = (freeC t).erase i := by
  ext k; rw [mem_freeC, Finset.mem_erase, mem_freeC]
  by_cases hk : k = i
  · subst hk; simp
  · rw [Function.update_of_ne hk]; simp [hk]

lemma card_freeC_upd {n : ℕ} {t : Term n} {i : Fin n} (hi : t i = none) (b : Bool) :
    (freeC (Function.update t i (some b))).card + 1 = (freeC t).card := by
  rw [freeC_upd, Finset.card_erase_add_one ((mem_freeC _ _).2 hi)]

lemma denote_split {n : ℕ} {t : Term n} {i : Fin n} (hi : t i = none) (s : Finset (Vertex n)) :
    s ∩ Term.denote t = s ∩ Term.denote (Function.update t i (some false)) ∪
      s ∩ Term.denote (Function.update t i (some true)) := by
  ext y; simp only [Finset.mem_union, Finset.mem_inter, mem_upd hi]
  cases y i <;> simp

lemma cov_G : ∀ m : ℕ, ∀ {n : ℕ} (t : Term n), (freeC t).card = m + 1 →
    ∀ s : Finset (Vertex n), Cov (s ∩ Term.denote t) (2 ^ m) := by
  intro m
  induction m with
  | zero =>
    intro n t ht s
    obtain ⟨i, hi⟩ := Finset.card_eq_one.1 ht
    have hfree : ∀ k, t k = none → k = i := by
      intro k hk; have : k ∈ freeC t := (mem_freeC _ _).2 hk
      rw [hi] at this; simpa using this
    have hti : t i = none := (mem_freeC _ _).1 (by rw [hi]; simp)
    obtain ⟨x, hx⟩ := witness t
    have : Term.denote t = {x, flip i x} := by
      ext y; rw [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hy; exact two_points hfree hx hy
      · rintro (rfl | rfl)
        · exact hx
        · exact flip_mem hx hti
    rw [this]; exact cov_pair s x i
  | succ m ih =>
    intro n t ht s
    obtain ⟨i, hi⟩ : ∃ i, i ∈ freeC t := Finset.card_pos.1 (by omega)
    rw [mem_freeC] at hi
    rw [denote_split hi, pow_succ, mul_two]
    exact cov_union (ih _ (by have := card_freeC_upd hi false; omega) s)
      (ih _ (by have := card_freeC_upd hi true; omega) s)

lemma cov_congr {n : ℕ} {X Y : Finset (Vertex n)} {k : ℕ} (h : X = Y) (hY : Cov Y k) : Cov X k := h ▸ hY

lemma bool_aux {a b y : Bool} (h : a ≠ b) (hy : y ≠ a) : y = b := by
  cases a <;> cases b <;> cases y <;> simp_all

lemma cov_A : ∀ m : ℕ, ∀ {n : ℕ} (t : Term n), (freeC t).card = m + 1 →
    ∀ (s : Finset (Vertex n)) (a b : Vertex n), a ∈ Term.denote t → b ∈ Term.denote t →
      par a ≠ par b → Cov ((s \ {a, b}) ∩ Term.denote t) (2 ^ m - 1) := by
  intro m
  induction m with
  | zero =>
    intro n t ht s a b ha hb hab
    obtain ⟨i, hi⟩ := Finset.card_eq_one.1 ht
    have hfree : ∀ k, t k = none → k = i := by
      intro k hk; have : k ∈ freeC t := (mem_freeC _ _).2 hk
      rw [hi] at this; simpa using this
    refine cov_congr ?_ cov_empty
    ext y; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
      Finset.notMem_empty, iff_false]
    rintro ⟨⟨_, hyab⟩, hy⟩
    have hya := fun h => hyab (Or.inl h)
    have hyb := fun h => hyab (Or.inr h)
    rcases two_points hfree ha hy with h | h
    · exact hya h
    · rcases two_points hfree ha hb with h' | h'
      · exact hab (by rw [h'])
      · exact hyb (h.trans h'.symm)
  | succ m ih =>
    intro n t ht s a b ha hb hab
    have hne : a ≠ b := fun h => hab (by rw [h])
    obtain ⟨i, hi⟩ : ∃ i, a i ≠ b i := by
      by_contra h; push Not at h; exact hne (funext h)
    have hti : t i = none := by
      by_contra h; exact hi (agree ha hb h)
    obtain ⟨j, hj, hji⟩ : ∃ j, j ∈ freeC t ∧ j ≠ i := by
      have : ((freeC t).erase i).card = m + 1 := by
        rw [Finset.card_erase_of_mem ((mem_freeC _ _).2 hti)]; omega
      obtain ⟨j, hj⟩ := Finset.card_pos.1 (by omega : 0 < ((freeC t).erase i).card)
      exact ⟨j, Finset.mem_of_mem_erase hj, Finset.ne_of_mem_erase hj⟩
    rw [mem_freeC] at hj
    set c := flip j a with hc
    set c' := flip i c with hc'
    have hcd : c ∈ Term.denote t := flip_mem ha hj
    have hc'd : c' ∈ Term.denote t := flip_mem hcd hti
    have hci : c i = a i := flip_ne a (Ne.symm hji)
    have hc'i : c' i = b i := by
      rw [hc', flip_self, hci]; cases h1 : a i <;> cases h2 : b i <;> simp_all
    have hpc : par c ≠ par a := by rw [hc, par_flip]; exact zmod2_add_one_ne _
    have hpc' : par c' ≠ par b := by
      rw [hc', par_flip, hc, par_flip, zmod2_add_one_add_one, zmod2_ne hab]
      exact zmod2_add_one_ne _
    have h1 := ih (Function.update t i (some (a i))) (by have := card_freeC_upd hti (a i); omega)
      s a c ((mem_upd hti _ _).2 ⟨ha, rfl⟩) ((mem_upd hti _ _).2 ⟨hcd, hci⟩) hpc.symm
    have h2 := ih (Function.update t i (some (b i))) (by have := card_freeC_upd hti (b i); omega)
      s b c' ((mem_upd hti _ _).2 ⟨hb, rfl⟩) ((mem_upd hti _ _).2 ⟨hc'd, hc'i⟩) hpc'.symm
    have h3 := cov_pair s c i
    have hcount : 2 ^ m - 1 + (2 ^ m - 1) + 1 ≤ 2 ^ (m + 1) - 1 := by
      have := Nat.one_le_two_pow (n := m); rw [pow_succ]; omega
    refine cov_mono (cov_congr ?_ (cov_union (cov_union h1 h2) h3)) hcount
    have hcb : c ≠ b := fun h => hi (by rw [← h, hci])
    have hc'a : c' ≠ a := fun h => hi (by rw [← h, hc'i])
    have hca : c ≠ a := flip_ne_self j a
    have hc'b : c' ≠ b := fun h => hpc' (by rw [h])
    ext y
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_insert,
      Finset.mem_singleton, mem_upd hti]
    constructor
    · rintro ⟨⟨hys, hyab⟩, hyd⟩
      have hya := fun h => hyab (Or.inl h)
      have hyb := fun h => hyab (Or.inr h)
      by_cases hyc : y = c
      · right; exact ⟨hys, Or.inl hyc⟩
      by_cases hyc' : y = c'
      · right; exact ⟨hys, Or.inr hyc'⟩
      by_cases hyi : y i = a i
      · left; left; exact ⟨⟨hys, fun h => h.elim hya hyc⟩, hyd, hyi⟩
      · left; right; exact ⟨⟨hys, fun h => h.elim hyb hyc'⟩, hyd, bool_aux hi hyi⟩
    · rintro ((⟨⟨hys, hy1⟩, hyd, hyi⟩ | ⟨⟨hys, hy1⟩, hyd, hyi⟩) | ⟨hys, rfl | rfl⟩)
      · refine ⟨⟨hys, fun h => h.elim (fun h' => hy1 (Or.inl h')) ?_⟩, hyd⟩
        rintro rfl; exact hi hyi.symm
      · refine ⟨⟨hys, fun h => h.elim ?_ (fun h' => hy1 (Or.inl h'))⟩, hyd⟩
        rintro rfl; exact hi hyi
      · exact ⟨⟨hys, fun h => h.elim hca hcb⟩, hcd⟩
      · exact ⟨⟨hys, fun h => h.elim hc'a hc'b⟩, hc'd⟩

lemma denote_split' {n : ℕ} {t : Term n} {i : Fin n} (hi : t i = none) (s : Finset (Vertex n))
    (b : Bool) :
    s ∩ Term.denote t = s ∩ Term.denote (Function.update t i (some b)) ∪
      s ∩ Term.denote (Function.update t i (some (!b))) := by
  ext y; simp only [Finset.mem_union, Finset.mem_inter, mem_upd hi]
  cases b <;> cases y i <;> simp

lemma face_eq {n : ℕ} {t : Term n} {i j : Fin n} (hij : i ≠ j)
    (hfree : ∀ k, t k = none → k = i ∨ k = j) {x y : Vertex n} (hx : x ∈ Term.denote t)
    (hy : y ∈ Term.denote t) :
    y = x ∨ y = flip i x ∨ y = flip j x ∨ y = flip i (flip j x) := by
  have hag : ∀ k, k ≠ i → k ≠ j → y k = x k := fun k h1 h2 =>
    agree hy hx (fun h => (hfree k h).elim h1 h2)
  have bnot : ∀ {u v : Bool}, u ≠ v → u = !v := by decide
  by_cases hi : y i = x i <;> by_cases hj : y j = x j
  · left; funext k
    by_cases h1 : k = i
    · subst h1; exact hi
    by_cases h2 : k = j
    · subst h2; exact hj
    exact hag k h1 h2
  · right; right; left; funext k
    by_cases h2 : k = j
    · subst h2; rw [flip_self]; exact bnot hj
    rw [flip_ne _ h2]
    by_cases h1 : k = i
    · subst h1; exact hi
    exact hag k h1 h2
  · right; left; funext k
    by_cases h1 : k = i
    · subst h1; rw [flip_self]; exact bnot hi
    rw [flip_ne _ h1]
    by_cases h2 : k = j
    · subst h2; exact hj
    exact hag k h1 h2
  · right; right; right; funext k
    by_cases h1 : k = i
    · subst h1; rw [flip_self, flip_ne _ hij]; exact bnot hi
    rw [flip_ne _ h1]
    by_cases h2 : k = j
    · subst h2; rw [flip_self]; exact bnot hj
    rw [flip_ne _ h2]
    exact hag k h1 h2

lemma cov_F : ∀ m : ℕ, ∀ {n : ℕ} (t : Term n), (freeC t).card = m + 2 →
    ∀ (s : Finset (Vertex n)) (x : Vertex n) (i j : Fin n), i ≠ j → t i = none → t j = none →
      x ∈ Term.denote t → x ∈ s → flip i x ∈ s → flip j x ∈ s → flip i (flip j x) ∈ s →
      Cov (s ∩ Term.denote t) (2 ^ (m + 1) - 1) := by
  intro m
  induction m with
  | zero =>
    intro n t ht s x i j hij hti htj hx h1 h2 h3 h4
    have hsub : ({i, j} : Finset (Fin n)) ⊆ freeC t := by
      intro k hk; simp at hk; rcases hk with rfl | rfl <;> simpa [mem_freeC]
    have heq : ({i, j} : Finset (Fin n)) = freeC t :=
      Finset.eq_of_subset_of_card_le hsub (by rw [ht, Finset.card_pair hij])
    have hfree : ∀ k, t k = none → k = i ∨ k = j := by
      intro k hk; have : k ∈ freeC t := (mem_freeC _ _).2 hk
      rw [← heq] at this; simpa using this
    refine ⟨{t}, ?_, by simp⟩
    rw [dnf_denote_single]
    ext y; simp only [Finset.mem_inter, iff_and_self]
    intro hy
    rcases face_eq hij hfree hx hy with rfl | rfl | rfl | rfl <;> assumption
  | succ m ih =>
    intro n t ht s x i j hij hti htj hx h1 h2 h3 h4
    obtain ⟨k, hk, hki, hkj⟩ : ∃ k, k ∈ freeC t ∧ k ≠ i ∧ k ≠ j := by
      have : (((freeC t).erase i).erase j).card = m + 1 := by
        rw [Finset.card_erase_of_mem, Finset.card_erase_of_mem ((mem_freeC _ _).2 hti)]
        · omega
        · rw [Finset.mem_erase]; exact ⟨Ne.symm hij, (mem_freeC _ _).2 htj⟩
      obtain ⟨k, hk⟩ := Finset.card_pos.1 (by omega : 0 < (((freeC t).erase i).erase j).card)
      rw [Finset.mem_erase, Finset.mem_erase] at hk
      exact ⟨k, hk.2.2, hk.2.1, hk.1⟩
    rw [mem_freeC] at hk
    rw [denote_split' hk s (x k)]
    have hA := ih (Function.update t k (some (x k)))
      (by have := card_freeC_upd hk (x k); omega) s x i j hij
      (by rw [Function.update_of_ne (Ne.symm hki)]; exact hti)
      (by rw [Function.update_of_ne (Ne.symm hkj)]; exact htj)
      ((mem_upd hk _ _).2 ⟨hx, rfl⟩) h1 h2 h3 h4
    have hB := cov_G (m + 1) (Function.update t k (some (!x k)))
      (by have := card_freeC_upd hk (!x k); omega) s
    refine cov_mono (cov_union hA hB) ?_
    have := Nat.one_le_two_pow (n := m + 1)
    rw [pow_succ 2 (m + 1)]; omega

lemma lit_add_free {n : ℕ} (t : Term n) : Term.literals t + (freeC t).card = n := by
  unfold Term.literals freeC
  classical
  rw [add_comm]
  convert Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun i => t i = none)
  simp

def top (n : ℕ) : Term n := fun _ => none

lemma denote_top (n : ℕ) : Term.denote (top n) = univ := by
  ext y; simp [mem_denote, top]

lemma freeC_top (n : ℕ) : (freeC (top n)).card = n := by
  simp [freeC, top]

def NoFace {n : ℕ} (s : Finset (Vertex n)) : Prop :=
  ∀ x i j, i ≠ j → x ∈ s → flip i x ∈ s → flip j x ∈ s → flip i (flip j x) ∈ s → False

def cls (n : ℕ) (c : ZMod 2) : Finset (Vertex n) := univ.filter fun x => par x = c

def W {n : ℕ} (s : Finset (Vertex n)) (c : ZMod 2) : Finset (Vertex n) :=
  (cls n c).filter fun x => ∃ k, flip k x ∈ s

lemma mem_cls {n : ℕ} (c : ZMod 2) (x : Vertex n) : x ∈ cls n c ↔ par x = c := by simp [cls]

lemma term_le_one {n : ℕ} {s : Finset (Vertex n)} (hnf : NoFace s) {t : Term n}
    (hts : Term.denote t ⊆ s) : ∀ i j, t i = none → t j = none → i = j := by
  intro i j hi hj
  by_contra hij
  obtain ⟨x, hx⟩ := witness t
  exact hnf x i j hij (hts hx) (hts (flip_mem hx hi)) (hts (flip_mem hx hj))
    (hts (flip_mem (flip_mem hx hj) hi))

lemma term_inj {n : ℕ} {t : Term n} (h1 : ∀ i j, t i = none → t j = none → i = j)
    {x y : Vertex n} (hx : x ∈ Term.denote t) (hy : y ∈ Term.denote t) (hp : par x = par y) :
    x = y := by
  by_contra hne
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
    by_contra h; push Not at h; exact hne (funext h)
  have hti : t i = none := by by_contra h; exact hi (agree hx hy h)
  rcases two_points (fun k hk => h1 k i hk hti) hx hy with h | h
  · exact hne h.symm
  · rw [h, par_flip] at hp; exact zmod2_add_one_ne _ hp.symm

lemma LB {n : ℕ} {s : Finset (Vertex n)} {c : ZMod 2} (hcls : ∀ x, par x = c → x ∈ s)
    (hnf : NoFace s) (d : DNF n) (hd : DNF.denote d = s) :
    (cls n c).card ≤ d.card ∧ n * (cls n c).card ≤ DNF.literals d + (W s c).card := by
  classical
  have hsub : ∀ t ∈ d, Term.denote t ⊆ s := by
    intro t ht y hy; rw [← hd, mem_dnf_denote]; exact ⟨t, ht, hy⟩
  have hex : ∀ x : Vertex n, ∃ t : Term n, x ∈ cls n c → t ∈ d ∧ x ∈ Term.denote t := by
    intro x
    by_cases hx : x ∈ cls n c
    · have : x ∈ DNF.denote d := by rw [hd]; exact hcls x ((mem_cls _ _).1 hx)
      obtain ⟨t, ht, hxt⟩ := (mem_dnf_denote _ _).1 this
      exact ⟨t, fun _ => ⟨ht, hxt⟩⟩
    · exact ⟨top n, fun h => absurd h hx⟩
  choose f hf using hex
  have hinj : Set.InjOn f (cls n c : Set (Vertex n)) := by
    intro x hx y hy hxy
    have hx' := hf x hx; have hy' := hf y hy
    rw [hxy] at hx'
    exact term_inj (term_le_one hnf (hsub _ hy'.1)) hx'.2 hy'.2
      (by rw [(mem_cls _ _).1 hx, (mem_cls _ _).1 hy])
  refine ⟨Finset.card_le_card_of_injOn f (fun x hx => (hf x hx).1) hinj, ?_⟩
  have h1 : ∑ x ∈ cls n c, Term.literals (f x) ≤ DNF.literals d := by
    unfold DNF.literals
    rw [← Finset.sum_image hinj]
    apply Finset.sum_le_sum_of_subset
    intro t ht; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ht; exact (hf x hx).1
  have h2 : (W s c).card = ∑ x ∈ cls n c, if (∃ k, flip k x ∈ s) then 1 else 0 := by
    unfold W; rw [Finset.card_filter]
  have h3 : ∀ x ∈ cls n c, n ≤ Term.literals (f x) + if (∃ k, flip k x ∈ s) then 1 else 0 := by
    intro x hx
    have hlf := lit_add_free (f x)
    obtain ⟨htd, hxt⟩ := hf x hx
    by_cases h0 : (freeC (f x)).card = 0
    · omega
    · obtain ⟨k, hk⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero h0)
      rw [mem_freeC] at hk
      have hP : ∃ k, flip k x ∈ s := ⟨k, hsub _ htd (flip_mem hxt hk)⟩
      rw [if_pos hP]
      have : (freeC (f x)).card ≤ 1 := by
        apply Finset.card_le_one.2
        intro a ha b hb
        exact term_le_one hnf (hsub _ htd) a b ((mem_freeC _ _).1 ha) ((mem_freeC _ _).1 hb)
      omega
  calc n * (cls n c).card = ∑ x ∈ cls n c, n := by rw [Finset.sum_const_nat (fun _ _ => rfl), mul_comm]
    _ ≤ ∑ x ∈ cls n c, (Term.literals (f x) + if (∃ k, flip k x ∈ s) then 1 else 0) :=
        Finset.sum_le_sum h3
    _ = ∑ x ∈ cls n c, Term.literals (f x) + (W s c).card := by rw [Finset.sum_add_distrib, h2]
    _ ≤ DNF.literals d + (W s c).card := by omega

lemma freeC_pt {n : ℕ} (x : Vertex n) : (freeC (pt x)).card = 0 := by
  simp [freeC, pt]

lemma freeC_edge {n : ℕ} (x : Vertex n) (i : Fin n) : (freeC (edge x i)).card = 1 := by
  rw [Finset.card_eq_one]; refine ⟨i, ?_⟩
  ext k; rw [mem_freeC, Finset.mem_singleton]
  by_cases h : k = i <;> simp [edge, h]

lemma UB {n : ℕ} (hn : 0 < n) {s : Finset (Vertex n)} {c : ZMod 2}
    (hcls : ∀ x, par x = c → x ∈ s) :
    ∃ d : DNF n, DNF.denote d = s ∧ d.card ≤ (cls n c).card ∧
      DNF.literals d + (W s c).card ≤ n * (cls n c).card := by
  classical
  let i0 : Fin n := ⟨0, hn⟩
  let g : Vertex n → Term n := fun x =>
    if flip i0 x ∈ s then edge x i0
    else if h : ∃ k, flip k x ∈ s then edge x h.choose else pt x
  have hg : ∀ x, par x = c → x ∈ Term.denote (g x) ∧ Term.denote (g x) ⊆ s ∧
      Term.literals (g x) + (if (∃ k, flip k x ∈ s) then 1 else 0) = n := by
    intro x hx
    have hxs := hcls x hx
    by_cases h1 : flip i0 x ∈ s
    · have hgx : g x = edge x i0 := by simp only [g]; rw [if_pos h1]
      rw [hgx, if_pos ⟨i0, h1⟩]
      refine ⟨mem_edge_self _ _, ?_, ?_⟩
      · rw [denote_edge]; intro y hy; simp at hy; rcases hy with rfl | rfl <;> assumption
      · have := lit_add_free (edge x i0); rw [freeC_edge] at this; omega
    by_cases h2 : ∃ k, flip k x ∈ s
    · have hgx : g x = edge x h2.choose := by simp only [g]; rw [if_neg h1, dif_pos h2]
      rw [hgx, if_pos h2]
      refine ⟨mem_edge_self _ _, ?_, ?_⟩
      · rw [denote_edge]; intro y hy; simp at hy
        rcases hy with rfl | rfl
        · exact hxs
        · exact h2.choose_spec
      · have := lit_add_free (edge x h2.choose); rw [freeC_edge] at this; omega
    · have hgx : g x = pt x := by simp only [g]; rw [if_neg h1, dif_neg h2]
      rw [hgx, if_neg h2]
      refine ⟨by rw [denote_pt]; simp, by rw [denote_pt]; simpa using hxs, ?_⟩
      have := lit_add_free (pt x); rw [freeC_pt] at this; omega
  refine ⟨(cls n c).image g, ?_, Finset.card_image_le, ?_⟩
  · ext y; rw [mem_dnf_denote]
    constructor
    · rintro ⟨t, ht, hy⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ht
      exact (hg x ((mem_cls _ _).1 hx)).2.1 hy
    · intro hy
      by_cases hpy : par y = c
      · exact ⟨g y, Finset.mem_image_of_mem _ ((mem_cls _ _).2 hpy), (hg y hpy).1⟩
      · set x := flip i0 y with hxdef
        have hpx : par x = c := by
          rw [hxdef, par_flip, zmod2_ne hpy, zmod2_add_one_add_one]
        have hfx : flip i0 x = y := by rw [hxdef, flip_flip]
        refine ⟨g x, Finset.mem_image_of_mem _ ((mem_cls _ _).2 hpx), ?_⟩
        have : g x = edge x i0 := by simp only [g]; rw [if_pos (by rw [hfx]; exact hy)]
        rw [this, denote_edge, hfx]; simp
  · have h1 : DNF.literals ((cls n c).image g) ≤ ∑ x ∈ cls n c, Term.literals (g x) := by
      unfold DNF.literals
      exact Finset.sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)
    have h2 : (W s c).card = ∑ x ∈ cls n c, if (∃ k, flip k x ∈ s) then 1 else 0 := by
      unfold W; rw [Finset.card_filter]
    have h3 : ∑ x ∈ cls n c, (Term.literals (g x) + if (∃ k, flip k x ∈ s) then 1 else 0)
        = ∑ x ∈ cls n c, n :=
      Finset.sum_congr rfl (fun x hx => (hg x ((mem_cls _ _).1 hx)).2.2)
    rw [Finset.sum_add_distrib, Finset.sum_const_nat (fun _ _ => rfl), ← h2] at h3
    rw [mul_comm]; omega

lemma card_cls {n : ℕ} (hn : 0 < n) (c : ZMod 2) : (cls n c).card = 2 ^ (n - 1) := by
  classical
  let i0 : Fin n := ⟨0, hn⟩
  have heq : (cls n c).card = (cls n (c + 1)).card := by
    apply Finset.card_nbij' (flip i0) (flip i0)
    · intro x hx; simp only [Finset.mem_coe, mem_cls] at hx ⊢; rw [par_flip, hx]
    · intro x hx; simp only [Finset.mem_coe, mem_cls] at hx ⊢
      rw [par_flip, hx, zmod2_add_one_add_one]
    · intro x _; exact flip_flip _ _
    · intro x _; exact flip_flip _ _
  have hunion : cls n c ∪ cls n (c + 1) = univ := by
    ext x; simp only [Finset.mem_union, mem_cls, Finset.mem_univ, iff_true]
    by_cases h : par x = c
    · exact Or.inl h
    · exact Or.inr (zmod2_ne h)
  have hdisj : Disjoint (cls n c) (cls n (c + 1)) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    rw [mem_cls] at h1 h2; rw [h1] at h2; exact zmod2_add_one_ne _ h2.symm
  have htot := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_univ] at htot
  have hc : Fintype.card (Vertex n) = 2 ^ n := by simp
  rw [hc] at htot
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [pow_succ] at htot; simp only [Nat.add_sub_cancel]; omega

def S {n : ℕ} (v : Vertex n) : Finset (Vertex n) := insert v (cls n (par v + 1))

lemma mem_S {n : ℕ} (v y : Vertex n) : y ∈ S v ↔ y = v ∨ par y = par v + 1 := by
  simp [S, mem_cls]

lemma flip_inj {n : ℕ} (v : Vertex n) : Function.Injective (fun k : Fin n => flip k v) := by
  intro i j h
  by_contra hij
  have := congrFun h i
  simp only at this
  rw [flip_self, flip_ne v hij] at this
  cases h' : v i <;> simp [h'] at this

lemma card_W_S {n : ℕ} (v : Vertex n) : (W (S v) (par v + 1)).card = n := by
  classical
  have : W (S v) (par v + 1) = univ.image (fun k => flip k v) := by
    ext x
    simp only [W, Finset.mem_filter, mem_cls, mem_S, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hx, k, hk | hk⟩
      · exact ⟨k, by rw [← hk, flip_flip]⟩
      · rw [par_flip, hx] at hk
        exact absurd hk (by rw [zmod2_add_one_add_one]; exact (zmod2_add_one_ne _).symm)
    · rintro ⟨k, rfl⟩
      exact ⟨par_flip _ _, k, Or.inl (flip_flip _ _)⟩
  rw [this, Finset.card_image_of_injective _ (flip_inj v)]; simp

lemma noFace_S {n : ℕ} (v : Vertex n) : NoFace (S v) := by
  intro x i j hij h1 h2 h3 h4
  rw [mem_S] at h1 h2 h3 h4
  rw [par_flip] at h2 h3
  rw [par_flip, par_flip, zmod2_add_one_add_one] at h4
  have hne1 : x ≠ flip i (flip j x) := fun h => by
    have := congrFun h i; rw [flip_self, flip_ne x hij] at this
    cases h' : x i <;> simp [h'] at this
  have hne2 : flip i x ≠ flip j x := fun h => by
    have := congrFun h i; rw [flip_self, flip_ne x hij] at this
    cases h' : x i <;> simp [h'] at this
  by_cases hp : par x = par v
  · rcases h1 with h1 | h1
    · rcases h4 with h4 | h4
      · exact hne1 (h1.trans h4.symm)
      · rw [hp] at h4; exact zmod2_add_one_ne _ h4.symm
    · rw [hp] at h1; exact zmod2_add_one_ne _ h1.symm
  · have hp' : par x + 1 = par v := by rw [zmod2_ne hp, zmod2_add_one_add_one]
    rcases h2 with h2 | h2
    · rcases h3 with h3 | h3
      · exact hne2 (h2.trans h3.symm)
      · rw [hp'] at h3; exact zmod2_add_one_ne _ h3.symm
    · rw [hp'] at h2; exact zmod2_add_one_ne _ h2.symm

lemma dir1 {n : ℕ} (hn : 0 < n) (v : Vertex n) : Qualifies n (S v) := by
  have hcls : ∀ x, par x = par v + 1 → x ∈ S v := fun x hx => (mem_S _ _).2 (Or.inr hx)
  obtain ⟨d, hd, hcard, hlit⟩ := UB hn hcls
  rw [card_cls hn, card_W_S] at *
  have hL := LB hcls (noFace_S v) d hd
  rw [card_cls hn, card_W_S] at hL
  refine ⟨⟨⟨d, hd, le_antisymm hcard hL.1⟩, ?_⟩, ⟨⟨d, hd, ?_⟩, ?_⟩⟩
  · rintro k ⟨d', hd', rfl⟩
    have := LB hcls (noFace_S v) d' hd'; rw [card_cls hn] at this; exact this.1
  · rw [Nat.mul_sub_one]; omega
  · rintro k ⟨d', hd', rfl⟩
    have := LB hcls (noFace_S v) d' hd'; rw [card_cls hn, card_W_S] at this
    rw [Nat.mul_sub_one]; omega

lemma dir2 {n : ℕ} (hn : 0 < n) (s : Finset (Vertex n)) (hq : Qualifies n s) : ∃ v, s = S v := by
  classical
  obtain ⟨⟨⟨d0, hd0, hc0⟩, hcmin⟩, ⟨⟨d1, hd1, hl1⟩, hlmin⟩⟩ := hq
  have hcmin' : ∀ d : DNF n, DNF.denote d = s → 2 ^ (n - 1) ≤ d.card :=
    fun d hd => hcmin ⟨d, hd, rfl⟩
  have hlmin' : ∀ d : DNF n, DNF.denote d = s → n * (2 ^ (n - 1) - 1) ≤ DNF.literals d :=
    fun d hd => hlmin ⟨d, hd, rfl⟩
  have hpow := Nat.one_le_two_pow (n := n - 1)
  -- step 1
  have step1 : ∀ a b, a ∉ s → b ∉ s → par a = par b := by
    intro a b ha hb
    by_contra hab
    obtain ⟨d, hd, hdc⟩ := cov_A (n - 1) (top n) (by rw [freeC_top]; omega) s a b
      (by rw [denote_top]; simp) (by rw [denote_top]; simp) hab
    have : (s \ {a, b}) ∩ Term.denote (top n) = s := by
      rw [denote_top, Finset.inter_univ]; ext y; simp only [Finset.mem_sdiff, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · exact fun h => h.1
      · intro hy; refine ⟨hy, ?_⟩; rintro (rfl | rfl)
        · exact ha hy
        · exact hb hy
    rw [this] at hd
    have := hcmin' d hd; omega
  -- step 2
  have hnf : NoFace s := by
    intro x i j hij h1 h2 h3 h4
    have hn2 : 2 ≤ n := by
      by_contra h
      exact hij (Fin.ext (by have := i.2; have := j.2; omega))
    obtain ⟨d, hd, hdc⟩ := cov_F (n - 2) (top n) (by rw [freeC_top]; omega) s x i j hij rfl rfl
      (by rw [denote_top]; simp) h1 h2 h3 h4
    rw [denote_top, Finset.inter_univ] at hd
    have := hcmin' d hd
    have e : n - 2 + 1 = n - 1 := by omega
    rw [e] at hdc; omega
  -- step 3
  obtain ⟨c, hcls⟩ : ∃ c : ZMod 2, ∀ x, par x = c → x ∈ s := by
    by_cases h : ∃ a, a ∉ s
    · obtain ⟨a, ha⟩ := h
      refine ⟨par a + 1, fun x hx => ?_⟩
      by_contra hxs
      rw [step1 x a hxs ha] at hx; exact zmod2_add_one_ne _ hx.symm
    · push Not at h; exact ⟨0, fun x _ => h x⟩
  have hcc := card_cls hn c
  -- step 4: existence
  have hex : ∃ v ∈ s, par v ≠ c := by
    by_contra h
    push Not at h
    have hW : (W s c).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro x hx
      simp only [W, Finset.mem_filter, mem_cls] at hx
      obtain ⟨hx, k, hk⟩ := hx
      have := h _ hk; rw [par_flip, hx] at this; exact zmod2_add_one_ne _ this
    have hL := LB hcls hnf d1 hd1
    rw [hcc, hW, hl1, Nat.mul_sub_one] at hL
    have : n ≤ n * 2 ^ (n - 1) := Nat.le_mul_of_pos_right n (Nat.two_pow_pos _)
    omega
  obtain ⟨v, hvs, hpv⟩ := hex
  have hpv' : par v = c + 1 := zmod2_ne hpv
  have huniq : ∀ y ∈ s, par y ≠ c → y = v := by
    intro y hys hpy
    by_contra hyv
    have hpy' : par y = c + 1 := zmod2_ne hpy
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ y i := by
      by_contra h; push Not at h; exact hyv (funext h).symm
    have hz : flip i y ∉ univ.image (fun k => flip k v) := by
      intro hz
      obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hz
      by_cases hij : i = j
      · subst hij
        have : y = v := by rw [← flip_flip i y, ← hj, flip_flip]
        exact hyv this
      · apply hnf v i j hij hvs
        · apply hcls; rw [par_flip, hpv', zmod2_add_one_add_one]
        · apply hcls; rw [par_flip, hpv', zmod2_add_one_add_one]
        · have : flip i (flip j v) = y := by rw [hj, flip_flip]
          rw [this]; exact hys
    have hsub : insert (flip i y) (univ.image (fun k => flip k v)) ⊆ W s c := by
      intro x hx
      simp only [W, Finset.mem_filter, mem_cls]
      rw [Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · exact ⟨by rw [par_flip, hpy', zmod2_add_one_add_one], i, by rw [flip_flip]; exact hys⟩
      · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hx
        exact ⟨by rw [par_flip, hpv', zmod2_add_one_add_one], k, by rw [flip_flip]; exact hvs⟩
    have hWc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hz, Finset.card_image_of_injective _ (flip_inj v),
      Finset.card_univ, Fintype.card_fin] at hWc
    obtain ⟨d, hd, -, hdl⟩ := UB hn hcls
    have := hlmin' d hd
    rw [hcc, Nat.mul_sub_one] at *
    omega
  refine ⟨v, ?_⟩
  ext y; rw [mem_S]
  constructor
  · intro hy
    by_cases hpy : par y = c
    · right; rw [hpy, hpv', zmod2_add_one_add_one]
    · left; exact huniq y hy hpy
  · rintro (rfl | hy)
    · exact hvs
    · apply hcls; rw [hy, hpv', zmod2_add_one_add_one]

lemma S_inj {n : ℕ} (hn : 2 ≤ n) : Function.Injective (S (n := n)) := by
  intro v w h
  by_contra hvw
  have hv : v ∈ S w := by rw [← h, mem_S]; left; rfl
  have hw : w ∈ S v := by rw [h, mem_S]; left; rfl
  rw [mem_S] at hv hw
  have hp : par v = par w + 1 := hv.resolve_left hvw
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j, Fin.ext_iff]
  set x := flip i (flip j v) with hx
  have hpx : par x = par v := by rw [hx, par_flip, par_flip, zmod2_add_one_add_one]
  have hxv : x ≠ v := by
    intro h'; have := congrFun h' i; rw [hx, flip_self, flip_ne v hij] at this
    cases h'' : v i <;> simp [h''] at this
  have hxS : x ∈ S w := by rw [mem_S]; right; rw [hpx, hp]
  rw [← h, mem_S] at hxS
  rcases hxS with h1 | h1
  · exact hxv h1
  · rw [hpx] at h1; exact zmod2_add_one_ne _ h1.symm

lemma S_one (v : Vertex 1) : S v = univ := by
  ext y; simp only [mem_S, Finset.mem_univ, iff_true]
  have hfree : ∀ k, top 1 k = none → k = 0 := fun k _ => Subsingleton.elim _ _
  rcases two_points hfree (by rw [denote_top]; simp : v ∈ Term.denote (top 1))
    (by rw [denote_top]; simp : y ∈ Term.denote (top 1)) with h | h
  · left; exact h
  · right; rw [h, par_flip]

end OMA.S_mo_232311

open OMA.S_mo_232311 in
theorem OMA.solution : type_of% @OMA.S_mo_232311.main := by
  intro n hn
  have hset : {s : Finset (Vertex n) | Qualifies n s} = Set.range (S (n := n)) := by
    ext s; simp only [Set.mem_setOf_eq, Set.mem_range]
    constructor
    · intro hq; obtain ⟨v, rfl⟩ := dir2 hn s hq; exact ⟨v, rfl⟩
    · rintro ⟨v, rfl⟩; exact dir1 hn v
  show Nat.card ↥{s : Finset (Vertex n) | Qualifies n s} = _
  rw [hset]
  split_ifs with h1
  · subst h1
    have : Set.range (S (n := 1)) = {(Finset.univ : Finset (Vertex 1))} := by
      ext s; simp only [Set.mem_range, Set.mem_singleton_iff]
      constructor
      · rintro ⟨v, rfl⟩; exact S_one v
      · rintro rfl; exact ⟨fun _ => false, S_one _⟩
    rw [this]; simp
  · rw [Nat.card_range_of_injective (S_inj (by omega))]
    simp
