import OMAStatements.S_mo_90540

open OMA.S_mo_90540 List
namespace OMA.P_mo_90540
variable {α : Type*} [LinearOrder α]
def dec (s : List α) := s.Pairwise (fun a b => b < a)
def can (w : List α) (n : ℕ) := ∃ s, s <+ w ∧ dec s ∧ s.length = n
def rel (v w : List α) := ∀ p q n, can (p ++ v ++ q) n ↔ can (p ++ w ++ q) n
lemma rr (v : List α) : rel v v := fun _ _ _ => Iff.rfl
lemma rt {v w z : List α} (h : rel v w) (g : rel w z) : rel v z :=
  fun p q n => (h p q n).trans (g p q n)
lemma rp {v w : List α} (h : rel v w) (a b : List α) : rel (a ++ v ++ b) (a ++ w ++ b) := by
  intro p q n
  simpa only [append_assoc] using h (p ++ a) (b ++ q) n
lemma localRel {v w : List α}
    (H : ∀ s, s <+ v → dec s → ∀ p q : List α,
      (∀ a ∈ p, ∀ b ∈ s, b < a) → (∀ a ∈ s, ∀ b ∈ q, b < a) →
      ∃ t, t <+ w ∧ dec t ∧ t.length = s.length ∧
        (∀ a ∈ p, ∀ b ∈ t, b < a) ∧ (∀ a ∈ t, ∀ b ∈ q, b < a)) :
    ∀ p q n, can (p ++ v ++ q) n → can (p ++ w ++ q) n := by
  rintro p q n ⟨s, hs, hd, hn⟩
  obtain ⟨u, z, rfl, hu, hz⟩ := sublist_append_iff.mp hs
  obtain ⟨a, b, rfl, ha, hb⟩ := sublist_append_iff.mp hu
  simp only [dec, pairwise_append, mem_append, or_imp, forall_and] at hd
  obtain ⟨t, ht, hdt, hlen, h1, h2⟩ := H b hb hd.1.2.1 a z hd.1.2.2 hd.2.2.2
  exact ⟨a ++ t ++ z, (ha.append ht).append hz, by
    simp only [dec, pairwise_append, mem_append, or_imp, forall_and] at *
    exact ⟨⟨hd.1.1, hdt, h1⟩, hd.2.1, hd.2.2.1, h2⟩, by simpa [hlen] using hn⟩
lemma sub3 {a b c : α} {s : List α} (h : s <+ [a,b,c]) :
    s = [] ∨ s = [a] ∨ s = [b] ∨ s = [c] ∨
    s = [a,b] ∨ s = [a,c] ∨ s = [b,c] ∨ s = [a,b,c] := by
  simp only [sublist_cons_iff, sublist_nil] at h
  grind
set_option maxHeartbeats 1000000 in
lemma k1 {a b c : α} (h : a ≤ b) (g : b < c) : rel [a,c,b] [c,a,b] := by
  intro p q n
  constructor <;> apply localRel <;> intro s hs hd u v hu hv
  all_goals
    rcases sub3 hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals simp only [dec, pairwise_cons, Pairwise.nil, mem_cons, mem_nil_iff, or_false, forall_const, IsEmpty.forall_iff, and_true, false_implies, forall_eq_or_imp, forall_eq] at hd hu hv
    all_goals first
      | contradiction
      | exact ⟨_, hs, by simpa [dec] using hd, rfl, by simpa using hu, by simpa using hv⟩
      | exact ⟨[], by simp, by simp [dec], rfl, by simp, by simp⟩
      | exact ⟨[a], by simp [sublist_cons_iff], by simp [dec], rfl, by simpa using hu, by simpa using hv⟩
      | exact ⟨[b], by simp [sublist_cons_iff], by simp [dec], rfl, by simpa using hu, by simpa using hv⟩
      | exact ⟨[c], by simp [sublist_cons_iff], by simp [dec], rfl, by simpa using hu, by simpa using hv⟩
      | exact ⟨[c,b], by simp [sublist_cons_iff], by simp [dec,g], rfl, by simp; grind, by simp; grind⟩
      | exfalso; grind
set_option maxHeartbeats 1000000 in
lemma k2 {a b c : α} (h : a < b) (g : b ≤ c) : rel [b,c,a] [b,a,c] := by
  intro p q n
  constructor <;> apply localRel <;> intro s hs hd u v hu hv
  all_goals
    rcases sub3 hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals simp only [dec, pairwise_cons, Pairwise.nil, mem_cons, mem_nil_iff, or_false, forall_const, IsEmpty.forall_iff, and_true, false_implies, forall_eq_or_imp, forall_eq] at hd hu hv
    all_goals first
      | contradiction
      | exact ⟨[], by simp, by simp [dec], rfl, by simp, by simp⟩
      | exact ⟨[a], by simp [sublist_cons_iff], by simp [dec], rfl, by simpa using hu, by simpa using hv⟩
      | exact ⟨[b], by simp [sublist_cons_iff], by simp [dec], rfl, by simpa using hu, by simpa using hv⟩
      | exact ⟨[c], by simp [sublist_cons_iff], by simp [dec], rfl, by simpa using hu, by simpa using hv⟩
      | exact ⟨[b,a], by simp [sublist_cons_iff], by simp [dec,h], rfl, by simp; grind, by simp; grind⟩
      | exfalso; grind
lemma shift (x b : α) (r : List α) (h : x < b) (hs : (b::r).Pairwise (· ≤ ·)) :
    rel ((b::r) ++ [x]) (b::x::r) := by
  induction r generalizing b with
  | nil => exact rr _
  | cons c r ih =>
    rw [pairwise_cons] at hs
    have bc := hs.1 c (by simp)
    apply rt (by simpa using rp (ih c (h.trans_le bc) hs.2) [b] [])
    simpa using rp (k2 h bc) [] r
lemma bumpFacts (x : α) (l : List α) (h : l.Pairwise (· ≤ ·)) :
    let (r,y) := bump x l
    r.word.Pairwise (· ≤ ·) ∧ r.first ≤ x ∧
    (∀ z, z ≤ x → (∀ a ∈ l, z ≤ a) → ∀ a ∈ r.word, z ≤ a) ∧
    (∀ b, y = some b → x < b) ∧ rel (l ++ [x]) (y.toList ++ r.word) := by
  induction l with
  | nil => simp [bump, Row.word, rr]
  | cons a l ih =>
    rw [pairwise_cons] at h
    by_cases xa : x < a
    · simp only [bump, if_pos xa]
      change _ ∧ _ ∧ _ ∧ _ ∧ _
      refine ⟨pairwise_cons.mpr ⟨fun b hb => xa.le.trans (h.1 b hb), h.2⟩, le_rfl, ?_, ?_, ?_⟩
      · simp [Row.word]; grind
      · simp [xa]
      · exact shift x a l xa (pairwise_cons.mpr h)
    · have ax := le_of_not_gt xa
      specialize ih h.2
      cases e : bump x l with
      | mk r y =>
        simp only [bump, if_neg xa, e]
        rw [e] at ih
        obtain ⟨hs, hx, hl, hy, hr⟩ := ih
        have lo : ∀ b ∈ r.word, a ≤ b := hl a ax h.1
        cases y with
        | none =>
          refine ⟨pairwise_cons.mpr ⟨lo, hs⟩, ax, ?_, by simp, ?_⟩
          · simp [Row.word]; intro z hz za zl; exact ⟨za, by simpa [Row.word] using hl z hz zl⟩
          · simpa [Row.word] using rp hr [a] []
        | some b =>
          have xb := hy b rfl
          have ar : a ≤ r.first := lo _ (by simp [Row.word])
          refine ⟨pairwise_cons.mpr ⟨lo, hs⟩, ax, ?_, ?_, ?_⟩
          · simp [Row.word]; intro z hz za zl; exact ⟨za, by simpa [Row.word] using hl z hz zl⟩
          · simpa using hy
          · apply rt (by simpa using rp hr [a] [])
            simpa [Row.word] using rp (k1 ar (hx.trans_lt xb)) [] r.rest
def readRows : List (Row α) → List α
  | [] => []
  | r::t => readRows t ++ r.word
def inv (t : List (Row α)) :=
  (∀ r ∈ t, r.word.Pairwise (· ≤ ·)) ∧ (t.map Row.first).Pairwise (· < ·)
lemma ins (x : α) (t : List (Row α)) (h : inv t) :
    inv (OMA.S_mo_90540.insert x t) ∧
    (∀ z, z < x → (∀ r ∈ t, z < r.first) → ∀ r ∈ OMA.S_mo_90540.insert x t, z < r.first) ∧
    rel (readRows t ++ [x]) (readRows (OMA.S_mo_90540.insert x t)) := by
  induction t generalizing x with
  | nil => simp [OMA.S_mo_90540.insert, inv, Row.word, readRows, rr]
  | cons r t ih =>
    simp only [inv, mem_cons, forall_eq_or_imp, map_cons, pairwise_cons, mem_map, exists_imp, and_imp, forall_apply_eq_imp_iff₂] at h
    obtain ⟨⟨hs, ht⟩, hc, hd⟩ := h
    have H := bumpFacts x r.word hs
    cases e : bump x r.word with
    | mk s y =>
      rw [e] at H
      obtain ⟨ss, sx, lo, byx, br⟩ := H
      have sf : s.first ≤ r.first := by
        cases r with
        | mk a l =>
          by_cases hxa : x < a
          · simp [Row.word, bump, hxa] at e; rw [← e.1]; exact hxa.le
          · simp [Row.word, bump, hxa] at e
            rw [← e.1]
      have sz : ∀ z, z < x → z < r.first → z < s.first := by
        intro z zx zr
        by_contra! hzs
        have zz := lo (min x r.first) (min_le_left ..) (by
          intro a ha; cases r with | mk a' l => simp [Row.word] at ha hs; rcases ha with rfl|ha; exact min_le_right ..; exact (min_le_right ..).trans (hs.1 _ ha))
        have := zz s.first (by simp [Row.word])
        exact (not_le_of_gt (lt_min zx zr)) (this.trans hzs)
      rw [OMA.S_mo_90540.insert,e]
      cases y with
      | none =>
        refine ⟨?_, ?_, ?_⟩
        · simp [inv,ss,ht,hd]; exact ⟨ht, fun a ha => sf.trans_lt (hc a ha)⟩
        · simp; exact fun z zx zr zt => ⟨sz z zx zr, zt⟩
        · simpa [readRows, append_assoc] using rp br (readRows t) []
      | some b =>
        have xb := byx b rfl
        obtain ⟨hi, hz, hr⟩ := ih b ⟨ht,hd⟩
        refine ⟨?_, ?_, ?_⟩
        · simp [inv, ss, hi.1, hi.2]; exact ⟨hi.1, hz s.first (sx.trans_lt xb) (fun a ha => sf.trans_lt (hc a ha))⟩
        · simp; exact fun z zx zr zt => ⟨sz z zx zr, hz z (zx.trans xb) zt⟩
        · apply rt (by simpa [readRows, append_assoc] using rp br (readRows t) [])
          simpa [readRows, append_assoc] using rp hr [] s.word
lemma readMax (t : List (Row α)) (h : inv t) :
    (∀ s, s <+ readRows t → dec s → s.length ≤ t.length) ∧
    can (readRows t) t.length := by
  induction t with
  | nil => simp [readRows, can, dec]
  | cons r t ih =>
    obtain ⟨hs, hc⟩ := h
    have hc0 := hc
    simp only [map_cons, pairwise_cons, mem_map, exists_imp, forall_apply_eq_imp_iff₂] at hc
    have ht := ih ⟨fun a ha => hs a (by simp [ha]), hc.2⟩
    constructor
    · intro s hsub hd
      obtain ⟨a,b,rfl,ha,hb⟩ := sublist_append_iff.mp hsub
      have hbd := (pairwise_append.mp hd).2.1
      have hbs := (hs r (by simp)).sublist hb
      have bl : b.length ≤ 1 := by
        cases b with
        | nil => simp
        | cons c l => cases l with
          | nil => simp
          | cons d l =>
            have h1 := (pairwise_cons.mp hbd).1 d (by simp)
            have h2 := (pairwise_cons.mp hbs).1 d (by simp)
            exact False.elim ((not_lt_of_ge h2) h1)
      have := ht.1 a ha (pairwise_append.mp hd).1
      simp; omega
    · have aux : ∀ t : List (Row α), (t.map Row.first).reverse <+ readRows t := by
        intro t
        induction t with
        | nil => simp [readRows]
        | cons r t ih => simpa [readRows, Row.word] using ih.append (show [r.first] <+ r.word by simp [Row.word])
      refine ⟨((r::t).map Row.first).reverse, aux _, ?_, by simp⟩
      exact List.pairwise_reverse.mpr (by simpa using hc0)
lemma fold (w : List α) : inv (tableau w) ∧ rel w (readRows (tableau w)) := by
  induction w using List.reverseRecOn with
  | nil => simp [tableau, inv, readRows, rr]
  | append_singleton w x ih =>
    have H := ins x (tableau w) ih.1
    simp only [tableau, foldl_append, foldl_cons, foldl_nil] at H ⊢
    refine ⟨H.1, rt ?_ H.2.2⟩
    simpa [tableau] using rp ih.2 [] [x]
end OMA.P_mo_90540
open OMA.P_mo_90540
theorem OMA.solution : type_of% @OMA.S_mo_90540.main := by
  intro α _ w
  have h := fold w
  have m := readMax _ h.1
  have eq := h.2 [] []
  simp at eq
  constructor
  · intro s hs hd
    obtain ⟨t, ht, hdt, hl⟩ := (eq s.length).mp ⟨s,hs,hd,rfl⟩
    rw [← hl]
    exact m.1 t ht hdt
  · exact (eq _).mpr m.2
