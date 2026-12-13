import OMAStatements.S_mo_457629
import Mathlib

namespace OMA.X457629
open OMA.S_mo_457629

theorem tail3 {m : ℕ} (p q s : Edge m) (r : Multiset (Edge m))
    (h : SimpleEdges (p ::ₘ q ::ₘ s ::ₘ r)) : SimpleEdges r := by
  obtain ⟨hn, hd⟩ := h
  refine ⟨?_, fun e he => hd e (by simp [he])⟩
  simp only [Multiset.nodup_cons] at hn
  exact hn.2.2.2

theorem star_simple {m : ℕ} (x a b c : Vertex m) (r : Rest m) (hA : Allowed x a b c r)
    (hr : SimpleEdges r.val) : SimpleEdges (star x a b c r.val) := by
  obtain ⟨hab, hbc, hca, hxa, hxb, hxc, hxr⟩ := hA
  obtain ⟨hn, hd⟩ := hr
  have hnot : ∀ y, s(x, y) ∉ r.val := fun y h => hxr _ h (Sym2.mem_mk_left x y)
  refine ⟨?_, ?_⟩
  · simp only [OMA.S_mo_457629.star, Multiset.nodup_cons, Multiset.mem_cons, not_or]
    refine ⟨⟨?_, ?_, hnot a⟩, ⟨?_, hnot b⟩, hnot c, hn⟩
    · intro h
      rw [Sym2.eq_iff] at h
      rcases h with ⟨_, h⟩ | ⟨h, _⟩
      · exact hab h
      · exact hxb h
    · intro h
      rw [Sym2.eq_iff] at h
      rcases h with ⟨_, h⟩ | ⟨h, _⟩
      · exact hca h.symm
      · exact hxc h
    · intro h
      rw [Sym2.eq_iff] at h
      rcases h with ⟨_, h⟩ | ⟨h, _⟩
      · exact hbc h
      · exact hxc h
  · intro p hp
    simp only [OMA.S_mo_457629.star, Multiset.mem_cons] at hp
    rcases hp with rfl | rfl | rfl | hp
    · simpa using hxa
    · simpa using hxb
    · simpa using hxc
    · exact hd p hp

theorem tri_simple {m : ℕ} (a b c : Vertex m) (r : Multiset (Edge m)) (hab : a ≠ b) (hbc : b ≠ c)
    (hca : c ≠ a) (hr : SimpleEdges r) (h1 : s(a, b) ∉ r) (h2 : s(b, c) ∉ r) (h3 : s(c, a) ∉ r) :
    SimpleEdges (triangle a b c r) := by
  obtain ⟨hn, hd⟩ := hr
  refine ⟨?_, ?_⟩
  · simp only [OMA.S_mo_457629.triangle, Multiset.nodup_cons, Multiset.mem_cons, not_or]
    refine ⟨⟨?_, ?_, h1⟩, ⟨?_, h2⟩, h3, hn⟩
    · intro h
      rw [Sym2.eq_iff] at h
      rcases h with ⟨h, _⟩ | ⟨h, _⟩
      · exact hab h
      · exact hca h.symm
    · intro h
      rw [Sym2.eq_iff] at h
      rcases h with ⟨h, _⟩ | ⟨_, h⟩
      · exact hca h.symm
      · exact hbc h
    · intro h
      rw [Sym2.eq_iff] at h
      rcases h with ⟨h, _⟩ | ⟨h, _⟩
      · exact hbc h
      · exact hab h.symm
  · intro p hp
    simp only [OMA.S_mo_457629.triangle, Multiset.mem_cons] at hp
    rcases hp with rfl | rfl | rfl | hp
    · simpa using hab
    · simpa using hbc
    · simpa using hca
    · exact hd p hp

theorem step {m : ℕ} (H H' : Graph m) (hH : Simple H) (hO : ¬ Obstruction H) (hM : Move H H') :
    Simple H' := by
  rcases hM with ⟨x, a, b, c, r, hA, h1, h2⟩ | ⟨x, a, b, c, r, hA, h1, h2⟩
  · show SimpleEdges H'.val
    rw [h2]
    apply star_simple x a b c r hA
    have hH' : SimpleEdges H.val := hH
    rw [h1] at hH'
    exact tail3 _ _ _ _ hH'
  · show SimpleEdges H'.val
    rw [h1]
    have hH' : SimpleEdges H.val := hH
    rw [h2] at hH'
    have hr := tail3 _ _ _ _ hH'
    apply tri_simple a b c r.val hA.1 hA.2.1 hA.2.2.1 hr
    · intro hm; exact hO ⟨x, a, b, c, r, hA, h2, Or.inl hm⟩
    · intro hm; exact hO ⟨x, a, b, c, r, hA, h2, Or.inr (Or.inl hm)⟩
    · intro hm; exact hO ⟨x, a, b, c, r, hA, h2, Or.inr (Or.inr hm)⟩

theorem walk_rtg {m : ℕ} {u v : SimpleState m} (p : (simpleMoves m).Walk u v) :
    Relation.ReflTransGen Move u.val v.val := by
  induction p with
  | nil => exact Relation.ReflTransGen.refl
  | cons h _ ih => exact Relation.ReflTransGen.head h.2 ih

theorem obs_bad {m : ℕ} (H : Graph m) (hO : Obstruction H) :
    ∃ H' : Graph m, Move H H' ∧ ¬ Simple H' := by
  obtain ⟨x, a, b, c, r, hA, hH, hm⟩ := hO
  have hcard : Multiset.card (triangle a b c r.val) = m := by
    have h1 := H.2
    have hr := r.2
    rw [hH] at h1
    simp only [OMA.S_mo_457629.star, triangle, Multiset.card_cons] at h1 ⊢
    omega
  refine ⟨⟨triangle a b c r.val, hcard⟩, Or.inr ⟨x, a, b, c, r, hA, rfl, hH⟩, ?_⟩
  intro hs
  obtain ⟨hn, -⟩ := hs
  simp only [OMA.S_mo_457629.triangle, Multiset.nodup_cons, Multiset.mem_cons] at hn
  rcases hm with hm | hm | hm
  · exact hn.1 (Or.inr (Or.inr hm))
  · exact hn.2.1 (Or.inr hm)
  · exact hn.2.2.1 hm

end OMA.X457629

open OMA.S_mo_457629 in
theorem OMA.solution : type_of% @OMA.S_mo_457629.main := by
  intro m G
  unfold OMA.S_mo_457629.passes
  constructor
  · intro hp
    by_cases hG : Simple G
    · rw [dif_pos hG, decide_eq_true_iff] at hp
      have key : ∀ H, Relation.ReflTransGen Move G H →
          ∃ h : Simple H, (simpleMoves m).Reachable ⟨G, hG⟩ ⟨H, h⟩ := by
        intro H hR
        induction hR with
        | refl => exact ⟨hG, SimpleGraph.Reachable.refl _⟩
        | @tail H₁ H₂ _ hM ih =>
          obtain ⟨hH, hreach⟩ := ih
          have hO : ¬ Obstruction H₁ := by
            obtain ⟨k, hk⟩ :=
              (SimpleGraph.reachable_iff_exists_finsetWalkLength_nonempty _ _ _).mp hreach
            exact hp ⟨H₁, hH⟩ k hk
          have hH' := OMA.X457629.step _ _ hH hO hM
          refine ⟨hH', ?_⟩
          by_cases heq : (⟨H₁, hH⟩ : SimpleState m) = ⟨H₂, hH'⟩
          · rw [← heq]; exact hreach
          · exact hreach.trans (SimpleGraph.Adj.reachable ⟨heq, hM⟩)
      exact fun H hR => (key H hR).1
    · rw [dif_neg hG] at hp
      exact absurd hp (by simp)
  · intro hall
    have hG : Simple G := hall G Relation.ReflTransGen.refl
    rw [dif_pos hG, decide_eq_true_iff]
    rintro H k ⟨p, -⟩ hO
    obtain ⟨H', hM, hns⟩ := OMA.X457629.obs_bad H.val hO
    exact hns (hall H' ((OMA.X457629.walk_rtg p).tail hM))
