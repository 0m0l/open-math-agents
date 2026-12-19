import OMAStatements.S_mo_220910

namespace SmallRamsey

open OMA.S_mo_220910

lemma liftClique {m n k : ℕ} {H : SimpleGraph (Fin m)} {G : SimpleGraph (Fin n)}
    (f : Fin m ↪ Fin n) (hf : ∀ x y, H.Adj x y → G.Adj (f x) (f y))
    {S : Finset (Fin m)} (hS : H.IsNClique k S) : G.IsNClique k (S.map f) := by
  refine ⟨?_, (Finset.card_map f).trans hS.card_eq⟩
  intro x hx y hy hxy
  change x ∈ S.map f at hx
  change y ∈ S.map f at hy
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
  exact hf a b (hS.isClique ha hb (fun e => hxy (congrArg f e)))

-- Restrict to an embedded set of vertices. A blue clique there would lift to one in Gᶜ.
lemma redInside {m n s t : ℕ} (h : Arrows m s t) (G : SimpleGraph (Fin n))
    (f : Fin m ↪ Fin n) (hb : Gᶜ.CliqueFree t) :
    ∃ S : Finset (Fin m), G.IsNClique s (S.map f) := by
  rcases h (G.comap f) with ⟨S, hS⟩ | ⟨S, hS⟩
  · exact ⟨S, liftClique (H := G.comap f) (G := G) f (fun _ _ e => e) hS⟩
  · exfalso
    refine hb (S.map f) (liftClique (H := (G.comap f)ᶜ) (G := Gᶜ) f ?_ hS)
    intro a b e
    obtain ⟨hne, hnot⟩ := ((G.comap f).compl_adj a b).mp e
    exact (G.compl_adj (f a) (f b)).mpr ⟨fun eq => hne (f.injective eq), hnot⟩

lemma arrowsOfContradiction {n s t : ℕ}
    (h : ∀ G : SimpleGraph (Fin n), G.CliqueFree s → Gᶜ.CliqueFree t → False) :
    Arrows n s t := by
  intro G
  by_contra bad
  exact h G (fun S hS => bad (Or.inl ⟨S, hS⟩)) (fun S hS => bad (Or.inr ⟨S, hS⟩))

lemma swapColors {n s t : ℕ} (h : Arrows n s t) : Arrows n t s := by
  intro G
  have hg := h Gᶜ
  rw [compl_compl] at hg
  exact hg.symm

lemma two (n : ℕ) : Arrows n 2 n := by
  intro G
  by_cases h : ∃ a b, G.Adj a b
  · obtain ⟨a, b, e⟩ := h
    have hb : G.IsNClique 1 {b} := SimpleGraph.isNClique_singleton.mpr rfl
    left
    refine ⟨insert a {b}, hb.insert ?_⟩
    intro c hc
    have eq : c = b := Finset.mem_singleton.mp hc
    subst c
    exact e
  · right
    refine ⟨Finset.univ, ?_, Finset.card_fin n⟩
    intro a _ b _ hab
    exact (G.compl_adj a b).mpr ⟨hab, fun e => h ⟨a, b, e⟩⟩

lemma degreeBound {m n s t : ℕ} (h : Arrows m s t)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hr : G.CliqueFree (s + 1)) (hb : Gᶜ.CliqueFree t) (v : Fin n) :
    G.degree v < m := by
  by_contra hbad
  have hcard : Fintype.card (Fin m) ≤ (G.neighborFinset v).card := by
    rw [Fintype.card_fin, G.card_neighborFinset_eq_degree]
    omega
  obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_le_finset hcard
  obtain ⟨S, hS⟩ := redInside h G f hb
  refine hr (insert v (S.map f)) (hS.insert ?_)
  intro x hx
  obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx
  exact (G.mem_neighborFinset v (f a)).mp (hf ⟨a, rfl⟩)

lemma degreeBounds {p q n s t : ℕ} (hp : Arrows p s (t + 1)) (hq : Arrows q t (s + 1))
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hr : G.CliqueFree (s + 1)) (hb : Gᶜ.CliqueFree (t + 1)) (v : Fin n) :
    G.degree v < p ∧ n - 1 - G.degree v < q := by
  have hrr : (Gᶜ)ᶜ.CliqueFree (s + 1) := by
    rw [compl_compl]
    exact hr
  have hblue := degreeBound hq Gᶜ hb hrr v
  rw [G.degree_compl v, Fintype.card_fin] at hblue
  exact ⟨degreeBound hp G hr hb v, hblue⟩

lemma step {p q n s t : ℕ} (hp : Arrows p s (t + 1)) (hq : Arrows q t (s + 1))
    (hn : p + q ≤ n) (hn0 : 0 < n) : Arrows n (s + 1) (t + 1) := by
  classical
  apply arrowsOfContradiction
  intro G hr hb
  obtain ⟨h₁, h₂⟩ := degreeBounds hp hq G hr hb ⟨0, hn0⟩
  omega

lemma upper33 : Arrows 6 3 3 :=
  step (s := 2) (t := 2) (two 3) (two 3) (by decide) (by decide)

lemma upper34 : Arrows 9 3 4 := by
  classical
  apply arrowsOfContradiction
  intro G hr hb
  have hd (v : Fin 9) : G.degree v = 3 := by
    obtain ⟨h₁, h₂⟩ := degreeBounds (s := 2) (t := 3) (two 4) upper33 G hr hb v
    omega
  have hsum : (∑ v : Fin 9, G.degree v) = (Finset.univ : Finset (Fin 9)).card * 3 :=
    Finset.sum_const_nat (fun v _ => hd v)
  rw [G.sum_degrees_eq_twice_card_edges, Finset.card_fin] at hsum
  omega

lemma upper35 : Arrows 14 3 5 :=
  step (s := 2) (t := 4) (two 5) (swapColors upper34) (by decide) (by decide)

lemma upper44 : Arrows 18 4 4 :=
  step (s := 3) (t := 3) upper34 upper34 (by decide) (by decide)

-- Try each possible least vertex and keep only its larger neighbors.
def rejects (p : ℕ → Bool) : ℕ → List ℕ → Bool
  | 0, _ => false
  | k + 1, xs => xs.all fun a =>
      rejects p k (xs.filter fun b => decide (a < b) && p (b - a))

lemma rejectsSound {n : ℕ} (G : SimpleGraph (Fin n)) (p : ℕ → Bool)
    (hedge : ∀ a b : Fin n, a.val < b.val → G.Adj a b → p (b.val - a.val) = true)
    (k : ℕ) :
    ∀ xs : List ℕ, rejects p k xs = true →
      ∀ S : Finset (Fin n), G.IsNClique k S → (∀ a ∈ S, a.val ∈ xs) → False := by
  induction k with
  | zero =>
    intro xs h
    change false = true at h
    cases h
  | succ k ih =>
    intro xs h S hS hsub
    have hne : S.Nonempty := Finset.card_pos.mp (by rw [hS.card_eq]; omega)
    let a := S.min' hne
    have ha : a ∈ S := S.min'_mem hne
    have hrest : G.IsNClique k (S.erase a) := by
      simpa only [show k.succ - 1 = k by omega] using hS.erase_of_mem ha
    rw [rejects, List.all_eq_true] at h
    refine ih _ (h a.val (hsub a ha)) (S.erase a) hrest ?_
    intro b hb
    obtain ⟨hba, hbS⟩ := Finset.mem_erase.mp hb
    have hab : a < b := lt_of_le_of_ne (S.min'_le b hbS) hba.symm
    have hval : a.val < b.val := hab
    refine List.mem_filter.mpr ⟨hsub b hbS, ?_⟩
    simp only [Bool.and_eq_true]
    exact ⟨decide_eq_true hval, hedge a b hval (hS.isClique ha hbS hba.symm)⟩

lemma freeOfCheck {n k : ℕ} (G : SimpleGraph (Fin n)) (p : ℕ → Bool)
    (hedge : ∀ a b : Fin n, a.val < b.val → G.Adj a b → p (b.val - a.val) = true)
    (h : rejects p k (List.range n) = true) : G.CliqueFree k := by
  intro S hS
  exact rejectsSound G p hedge k (List.range n) h S hS
    (fun a _ => List.mem_range.mpr a.isLt)

def gapGraph (n : ℕ) (p : ℕ → Bool) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (fun a b : Fin n => a.val < b.val ∧ p (b.val - a.val) = true)

lemma gapAdj {n : ℕ} (p : ℕ → Bool) (a b : Fin n) (hlt : a.val < b.val) :
    (gapGraph n p).Adj a b ↔ p (b.val - a.val) = true := by
  unfold gapGraph
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h.2
    · have := h.1
      omega
  · intro h
    exact ⟨by omega, Or.inl ⟨hlt, h⟩⟩

lemma lower {n s t : ℕ} (p : ℕ → Bool)
    (hr : rejects p s (List.range n) = true)
    (hb : rejects (fun d => decide (p d ≠ true)) t (List.range n) = true) :
    ¬ Arrows n s t := by
  have red : (gapGraph n p).CliqueFree s :=
    freeOfCheck (gapGraph n p) p (fun a b hlt => (gapAdj p a b hlt).mp) hr
  have blue : (gapGraph n p)ᶜ.CliqueFree t := by
    refine freeOfCheck (gapGraph n p)ᶜ (fun d => decide (p d ≠ true)) ?_ hb
    intro a b hlt e
    have hn := ((gapGraph n p).compl_adj a b).mp e
    exact decide_eq_true (fun hp => hn.2 ((gapAdj p a b hlt).mpr hp))
  intro h
  rcases h (gapGraph n p) with ⟨S, hS⟩ | ⟨S, hS⟩
  · exact red S hS
  · exact blue S hS

section

lemma lower33 : ¬ Arrows 5 3 3 := by
  apply lower (fun d => d == 1 || d == 4)
  · decide +kernel
  · decide +kernel

lemma lower34 : ¬ Arrows 8 3 4 := by
  apply lower (fun d => d == 1 || d == 4 || d == 7)
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
lemma lower35 : ¬ Arrows 13 3 5 := by
  apply lower (fun d => d == 1 || d == 5 || d == 8 || d == 12)
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
lemma lower44 : ¬ Arrows 17 4 4 := by
  apply lower (fun d =>
    d == 1 || d == 2 || d == 4 || d == 8 || d == 9 || d == 13 || d == 15 || d == 16)
  · decide +kernel
  · decide +kernel

end

lemma leastOfBounds {n s t : ℕ} (hu : Arrows (n + 1) s t) (hl : ¬ Arrows n s t) :
    IsLeast {m | Arrows m s t} (n + 1) := by
  refine ⟨hu, ?_⟩
  intro m hm
  change Arrows m s t at hm
  by_contra bad
  have hmn : m ≤ n := by omega
  apply hl
  apply arrowsOfContradiction
  intro G hr hb
  obtain ⟨S, hS⟩ := redInside hm G (Fin.castLEEmb hmn) hb
  exact hr _ hS

theorem main_proof :
    IsLeast {n | Arrows n 3 3} 6 ∧ IsLeast {n | Arrows n 3 4} 9 ∧
      IsLeast {n | Arrows n 3 5} 14 ∧ IsLeast {n | Arrows n 4 4} 18 := by
  exact ⟨leastOfBounds (n := 5) upper33 lower33, leastOfBounds (n := 8) upper34 lower34,
    leastOfBounds (n := 13) upper35 lower35, leastOfBounds (n := 17) upper44 lower44⟩

end SmallRamsey

theorem OMA.solution : type_of% @OMA.S_mo_220910.main := SmallRamsey.main_proof
