import OMAStatements.S_mo_396109

open OMA.S_mo_396109

namespace OMA_Helpers

def seg (x : ℕ → ℕ) (k : ℕ) := List.ofFn (fun i : Fin k => x i)

theorem step (x : ℕ → ℕ) (k : ℕ) : seg x (k+1) = seg x k ++ [x k] := by
  unfold seg
  rw [List.ofFn_succ', List.concat_eq_append]
  rfl

theorem play (S : Q1) (P : Q2) : ∃ x, InBody S.val x ∧ InBody P.val x := by
  let T := {s : List ℕ // s ∈ S.val ∧ s ∈ P.val}
  have nextMove (s : T) : ∃ n : ℕ, s.val ++ [n] ∈ S.val ∧ s.val ++ [n] ∈ P.val := by
    by_cases h : s.val.length % 2 = 0
    · obtain ⟨n, hn⟩ := S.property.2.2.1 _ s.property.1 h
      exact ⟨n, hn, P.property.2.2.1 _ s.property.2 h n⟩
    · have h' : s.val.length % 2 = 1 := by omega
      obtain ⟨n, hn⟩ := P.property.2.2.2 _ s.property.2 h'
      exact ⟨n, S.property.2.2.2 _ s.property.1 h' n, hn⟩
  choose f hf using nextMove
  let seq : ℕ → T := Nat.rec ⟨[], S.property.1, P.property.1⟩
    (fun _ s => ⟨s.val ++ [f s], hf s⟩)
  let x := fun k => f (seq k)
  have he (k : ℕ) : seg x k = (seq k).val := by
    induction k with
    | zero => rfl
    | succ k ih => rw [step, ih]
  have mem (k : ℕ) : seg x k ∈ S.val ∧ seg x k ∈ P.val := by
    rw [he]
    exact (seq k).property
  exact ⟨x, fun k => (mem k).1, fun k => (mem k).2⟩

def follows (x : ℕ → ℕ) (b : ℕ) (s : List ℕ) : Prop :=
  ∀ k n : ℕ, k % 2 = b → seg x k ++ [n] <+: s → n = x k

theorem extend {x : ℕ → ℕ} {b : ℕ} {s : List ℕ} (h : follows x b s) (m : ℕ)
    (hm : s.length % 2 = b → s = seg x s.length → m = x s.length) :
    follows x b (s ++ [m]) := by
  intro k n hk hp
  by_cases hl : (seg x k ++ [n]).length ≤ s.length
  · apply h k n hk
    rw [List.prefix_iff_eq_take] at hp ⊢
    rwa [List.take_append_of_le_length hl] at hp
  · have he := hp.length_le
    have eq := hp.eq_of_length (by simp only [List.length_append, List.length_cons,
      List.length_nil] at he hl ⊢; omega)
    have len : k = s.length := by simp [seg] at he hl; omega
    subst k
    obtain ⟨hs, hn⟩ := List.append_inj eq (by simp [seg])
    exact (List.cons.inj hn).1.trans (hm hk hs.symm)

def cut (T : Set (List ℕ)) (x : ℕ → ℕ) (b : ℕ) :=
  {s ∈ T | follows x b s}

theorem root {T : Set (List ℕ)} {x : ℕ → ℕ} {b : ℕ} (h : [] ∈ T) :
    [] ∈ cut T x b := by
  refine ⟨h, ?_⟩
  intro k n _ hp
  have := hp.length_le
  simp at this

theorem closed {T : Set (List ℕ)} {x : ℕ → ℕ} {b : ℕ}
    (h : ∀ s t : List ℕ, t <+: s → s ∈ T → t ∈ T) :
    ∀ s t : List ℕ, t <+: s → s ∈ cut T x b → t ∈ cut T x b :=
  fun s t ht hs => ⟨h s t ht hs.1, fun k n hk hp => hs.2 k n hk (hp.trans ht)⟩

theorem move {T : Set (List ℕ)} {x : ℕ → ℕ} {b : ℕ} {s : List ℕ}
    (hx : InBody T x) (hs : s ∈ cut T x b) (h : ∃ n : ℕ, s ++ [n] ∈ T) :
    ∃ n : ℕ, s ++ [n] ∈ cut T x b := by
  by_cases e : s = seg x s.length
  · have hm : seg x (s.length + 1) ∈ T := hx _
    rw [step, ← e] at hm
    exact ⟨_, hm, extend hs.2 _ (fun _ _ => rfl)⟩
  · obtain ⟨n, hn⟩ := h
    exact ⟨n, hn, extend hs.2 n (fun _ he => (e he).elim)⟩

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_396109.main := by
  intro A p
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro h S hs P hp x hx hy
    exact h x (fun k => hs (hx k)) (fun k => hp (hy k))
  · exact fun h => h p.1 (Set.Subset.refl _) p.2 (Set.Subset.refl _)
  · intro h S hs P hp hw
    obtain ⟨x, hx, hy⟩ := play S P
    exact h x (fun k => hs (hx k)) (fun k => hp (hy k)) (hw x hx hy)
  · intro h x hx hy ha
    let S : Q1 := ⟨cut p.1.val x 0, root p.1.property.1, closed p.1.property.2.1,
      fun s hs he => move hx hs (p.1.property.2.2.1 s hs.1 he),
      fun s hs ho n => ⟨p.1.property.2.2.2 s hs.1 ho n,
        extend hs.2 n (by intro he; omega)⟩⟩
    let P : Q2 := ⟨cut p.2.val x 1, root p.2.property.1, closed p.2.property.2.1,
      fun s hs he n => ⟨p.2.property.2.2.1 s hs.1 he n,
        extend hs.2 n (by intro ho; omega)⟩,
      fun s hs ho => move hy hs (p.2.property.2.2.2 s hs.1 ho)⟩
    apply h S (fun _ hs => hs.1) P (fun _ hp => hp.1)
    intro y ys yp
    have eq (k : ℕ) : seg y k = seg x k := by
      induction k with
      | zero => rfl
      | succ k ih =>
        have hp : seg x k ++ [y k] <+: seg y (k+1) := by
          rw [step, ih]
        have e : y k = x k := by
          by_cases he : k % 2 = 0
          · exact (ys (k+1)).2 k _ he hp
          · exact (yp (k+1)).2 k _ (by omega) hp
        rw [step, step x, ih, e]
    have ey : y = x := by
      funext k
      have e := eq (k+1)
      rw [step, step x, eq k] at e
      simpa using e
    exact ey.symm ▸ ha
  · simp [dia1, dia2, L, W]
