import OMAStatements.S_mo_379594
import Mathlib
open OMA.S_mo_379594

def L2Cone (p : List ℕ) (k : ℕ) : Set (ℕ → ℕ) :=
  {x | (∀ i (hi : i < p.length), x i = p[i]) ∧ k ≤ x p.length}

def L2B (p : List ℕ) (k : ℕ) : Set (ℕ → ℕ) := (L2Cone p k)ᶜ

def L2A : Set (Set (ℕ → ℕ)) :=
  {S | ∀ x ∈ S, ∃ p k, x ∈ L2B p k ∧ L2B p k ⊆ S}

lemma L2_D (p q : List ℕ) (hpq : p ≠ q) : ∃ M : ℕ, ∀ k k', M ≤ k → M ≤ k' →
    ∀ z, z ∈ L2Cone p k → z ∉ L2Cone q k' := by
  refine ⟨q.getD p.length 0 + p.getD q.length 0 + 1, ?_⟩
  intro k k' hk hk' z ⟨hzp, hkz⟩ ⟨hzq, hk'z⟩
  rcases lt_trichotomy p.length q.length with h | h | h
  · have := hzq p.length h
    rw [List.getD_eq_getElem _ _ h] at hk
    omega
  · exact hpq (List.ext_getElem h (fun i h1 h2 => by rw [← hzp i h1, hzq i h2]))
  · have := hzp q.length h
    rw [List.getD_eq_getElem _ _ h] at hk'
    omega

lemma L2_L (S : Set (List ℕ × ℕ)) (hS : ∀ x : ℕ → ℕ, ∃ pk ∈ S, x ∈ L2B pk.1 pk.2) :
    (∃ a ∈ S, ∃ b ∈ S, ∀ z, z ∈ L2Cone a.1 a.2 → z ∉ L2Cone b.1 b.2) ∨
      ∃ p, ∀ m, ∃ k, m ≤ k ∧ (p, k) ∈ S := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨h1, h2⟩ := hcon
  have key : ∀ i, ∃ M, ∀ p k, (p, k) ∈ S → p.length = i → k ≤ M := by
    intro i
    by_cases e : ∃ q k0, (q, k0) ∈ S ∧ q.length = i
    · obtain ⟨q, k0, hq, hl⟩ := e
      obtain ⟨m, hm⟩ := h2 q
      refine ⟨m, fun p k hp hpl => ?_⟩
      obtain ⟨z, hz1, hz2⟩ := h1 _ hp _ hq
      have hpq : p = q := List.ext_getElem (by omega) (fun j a b => by
        rw [← hz1.1 j a, hz2.1 j b])
      subst hpq
      by_contra hk
      exact hm k (by omega) hp
    · exact ⟨0, fun p k hp hpl => absurd ⟨p, k, hp, hpl⟩ e⟩
  choose M hM using key
  classical
  let x : ℕ → ℕ := fun i =>
    if h : ∃ p k, (p, k) ∈ S ∧ i < p.length then (Classical.choose h).getD i 0 else M i
  have hx : ∀ pk ∈ S, x ∈ L2Cone pk.1 pk.2 := by
    rintro ⟨p, k⟩ hp
    constructor
    · intro i hi
      have h : ∃ p k, (p, k) ∈ S ∧ i < p.length := ⟨p, k, hp, hi⟩
      show (if h : ∃ p k, (p, k) ∈ S ∧ i < p.length then (Classical.choose h).getD i 0 else M i) = _
      rw [dif_pos h]
      obtain ⟨k', hp', hi'⟩ := Classical.choose_spec h
      obtain ⟨z, hz1, hz2⟩ := h1 _ hp _ hp'
      rw [List.getD_eq_getElem _ _ hi', ← hz2.1 i hi', hz1.1 i hi]
    · show k ≤ (if h : ∃ p' k', (p', k') ∈ S ∧ p.length < p'.length then
        (Classical.choose h).getD p.length 0 else M p.length)
      by_cases h : ∃ p' k', (p', k') ∈ S ∧ p.length < p'.length
      · rw [dif_pos h]
        obtain ⟨k', hp', hi'⟩ := Classical.choose_spec h
        obtain ⟨z, hz1, hz2⟩ := h1 _ hp _ hp'
        rw [List.getD_eq_getElem _ _ hi', ← hz2.1 _ hi']
        exact hz1.2
      · rw [dif_neg h]
        exact hM p.length p k hp rfl
  obtain ⟨pk, hpk, hxB⟩ := hS x
  exact hxB (hx pk hpk)

lemma L2_closed : ∀ T : Set (Set (ℕ → ℕ)), T ⊆ L2A → ⋃₀ T ∈ L2A := by
  intro T hT x ⟨W, hW, hxW⟩
  obtain ⟨p, k, h1, h2⟩ := hT hW x hxW
  exact ⟨p, k, h1, h2.trans (Set.subset_sUnion_of_mem hW)⟩

lemma L2_sfin : SFin L2A := by
  intro U hU
  classical
  let S : ℕ → Set (List ℕ × ℕ) := fun n => {pk | ∃ W ∈ U n, L2B pk.1 pk.2 ⊆ W}
  have hS : ∀ n x, ∃ pk ∈ S n, x ∈ L2B pk.1 pk.2 := by
    intro n x
    have : x ∈ ⋃₀ U n := by rw [(hU n).2]; trivial
    obtain ⟨W, hW, hxW⟩ := this
    obtain ⟨p, k, h1, h2⟩ := (hU n).1 hW x hxW
    exact ⟨(p, k), ⟨W, hW, h2⟩, h1⟩
  by_cases hA : ∃ n, ∃ a ∈ S n, ∃ b ∈ S n, ∀ z, z ∈ L2Cone a.1 a.2 → z ∉ L2Cone b.1 b.2
  · obtain ⟨n, a, ⟨W, hW, hWs⟩, b, ⟨W', hW', hWs'⟩, hab⟩ := hA
    refine ⟨fun m => if m = n then {W, W'} else ∅, fun m => ?_, ?_⟩
    · by_cases hm : m = n
      · subst hm
        simp only [if_true]
        refine ⟨?_, Set.toFinite _⟩
        intro w hw
        rcases hw with rfl | rfl
        · exact hW
        · exact hW'
      · simp [hm]
    · apply Set.eq_univ_of_forall
      intro x
      by_cases hx : x ∈ L2Cone a.1 a.2
      · have hxb : x ∈ L2B b.1 b.2 := hab x hx
        exact ⟨W', Set.mem_iUnion.2 ⟨n, by simp⟩, hWs' hxb⟩
      · have hxb : x ∈ L2B a.1 a.2 := hx
        exact ⟨W, Set.mem_iUnion.2 ⟨n, by simp⟩, hWs hxb⟩
  · push_neg at hA
    have hP : ∀ n, ∃ p, ∀ m, ∃ k, m ≤ k ∧ (p, k) ∈ S n := by
      intro n
      rcases L2_L (S n) (hS n) with ⟨a, ha, b, hb, hab⟩ | h
      · obtain ⟨z, h1, h2⟩ := hA n a ha b hb
        exact absurd h2 (hab z h1)
      · exact h
    choose P hP using hP
    by_cases hne : ∃ n m, P n ≠ P m
    · obtain ⟨n, m, hnm⟩ := hne
      obtain ⟨M, hM⟩ := L2_D _ _ hnm
      obtain ⟨k, hk, W, hW, hWs⟩ := hP n M
      obtain ⟨k', hk', W', hW', hWs'⟩ := hP m M
      have hnm' : n ≠ m := fun h => hnm (by rw [h])
      refine ⟨fun j => if j = n then {W} else if j = m then {W'} else ∅, fun j => ?_, ?_⟩
      · by_cases hj : j = n
        · subst hj
          simp only [if_true]
          exact ⟨by simpa using hW, Set.toFinite _⟩
        · by_cases hj2 : j = m
          · subst hj2
            simp only [hj, if_false, if_true]
            exact ⟨by simpa using hW', Set.toFinite _⟩
          · simp [hj, hj2]
      · apply Set.eq_univ_of_forall
        intro x
        by_cases hx : x ∈ L2Cone (P n) k
        · have hxb : x ∈ L2B (P m) k' := hM k k' hk hk' x hx
          exact ⟨W', Set.mem_iUnion.2 ⟨m, by simp [hnm'.symm]⟩, hWs' hxb⟩
        · have hxb : x ∈ L2B (P n) k := hx
          exact ⟨W, Set.mem_iUnion.2 ⟨n, by simp⟩, hWs hxb⟩
    · push_neg at hne
      have hk : ∀ n, ∃ k, n ≤ k ∧ ∃ W ∈ U n, L2B (P n) k ⊆ W := fun n => hP n n
      choose k hkn hkW using hk
      choose W hWU hWsub using hkW
      refine ⟨fun n => {W n}, fun n => ⟨by simpa using hWU n, Set.toFinite _⟩, ?_⟩
      apply Set.eq_univ_of_forall
      intro x
      have hl : P (x (P 0).length + 1) = P 0 := hne _ 0
      have hxb : x ∈ L2B (P (x (P 0).length + 1)) (k (x (P 0).length + 1)) := by
        intro hx
        have h2 := hx.2
        rw [hl] at h2
        have := hkn (x (P 0).length + 1)
        omega
      exact ⟨W _, Set.mem_iUnion.2 ⟨x (P 0).length + 1, by simp⟩, hWsub _ hxb⟩

noncomputable def L2bnd (p : List ℕ) (V : Set (Set (ℕ → ℕ))) : ℕ := sSup {k | L2B p k ∈ V} + 1

noncomputable def L2pref (l : List (Set (Set (ℕ → ℕ)))) : List ℕ :=
  l.foldl (fun p V => p ++ [L2bnd p V]) []

lemma L2_pref_append (l : List (Set (Set (ℕ → ℕ)))) (V : Set (Set (ℕ → ℕ))) :
    L2pref (l ++ [V]) = L2pref l ++ [L2bnd (L2pref l) V] := by
  simp [L2pref, List.foldl_append]

lemma L2_lt (p : List ℕ) (k k' : ℕ) (h : k < k') : L2B p k ≠ L2B p k' := by
  intro heq
  let x : ℕ → ℕ := fun i => if hi : i < p.length then p[i] else if i = p.length then k else 0
  have hx1 : ∀ i (hi : i < p.length), x i = p[i] := by
    intro i hi; simp [x, hi]
  have hx2 : x p.length = k := by simp [x]
  have h1 : x ∈ L2Cone p k := ⟨hx1, by rw [hx2]⟩
  have h2 : x ∉ L2Cone p k' := fun hh => by have := hh.2; rw [hx2] at this; omega
  have : x ∈ L2B p k' := h2
  rw [← heq] at this
  exact this h1

lemma L2_inj (p : List ℕ) : Function.Injective (L2B p) := by
  intro k k' h
  rcases lt_trichotomy k k' with hh | hh | hh
  · exact absurd h (L2_lt p k k' hh)
  · exact hh
  · exact absurd h.symm (L2_lt p k' k hh)

lemma L2_bnd_gt (p : List ℕ) (V : Set (Set (ℕ → ℕ))) (hV : V.Finite) (k : ℕ)
    (hk : L2B p k ∈ V) : k < L2bnd p V := by
  have hb : BddAbove {k | L2B p k ∈ V} :=
    (Set.Finite.preimage (fun a _ b _ h => L2_inj p h) hV).bddAbove
  have := le_csSup hb hk
  unfold L2bnd
  omega

lemma L2_oneWins : OneWins L2A := by
  refine ⟨fun l => {W | ∃ k, W = L2B (L2pref l) k}, fun l => ⟨?_, ?_⟩, ?_⟩
  · rintro W ⟨k, rfl⟩ x hx
    exact ⟨_, _, hx, subset_rfl⟩
  · apply Set.eq_univ_of_forall
    intro x
    refine ⟨L2B (L2pref l) (x (L2pref l).length + 1), ⟨_, rfl⟩, ?_⟩
    intro hx
    have := hx.2
    omega
  · intro V hV
    let y : ℕ → ℕ := fun i => L2bnd (L2pref ((List.range i).map V)) (V i)
    have hp : ∀ n, L2pref ((List.range n).map V) = (List.range n).map y := by
      intro n
      induction n with
      | zero => simp [L2pref]
      | succ n ih =>
        rw [List.range_succ, List.map_append, List.map_append, List.map_singleton, List.map_singleton, L2_pref_append, ih]
        have : y n = L2bnd ((List.range n).map y) (V n) := by
          show L2bnd (L2pref ((List.range n).map V)) (V n) = _
          rw [ih]
        simp [this]
    intro hy
    have hyU : y ∈ ⋃₀ ⋃ n, V n := by rw [hy]; trivial
    obtain ⟨W, hW, hyW⟩ := hyU
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hW
    obtain ⟨hsub, hfin⟩ := hV n
    obtain ⟨k, hk⟩ := hsub hn
    subst hk
    rw [hp n] at hyW hn
    apply hyW
    refine ⟨?_, ?_⟩
    · intro i hi
      simp
    · have := L2_bnd_gt _ _ hfin k hn
      have h2 : y n = L2bnd ((List.range n).map y) (V n) := by
        show L2bnd (L2pref ((List.range n).map V)) (V n) = _
        rw [hp n]
      simp
      omega

theorem OMA.solution : type_of% @OMA.S_mo_379594.main := by
  refine ⟨ℕ → ℕ, L2A, L2_closed, L2_oneWins, L2_sfin⟩
