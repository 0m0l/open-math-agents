import OMAStatements.S_arxiv_2605_04783
import Mathlib

open OMA.S_arxiv_2605_04783

namespace OMA.P_arxiv_2605_04783

lemma deg_eq {k : ℕ} (u : V k) : deg u = k - 1 := by
  unfold deg adj
  have : (Finset.univ.filter (fun v : V k => u.1 = v.1 ∧ u.2 ≠ v.2)) =
      (Finset.univ.erase u.2).image (fun y => (u.1, y)) := by
    ext ⟨i, y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_erase,
      Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, hy⟩; exact ⟨y, ⟨fun h => hy h.symm, trivial⟩, rfl, rfl⟩
    · rintro ⟨z, ⟨hz, -⟩, rfl, rfl⟩; exact ⟨rfl, fun h => hz h.symm⟩
  rw [this, Finset.card_image_of_injective _ (fun y z h => by simpa using h)]
  simp

lemma nu_zero_of {k : ℕ} (S : Finset (V k)) (h : nu S = 0) (u v : V k) (hu : u ∈ S) (hv : v ∈ S)
    (huv : adj u v) : False := by
  have hm : IsMatchingIn S {(u, v)} := by
    refine ⟨?_, ?_⟩
    · intro e he; rw [Finset.mem_singleton] at he; subst he; exact ⟨hu, hv, huv⟩
    · intro e he f hf hef
      rw [Finset.mem_singleton] at he hf; subst he; subst hf; exact absurd rfl hef
  have : ({(u, v)} : Finset (V k × V k)).card ≤ nu S := by
    classical
    unfold nu
    exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hm⟩)
  rw [h, Finset.card_singleton] at this
  omega

lemma nu_eq_zero {k : ℕ} (S : Finset (V k)) (h : ∀ u ∈ S, ∀ v ∈ S, ¬ adj u v) : nu S = 0 := by
  classical
  unfold nu
  apply Nat.eq_zero_of_le_zero
  apply Finset.sup_le
  intro M hM
  rw [Finset.mem_filter] at hM
  rw [Nat.le_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro e he
  obtain ⟨h1, h2, h3⟩ := hM.2.1 e he
  exact h e.1 h1 e.2 h2 h3

end OMA.P_arxiv_2605_04783

open OMA.P_arxiv_2605_04783 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2605_04783.main := by
  intro k hk _
  refine ⟨fun R hR => ?_, ?_⟩
  · have hA : ∀ a b b' : V k, (a, b) ∈ R → (a, b') ∈ R → b.1 = b'.1 → b = b' := by
      intro a b b' hb hb' h1
      by_contra hne
      have h0 : nu (NA R a) = 0 := by have := hR.1 a; rw [deg_eq] at this; omega
      refine nu_zero_of (NA R a) h0 b b' ?_ ?_ ⟨h1, fun h2 => hne (Prod.ext h1 h2)⟩
      · exact Finset.mem_image.2 ⟨(a, b), Finset.mem_filter.2 ⟨hb, rfl⟩, rfl⟩
      · exact Finset.mem_image.2 ⟨(a, b'), Finset.mem_filter.2 ⟨hb', rfl⟩, rfl⟩
    have hB : ∀ a a' b : V k, (a, b) ∈ R → (a', b) ∈ R → a.1 = a'.1 → a = a' := by
      intro a a' b ha ha' h1
      by_contra hne
      have h0 : nu (NB R b) = 0 := by have := hR.2 b; rw [deg_eq] at this; omega
      refine nu_zero_of (NB R b) h0 a a' ?_ ?_ ⟨h1, fun h2 => hne (Prod.ext h1 h2)⟩
      · exact Finset.mem_image.2 ⟨(a, b), Finset.mem_filter.2 ⟨ha, rfl⟩, rfl⟩
      · exact Finset.mem_image.2 ⟨(a', b), Finset.mem_filter.2 ⟨ha', rfl⟩, rfl⟩
    refine ⟨hA, hB, ?_⟩
    have hinj : Set.InjOn (fun p : V k × V k => (p.1, p.2.1)) R := by
      rintro ⟨a, b⟩ hp ⟨a', b'⟩ hp' he
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, h2⟩ := he
      rw [hA a b b' hp hp' h2]
    have := Finset.card_le_card_of_injOn (fun p : V k × V k => (p.1, p.2.1)) (t := Finset.univ)
      (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) hinj
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at this
    linarith
  · refine ⟨Finset.univ.filter (fun p : V k × V k => p.1.2 = p.2.2), ⟨?_, ?_⟩, ?_⟩
    · intro a
      rw [deg_eq, nu_eq_zero]
      · simp
      intro u hu v hv huv
      simp only [NA, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
      obtain ⟨p, ⟨h1, h1'⟩, rfl⟩ := hu
      obtain ⟨q, ⟨h2, h2'⟩, rfl⟩ := hv
      exact huv.2 (by rw [← h1, ← h2, h1', h2'])
    · intro b
      rw [deg_eq, nu_eq_zero]
      · simp
      intro u hu v hv huv
      simp only [NB, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
      obtain ⟨p, ⟨h1, h1'⟩, rfl⟩ := hu
      obtain ⟨q, ⟨h2, h2'⟩, rfl⟩ := hv
      exact huv.2 (by rw [h1, h2, h1', h2'])
    · have : Finset.univ.filter (fun p : V k × V k => p.1.2 = p.2.2) =
          (Finset.univ : Finset (Fin 2 × Fin 2 × Fin k)).image (fun t => ((t.1, t.2.2), (t.2.1, t.2.2))) := by
        ext ⟨⟨i, x⟩, ⟨j, y⟩⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq,
          Prod.exists]
        constructor
        · rintro rfl; exact ⟨i, j, x, ⟨rfl, rfl⟩, rfl, rfl⟩
        · rintro ⟨i', j', x', ⟨rfl, rfl⟩, rfl, rfl⟩; rfl
      rw [this, Finset.card_image_of_injective]
      · simp; ring
      · rintro ⟨i, j, x⟩ ⟨i', j', x'⟩ h
        simp only [Prod.mk.injEq] at h
        obtain ⟨⟨rfl, rfl⟩, rfl, -⟩ := h
        rfl
