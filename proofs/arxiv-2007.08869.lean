import OMAStatements.S_arxiv_2007_08869
import Mathlib

open MvPolynomial OMA.S_arxiv_2007_08869
noncomputable section

private abbrev u {V : Type*} (i : V) : V →₀ ℕ := Finsupp.single i 1
private def E {V : Type*} (G : SimpleGraph V) (U : Set V) : Set (V →₀ ℕ) := {s | ∃ i j, (G.Adj i j ∧ i ∈ U ∧ j ∈ U) ∧ s = u i + u j}
private lemma edge_repr {V : Type*} (K : Type*) [Field K] (G : SimpleGraph V) (U : Set V) : edgeIdeal K G U = Ideal.span ((fun s => monomial s (1:K)) '' E G U) := by
  have hm (i j : V) : monomial (u i + u j) (1:K) = X i * X j := by rw [monomial_add_single,pow_one]; rfl
  unfold edgeIdeal
  congr 1
  ext p
  constructor
  · rintro ⟨i,j,h,rfl⟩
    exact ⟨_, ⟨i,j,h,rfl⟩, hm i j⟩
  · rintro ⟨s,⟨i,j,h,rfl⟩,rfl⟩
    exact ⟨i,j,h,hm i j⟩

private lemma strip {V : Type*} {x : V} {a d : V →₀ ℕ} (h : a ≤ d + u x) (hz : a x = 0) : a ≤ d := by
  classical
  intro k
  by_cases hk : x = k
  · subst k; simp [hz]
  · simpa [u,Finsupp.single_apply,hk] using h k

theorem OMA.solution : type_of% @OMA.S_arxiv_2007_08869.main := by
  classical
  intro V K _ G x b
  let U := (insert x (G.neighborSet x))ᶜ
  change _ ↔ b ∈ edgeIdeal K G U ⊔ _
  have hn : (X (R:=K) '' G.neighborSet x) = (fun s => monomial s (1:K)) '' (u '' G.neighborSet x) := by rw [Set.image_image]; rfl
  rw [edge_repr,edge_repr,hn,← Ideal.span_union,← Set.image_union,mem_ideal_span_monomial_image,mem_ideal_span_monomial_image,support_mul_X]
  constructor
  · intro H d hd
    obtain ⟨s,⟨i,j,⟨hij,_,_⟩,rfl⟩,hs⟩ := H _ (Finset.mem_map_of_mem _ hd)
    change u i + u j ≤ d + u x at hs
    have hi : u i ≤ d + u x := le_trans (by simp) hs
    have hj : u j ≤ d + u x := le_trans (by simp) hs
    have nb : ∀ k, G.Adj x k → u k ≤ d + u x → ∃ s ∈ E G U ∪ (u '' G.neighborSet x), s ≤ d := by
      intro k hk h
      exact ⟨_,Or.inr ⟨k,hk,rfl⟩,strip h (by simp [u,hk.ne.symm])⟩
    by_cases ai : G.Adj x i
    · exact nb i ai hi
    by_cases aj : G.Adj x j
    · exact nb j aj hj
    have ix : i ≠ x := fun e => aj (e ▸ hij)
    have jx : j ≠ x := fun e => ai (e ▸ hij.symm)
    exact ⟨_, Or.inl ⟨i,j,⟨hij,by simp [U,ix,ai],by simp [U,jx,aj]⟩,rfl⟩,strip hs (by simp [u,ix,jx])⟩
  · intro H t ht
    obtain ⟨d,hd,rfl⟩ := Finset.mem_map.mp ht
    obtain ⟨s,hs,hle⟩ := H d hd
    change ∃ s ∈ E G Set.univ, s ≤ d + u x
    rcases hs with ⟨i,j,⟨hij,_,_⟩,rfl⟩ | ⟨k,hk,rfl⟩
    · exact ⟨_,⟨i,j,⟨hij,trivial,trivial⟩,rfl⟩,le_trans hle (by simp)⟩
    · exact ⟨_,⟨k,x,⟨(show G.Adj x k from hk).symm,trivial,trivial⟩,rfl⟩,add_le_add_left hle _⟩
