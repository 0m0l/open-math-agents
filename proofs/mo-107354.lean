import OMAStatements.S_mo_107354
import Mathlib

open Set OMA.S_mo_107354

private abbrev C := ℕ → Bool

private def cubeFlip (a : C) : C ≃ₜ C where
  toFun f i := xor (a i) (f i)
  invFun f i := xor (a i) (f i)
  left_inv f := by simp_all
  right_inv f := by simp_all
  continuous_toFun := continuous_pi fun i => (continuous_of_discreteTopology (f := xor (a i))).comp (continuous_apply i)
  continuous_invFun := continuous_pi fun i => (continuous_of_discreteTopology (f := xor (a i))).comp (continuous_apply i)

private lemma stage (U : ℕ → Set C) (ho : ∀ i, IsOpen (U i)) (hd : ∀ i, Dense (U i)) (k s : ℕ) :
    ∃ t > s, ∃ g : C, ∀ f : C, (∀ i ∈ Ico s t, f i = g i) → ∀ j ≤ k, f ∈ U j := by
  classical
  let a (v : Fin s → Bool) : C := fun i => if h : i < s then v ⟨i,h⟩ else false
  let V (v : Fin s → Bool) (j : Fin (k+1)) := (cubeFlip (a v)) ⁻¹' U j
  have d : Dense (⋂ v, ⋂ j, V v j) := dense_iInter_of_isOpen (fun v => isOpen_iInter_of_finite fun j => (ho j).preimage (cubeFlip (a v)).continuous) (fun v => dense_iInter_of_isOpen (fun j => (ho j).preimage (cubeFlip (a v)).continuous) (fun j => (hd j).preimage (cubeFlip (a v)).isOpenMap))
  obtain ⟨g,hg⟩ := d.nonempty
  have op : IsOpen (⋂ v, ⋂ j, V v j) := isOpen_iInter_of_finite fun v => isOpen_iInter_of_finite fun j => (ho j).preimage (cubeFlip (a v)).continuous
  obtain ⟨F,u,hu,hsub⟩ := isOpen_pi_iff.mp op g hg
  refine ⟨max s (F.sup id) + 1, by omega, g, ?_⟩
  intro f hf j hj
  let v : Fin s → Bool := fun i => xor (f i) (g i)
  have hh : cubeFlip (a v) f ∈ (F : Set ℕ).pi u := by
    intro i hi
    have eqn : cubeFlip (a v) f i = g i := by
      change xor (if h : i < s then v ⟨i,h⟩ else false) (f i) = g i
      split <;> rename_i h
      · dsimp [v]; cases f i <;> cases g i <;> rfl
      · have hb : i ≤ F.sup id := Finset.le_sup (f := id) hi
        simpa using hf i ⟨by omega, by omega⟩
    rw [eqn]; exact (hu i hi).2
  have h := mem_iInter.mp (mem_iInter.mp (hsub hh) v) (⟨j,by omega⟩ : Fin (k+1))
  change cubeFlip (a v) (cubeFlip (a v) f) ∈ U j at h
  have e : cubeFlip (a v) (cubeFlip (a v) f) = f := (cubeFlip (a v)).left_inv f
  rwa [e] at h

private lemma partition (S : Set C) (hm : IsMeagre S) : ∃ p : ℕ → ℕ, p 0 = 0 ∧ StrictMono p ∧ ∀ B : Set ℕ, (∀ M, ∃ m ≥ M, block p m ⊆ B) → ∃ f : C, f ∉ S ∧ {i | f i = true} ⊆ B := by
  classical
  obtain ⟨T,ho,hd,hc,hT⟩ := mem_residual_iff.mp hm
  obtain ⟨U,hU⟩ := (hc.insert (univ : Set C)).exists_eq_range (insert_nonempty _ _)
  have memU (i : ℕ) : U i ∈ insert univ T := hU ▸ mem_range_self i
  have op (i) : IsOpen (U i) := by rcases mem_insert_iff.mp (memU i) with h|h; rw [h]; exact isOpen_univ; exact ho _ h
  have de (i) : Dense (U i) := by rcases mem_insert_iff.mp (memU i) with h|h; rw [h]; exact dense_univ; exact hd _ h
  choose t ht g hg using stage U op de
  let p : ℕ → ℕ := fun n => Nat.rec 0 (fun k s => t k s) n
  have hs (k) : p (k+1) = t k (p k) := rfl
  have hp : StrictMono p := strictMono_nat_of_lt_succ fun k => ht k (p k)
  refine ⟨p,rfl,hp,?_⟩
  intro B hB
  let f : C := fun i => if h : ∃ k, i ∈ block p k ∧ block p k ⊆ B then g h.choose (p h.choose) i else false
  refine ⟨f, ?_, ?_⟩
  · apply hT
    intro W hW
    have : W ∈ range U := hU ▸ mem_insert_of_mem _ hW
    obtain ⟨j,rfl⟩ := this
    obtain ⟨m,hm,hb⟩ := hB j
    apply hg m (p m) f _ j hm
    intro i hi
    have hi' : i ∈ block p m := hi
    have H : ∃ k, i ∈ block p k ∧ block p k ⊆ B := ⟨m,hi',hb⟩
    dsimp [f]; rw [dif_pos H]
    have hh := H.choose_spec.1
    change p H.choose ≤ i ∧ i < p (H.choose+1) at hh
    change p m ≤ i ∧ i < p (m+1) at hi'
    have eqn : H.choose = m := by
      apply le_antisymm <;> by_contra! h
      · have := hp.monotone (show m+1 ≤ H.choose by omega); omega
      · have := hp.monotone (show H.choose+1 ≤ m by omega); omega
    rw [eqn]
  · intro i hi
    change f i = true at hi
    dsimp [f] at hi
    split at hi <;> rename_i H
    · exact H.choose_spec.2 H.choose_spec.1
    · contradiction

theorem OMA.solution : type_of% @OMA.S_mo_107354.main := by
  intro I J hI hJ
  obtain ⟨p,hp,hps,hPI⟩ := partition _ hI
  obtain ⟨q,hq,hqs,hQ⟩ := partition _ (isMeagre_iUnion hJ)
  refine ⟨p,q,hp,hq,hps,hqs,?_⟩
  intro A hA hin
  have H : ∀ M, ∃ m ≥ M, block p m ⊆ largeRows J A := by
    intro M
    obtain ⟨m,hm,h⟩ := hA M
    refine ⟨m,hm,?_⟩
    intro x hx hrow
    obtain ⟨f,hf,hs⟩ := hQ {y | (x,y) ∈ A} (by
      intro N; obtain ⟨n,hn,ha⟩ := h N; exact ⟨n,hn,fun y hy => ha ⟨hx,hy⟩⟩)
    exact hf (mem_iUnion.mpr ⟨x,(J x).lower hs hrow⟩)
  obtain ⟨f,hf,hs⟩ := hPI _ H
  exact hf (I.lower hs hin)
