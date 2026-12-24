import OMAReductions.R_arxiv_2001_08705_R1
import Mathlib
open OMA.S_arxiv_2001_08705 Finset

private theorem spare {n k : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n)
    (p q : Position n k) (s : Finset (Fin n)) (D : Finset (Fin k))
    (fresh : ∀ y, y ∉ s → q.color y = p.color y)
    (legal : ∀ d ∈ D, LegalColor G p v d) (big : s.card < D.card) :
    ∃ d ∈ D, LegalColor G q v d := by
  have avail : ∃ d ∈ D, some d ∉ s.image q.color := by
    by_contra! h
    have le := card_le_card_of_injOn (s := D) (t := s.image q.color) some
      (fun i hi => h i hi) (fun _ _ _ _ eq => Option.some.inj eq)
    exact big.not_ge (le.trans card_image_le)
  obtain ⟨d,hd,miss⟩ := avail
  have ok (y) (h : p.color y ≠ some d) : q.color y ≠ some d := by
    by_cases hy : y ∈ s
    · exact fun he => miss (mem_image.mpr ⟨y,hy,he⟩)
    · rwa [fresh y hy]
  exact ⟨d,hd,ok _ (legal d hd).1,fun u hu => ok u ((legal d hd).2 u hu)⟩

theorem OMA.solution : OMA.R_arxiv_2001_08705_R1.H1 := by
  classical
  rintro n k r G p q T C s ⟨_,large,dis,free,f,inj,unique⟩ ⟨moved,stable⟩ small
  have pick : ∃ x ∈ C \ s, some (f x) ∉ s.image q.color := by
    by_contra! h
    have le := card_le_card_of_injOn (s := C \ s) (t := s.image q.color)
      (fun x => some (f x)) (fun i hi => h i hi)
      (fun _ ha _ hb eq => inj (mem_sdiff.mp ha).1 (mem_sdiff.mp hb).1 (Option.some.inj eq))
    have h' := le.trans card_image_le
    have bound : C.card ≤ (C \ s).card + s.card := card_le_card_sdiff_add_card
    omega
  obtain ⟨x,hx,miss⟩ := pick
  obtain ⟨cx,sx⟩ := mem_sdiff.mp hx
  obtain ⟨D,big,hd⟩ := free x (disjoint_left.mp dis cx)
  obtain ⟨c,hc,leg⟩ := spare G x p q s (D.erase (f x)) stable
    (fun d h => hd d (mem_erase.mp h).2) (by
      have : D.card - 1 ≤ (D.erase (f x)).card := pred_card_le_card_erase
      omega)
  have diff := (mem_erase.mp hc).1
  refine ⟨x,c,cx,fun h => sx (moved h),leg,?_⟩
  let z := OMA.S_arxiv_2001_08705.next q x c
  intro v
  by_cases hv : v ∈ T
  · have ok (y) (h : v = y ∨ G.Adj v y) : z.color y ≠ some (f x) := by
      by_cases hy : y = x
      · simpa [z,OMA.S_arxiv_2001_08705.next,hy] using diff
      · have e : q.color y ≠ some (f x) := by
          by_cases hys : y ∈ s
          · exact fun he => miss (mem_image.mpr ⟨y,hys,he⟩)
          · rw [stable y hys]
            exact unique x cx v hv y hy h
        simpa [z,OMA.S_arxiv_2001_08705.next,hy] using e
    exact ⟨f x,ok _ (Or.inl rfl),fun y h => ok _ (Or.inr h)⟩
  · obtain ⟨A,ha,la⟩ := free v hv
    have same (y) (hy : y ∉ insert x s) : z.color y = p.color y := by
      simp only [mem_insert,not_or] at hy
      simpa [z,OMA.S_arxiv_2001_08705.next,hy.1] using stable y hy.2
    obtain ⟨d,_,ok⟩ := spare G v p z _ A same la (by have := card_insert_le x s; omega)
    exact ⟨d,ok⟩
