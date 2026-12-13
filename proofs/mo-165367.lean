import OMAStatements.S_mo_165367

open OMA.S_mo_165367

namespace KnotShortcut

private abbrev Lower {k : ℕ} (g : Gauss k) := {i // i < g.partner i}

private noncomputable def numbering {k : ℕ} (g : Gauss k) : Lower g ≃ Fin k := by
  classical
  apply Fintype.equivFinOfCardEq
  let e : Lower g ≃ {i // ¬ i < g.partner i} := {
    toFun := fun i => ⟨g.partner i, by rw [g.partner_invol]; exact not_lt.mpr i.property.le⟩
    invFun := fun i => ⟨g.partner i, by
      rw [g.partner_invol]
      exact lt_of_le_of_ne (le_of_not_gt i.property) (g.partner_ne i)⟩
    left_inv := fun i => Subtype.ext (g.partner_invol i)
    right_inv := fun i => Subtype.ext (g.partner_invol i) }
  have h := Fintype.card_congr e
  have h' := Fintype.card_subtype_compl (fun i => i < g.partner i)
  change Fintype.card {i // i < g.partner i} = k
  change Fintype.card {i // i < g.partner i} = _ at h
  simp only [Fintype.card_fin] at *
  omega

private def rep {k : ℕ} (g : Gauss k) (i : Fin (2*k)) : Lower g :=
  if h : i < g.partner i then ⟨i,h⟩ else
    ⟨g.partner i, by rw [g.partner_invol]; exact lt_of_le_of_ne (le_of_not_gt h) (g.partner_ne i)⟩

private theorem rep_partner {k : ℕ} (g : Gauss k) (i : Fin (2*k)) :
    rep g (g.partner i) = rep g i := by
  apply Subtype.ext
  by_cases h : i < g.partner i
  · simp [rep,g.partner_invol,h,not_lt.mpr h.le]
  · have h' : g.partner i < i := lt_of_le_of_ne (le_of_not_gt h) (g.partner_ne i)
    simp [rep,g.partner_invol,h,h']

private theorem same_rep {k : ℕ} (g : Gauss k) (i j : Fin (2*k))
    (h : rep g i = rep g j) : i = j ∨ g.partner i = j := by
  have hv := congrArg Subtype.val h
  by_cases a : i < g.partner i <;> by_cases b : j < g.partner j <;>
    simp [rep,a,b] at hv
  · exact Or.inl hv
  · exact Or.inr (by rw [hv,g.partner_invol])
  · exact Or.inr hv
  · exact Or.inl (by simpa only [g.partner_invol] using congrArg g.partner hv)

private noncomputable def labels {k : ℕ} (g : Gauss k) (hk : 0 < k) : Lower g ≃ Fin k :=
  let first : Fin (2*k) := ⟨0,by omega⟩
  (numbering g).trans (Equiv.swap (numbering g (rep g first)) ⟨0,hk⟩)

private noncomputable def word {k : ℕ} (g : Gauss k) (hk : 0 < k)
    (i : Fin (2*k)) : Fin k × Bool :=
  let j := labels g hk (rep g i)
  (j, if i < g.partner i then g.sgn j else g.above j)

private theorem word_first {k : ℕ} (g : Gauss k) (hk : 0 < k) :
    (word g hk ⟨0,by omega⟩).1.val = 0 := by simp [word,labels]

private theorem word_injective {k : ℕ} (hk : 0 < k) :
    Function.Injective (fun g : Gauss k => word g hk) := by
  intro g h eq
  have lab (i : Fin (2*k)) : labels g hk (rep g i) = labels h hk (rep h i) :=
    congrArg Prod.fst (congrFun eq i)
  have partners (i : Fin (2*k)) : g.partner i = h.partner i := by
    have r : rep h i = rep h (g.partner i) := (labels h hk).injective (by
      rw [← lab,← lab,rep_partner])
    rcases same_rep h i (g.partner i) r with he | he
    · exact (g.partner_ne i he.symm).elim
    · exact he.symm
  cases g with | mk gp gi gn gs ga =>
    cases h with | mk hp hi hn hs ha =>
      simp only at partners
      obtain rfl : gp = hp := funext partners
      let base : Gauss k := ⟨gp,gi,gn,gs,ga⟩
      have bits (i : Fin (2*k)) := congrArg Prod.snd (congrFun eq i)
      have sign_eq : gs = hs := by
        funext j
        obtain ⟨⟨i,il⟩, hj⟩ := (labels base hk).surjective j
        have il' : i < gp i := il
        simpa [word,rep,il',← hj,base,labels,numbering] using bits i
      have above_eq : ga = ha := by
        funext j
        obtain ⟨⟨i,il⟩, hj⟩ := (labels base hk).surjective j
        have il' : i < gp i := il
        have rev : ¬ gp i < i := not_lt.mpr il'.le
        simpa [word,rep,gi,rev,il',← hj,base,labels,numbering] using bits (gp i)
      cases sign_eq
      cases above_eq
      rfl

private theorem erase_loops {α : Type*} {R : α → α → Prop} (s : List α) (h : s.IsChain R) :
    ∃ t : List α, t.IsChain R ∧ t.head? = s.head? ∧ t.getLast? = s.getLast? ∧
      t.Nodup ∧ ∀ a ∈ t, a ∈ s := by
  classical
  induction s with
  | nil => exact ⟨[],by simp⟩
  | cons a s ih =>
    obtain ⟨t, ht, hf, hl, hn, hm⟩ := ih h.tail
    by_cases ha : a ∈ t
    · obtain ⟨u,v,eq⟩ := List.append_of_mem ha
      subst t
      refine ⟨a :: v,ht.right_of_append,by simp,?_,List.nodup_append.mp hn |>.2.1,?_⟩
      · have hs : s ≠ [] := by
          rintro rfl
          simp at hl
        rw [List.getLast?_cons_of_ne_nil hs,← hl,List.getLast?_append_of_ne_nil _ (by simp)]
      · intro x hx
        exact List.mem_cons_of_mem _ (hm x (List.mem_append_right _ hx))
    · refine ⟨a :: t,List.isChain_cons.mpr ⟨?_,ht⟩,by simp,?_,List.nodup_cons.mpr ⟨ha,hn⟩,?_⟩
      · simpa [hf] using (List.isChain_cons.mp h).1
      · cases t <;> cases s <;> simp_all
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hm'
        · simp
        · exact List.mem_cons_of_mem _ (hm x hm')

private theorem zero_unique (d e : Diagram) (hd : d.crossings = 0) (he : e.crossings = 0) :
    d = e := by
  cases d with | mk d g =>
    cases e with | mk e h =>
      change d = 0 at hd
      change e = 0 at he
      subst d
      subst e
      cases g
      cases h
      congr <;> funext i <;> exact Fin.elim0 i

private theorem small_edges {a b : Diagram} (h : ReidemeisterStep a b)
    (ha : a.crossings ≤ 1) (hb : b.crossings ≤ 1) : a.crossings + b.crossings = 1 := by
  unfold ReidemeisterStep Nat.dist at h
  omega

private theorem small_path (t : List Diagram) (ht : t.IsChain ReidemeisterStep) (hn : t.Nodup)
    (hb : ∀ d ∈ t, d.crossings ≤ 1) : t.length ≤ 3 := by
  match t with
  | [] | [_] | [_,_] | [_,_,_] => simp
  | a :: b :: c :: d :: v =>
    have ab := small_edges ht.rel (hb a (by simp)) (hb b (by simp))
    have bc := small_edges ht.tail.rel (hb b (by simp)) (hb c (by simp))
    have cd := small_edges ht.tail.tail.rel (hb c (by simp)) (hb d (by simp))
    by_cases az : a.crossings = 0
    · have ac := zero_unique a c az (by omega)
      exact False.elim ((List.nodup_cons.mp hn).1 (by simp [ac]))
    · have bd := zero_unique b d (by omega) (by omega)
      exact False.elim ((List.nodup_cons.mp (List.nodup_cons.mp hn).2).1 (by simp [bd]))

private abbrev Bounded (K : ℕ) := {d : Diagram // d.crossings ≤ K}

private noncomputable def cell {K : ℕ} (large : 2 ≤ K) (d : Bounded K) (i : Fin (2*K)) :
    Fin K × Bool :=
  if hi : i.val < 2*d.val.crossings then
    let w := word d.val.data (by omega) ⟨i.val, hi⟩
    (⟨w.1.val,lt_of_lt_of_le w.1.isLt d.property⟩,w.2)
  else (⟨1,by omega⟩,false)

private noncomputable def encode {K : ℕ} (large : 2 ≤ K) (d : Bounded K) (i : Fin (2*K)) :
    Fin K × Bool :=
  let w := cell large d i
  if i.val = 0 then (⟨d.val.crossings - 1, by have := d.property; omega⟩,w.2) else w

private theorem enc_inj {K : ℕ} (large : 2 ≤ K) : Function.Injective (encode large) := by
  rintro ⟨⟨k,g⟩,hk⟩ ⟨⟨l,h⟩,hl⟩ eq
  change k ≤ K at hk
  change l ≤ K at hl
  have tag := congrArg (fun w => w.1.val) (congrFun eq ⟨0,by omega⟩)
  simp only [encode] at tag
  change k-1 = l-1 at tag
  have second := congrArg (fun w => w.1.val) (congrFun eq ⟨1,by omega⟩)
  have sizes : k = l := by
    by_contra ne
    have one : (k=0 ∧ l=1) ∨ (k=1 ∧ l=0) := by omega
    rcases one with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      simp [encode,cell,word] at second
  subst l
  by_cases kz : k = 0
  · exact Subtype.ext (zero_unique _ _ kz kz)
  have kp : 0 < k := by omega
  have words : word g kp = word h kp := by
    funext i
    let j : Fin (2*K) := ⟨i.val,by have := i.isLt; omega⟩
    have same := congrFun eq j
    have inside : j.val < 2*k := i.isLt
    by_cases z : i.val = 0
    · have iz : i = ⟨0,by omega⟩ := Fin.ext z
      refine Prod.ext (Fin.ext (by rw [iz,word_first,word_first])) ?_
      have bits := congrArg Prod.snd same
      rw [iz]
      simpa [encode,cell,j,z,kp] using bits
    · have letters := congrArg (fun w => w.1.val) same
      have bits := congrArg Prod.snd same
      exact Prod.ext (Fin.ext (by simpa [encode,cell,j,z,i.isLt] using letters))
        (by simpa [encode,cell,j,z,i.isLt] using bits)
  have equal := word_injective kp words
  cases equal
  rfl

private theorem bounded_length {K : ℕ} (large : 2 ≤ K) (t : List Diagram) (hn : t.Nodup)
    (hb : ∀ d ∈ t, d.crossings ≤ K) : t.length ≤ (2*K)^(2*K) := by
  let pick (i : Fin t.length) : Bounded K := ⟨t[i.val],hb _ (List.getElem_mem _)⟩
  have inject : Function.Injective pick := by
    intro i j h
    apply Fin.ext
    exact (List.Nodup.getElem_inj_iff hn).mp (congrArg Subtype.val h)
  have bound := Fintype.card_le_of_injective _ ((enc_inj large).comp inject)
  simpa [Fintype.card_fun,Fintype.card_prod,Nat.mul_comm] using bound

end KnotShortcut

open KnotShortcut OMA.S_mo_165367

/-- Erase repeated diagrams and encode a diagram with at most K crossings by
a word of length 2K over an alphabet of size 2K. -/
theorem OMA.solution : type_of% @OMA.S_mo_165367.main := by
  intro K s steps bounded
  have edge : s.IsChain (fun a b => ReidemeisterStep a b ∧ Consecutive s a b) := by
    rw [List.isChain_iff_getElem] at steps ⊢
    intro i hi
    refine ⟨steps i hi,i,?_,?_⟩ <;> simp [hi,show i < s.length by omega]
  obtain ⟨t,chain,head,last,distinct,sub⟩ := erase_loops s edge
  have step := chain.imp (fun _ _ h => h.1)
  have bound (d) (hd : d ∈ t) := bounded d (sub d hd)
  refine ⟨t,step,head,last,chain.imp (fun _ _ h => h.2),distinct,?_⟩
  match K with
  | 0 =>
    match t with
    | [] | [_] => simp
    | a :: b :: v =>
      have ha := bound a (by simp)
      have hb := bound b (by simp)
      have abs := small_edges step.rel (by omega) (by omega)
      omega
  | 1 =>
    have short := small_path t step distinct bound
    change t.length - 1 < 4
    omega
  | K+2 =>
    have short := bounded_length (K := K+2) (by omega) t distinct bound
    have pos : 0 < (2*(K+2))^(2*(K+2)) := by positivity
    omega
