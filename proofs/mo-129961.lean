import OMAStatements.S_mo_129961
import Mathlib
open OMA.S_mo_129961
private lemma crit {ι α : Type*} [Fintype ι] (v : ι → α → ℚ) : LinearIndependent ℚ v ↔ ∀ c : ι → ℚ, (∀ a, ∑ i, c i * v i a = 0) → ∀ i, c i = 0 := by
  rw [Fintype.linearIndependent_iff]
  simp only [funext_iff, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
private lemma injB {n m} {t : Fin m → Triple n} {s : Finset (Option (Fin m))} (h : Good t s) {i j : Fin m} (hi : some i ∈ s) (hj : some j ∈ s) (e : (t i).1 = (t j).1) : i = j := by
  have q := h.2.injective (a₁ := (⟨some i,hi⟩ : s)) (a₂ := ⟨some j,hj⟩) (by simp [B,e])
  simpa using congrArg Subtype.val q
private def coord {n} (z : Triple n) (k : Fin 3) := if k = 0 then z.1 else if k = 1 then z.2.1 else z.2.2
private lemma addGood {n m} {t : Fin m → Triple n} {s : Finset (Option (Fin m))} (h : Good t s) (hn : none ∉ s) {p : Fin 3 × Fin n} (hp : ∀ j, some j ∈ s → coord (t j) p.1 ≠ p.2) : Good t (insert none s) := by
  classical
  let S := insert (none : Option (Fin m)) s
  let o : S := ⟨none, by simp [S]⟩
  have key (i : S) (j : Fin m) (hj : i.val = some j) : some j ∈ s := by have := i.property; simpa [S,hj] using this
  have uni (i l : S) {a b} (ha : i.val = some a) (hb : l.val = some b) (e : (t a).1 = (t b).1) : i = l := Subtype.ext (ha.trans ((congrArg some (injB h (key i a ha) (key l b hb) e)).trans hb.symm))
  constructor
  · apply (crit _).2
    intro c hc i
    have ho : c o = 0 := by
      have eq : ∀ l : S, l ≠ o → c l * A t l.val p = 0 := by
        intro l hl
        cases he : l.val with
        | none => exact (hl (Subtype.ext he)).elim
        | some j => change c l * hit (coord (t j) p.1) p.2 = 0; simp [hit,hp j (key l j he)]
      have H := hc p
      have ho_mem : o ∈ (Finset.univ : Finset S) := Finset.mem_univ _
      rw [Finset.sum_eq_single o (fun l _ hl => eq l hl) (fun h => (h ho_mem).elim)] at H
      simpa [o,A] using H
    cases he : i.val with
    | none => simpa [show i = o from Subtype.ext he] using ho
    | some j =>
      have eq (l : S) (_ : l ∈ Finset.univ) (hl : l ≠ i) : c l * A t l.val (0,(t j).1) = 0 := by
        cases hh : l.val with
        | none => rw [show l = o from Subtype.ext hh,ho,zero_mul]
        | some b => have ne : (t b).1 ≠ (t j).1 := fun e => hl (uni l i hh he e); simp [A,hit,ne]
      have H := hc (0,(t j).1)
      rw [Finset.sum_eq_single i eq (by simp)] at H
      simpa [he,A,hit] using H
  · apply (crit _).2
    intro c hc i
    let k : S → Option (Fin n) := fun l => l.val.map (fun j => (t j).1)
    have hk : Function.Injective k := by
      intro l r e
      cases hl : l.val <;> cases hr : r.val <;> simp [k,hl,hr] at e
      · exact Subtype.ext (hl.trans hr.symm)
      · exact uni l r hl hr e
    have aux (l : S) : B t l.val (k i) = if k l = k i then 1 else 0 := by cases hh : l.val <;> simp [k,hh,B,eq_comm]
    have H := hc (k i)
    change (∑ l : S, c l * B t l.val (k i)) = 0 at H
    simp only [aux,hk.eq_iff,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true] at H
    exact H
theorem OMA.solution : type_of% @OMA.S_mo_129961.main := by
  intro n m t
  classical
  refine ⟨?_, ?_, ?_⟩
  · simp [OutputPos, Fintype.card_prod, Fintype.card_sum, Fintype.card_option]; nlinarith [Nat.zero_le (n*m)]
  · rintro ⟨a,b⟩
    cases a <;> cases b with
    | inl p => rfl
    | inr p => cases p <;> simp [projected,wire,inputBit,hit,B,eq_comm]
  constructor
  · intro h
    rcases h with ⟨f,hf,hy,hz⟩
    let g := fun i => some (f i)
    let s := Finset.univ.image g
    have mem (i : Fin n) : g i ∈ s := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have idx (j : s) : ∃ i, g i = j.val := by exact (Finset.mem_image.mp j.property).imp (fun a ha => ha.2)
    have good : Good t s := by
      constructor <;> apply (crit _).2 <;> intro c hc j <;> obtain ⟨i,hi⟩ := idx j
      · have H := hc (0,i)
        rw [Finset.sum_eq_single j] at H
        · simpa [← hi,g,A,hf,hit] using H
        · intro l _ hl
          obtain ⟨k,hk⟩ := idx l
          have ne : k ≠ i := fun e => hl (Subtype.ext (hk.symm.trans ((congrArg g e).trans hi)))
          simp [← hk,g,A,hit,hf,ne]
        · simp
      · have H := hc (some i)
        rw [Finset.sum_eq_single j] at H
        · simpa [← hi,g,B,hf] using H
        · intro l _ hl
          obtain ⟨k,hk⟩ := idx l
          have ne : i ≠ k := fun e => hl (Subtype.ext (hk.symm.trans ((congrArg g e.symm).trans hi)))
          simp [← hk,g,B,hf,ne]
        · simp
    refine ⟨s, ⟨good, ?_⟩, by simp [s,g]⟩
    intro u hu hsu j hj
    cases j with
    | some b =>
      have eq := injB hu hj (hsu (mem (t b).1)) (hf (t b).1).symm
      rw [eq]; exact mem _
    | none =>
      let emb : Fin n → u := fun i => ⟨g i,hsu (mem i)⟩
      let o : u := ⟨none,hj⟩
      have oe : ∀ i, o ≠ emb i := by
        intro i h
        have hh := congrArg Subtype.val h
        simp [o, emb, g] at hh
      have V := hu.1
      rw [Fintype.linearIndependent_iff] at V
      let c : u → ℚ := fun l => (if l = o then -1 else 0) + ∑ i, if l = emb i then 1 else 0
      have Z : ∑ l, c l • A t l.val = 0 := by
        simp only [c,add_smul,Finset.sum_add_distrib,Finset.sum_smul,ite_smul,zero_smul,one_smul]
        rw [Finset.sum_comm (s := Finset.univ) (t := (Finset.univ : Finset (Fin n)))]
        simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true,neg_smul,one_smul]
        ext p
        simp only [Pi.add_apply,Pi.neg_apply,Finset.sum_apply,Pi.zero_apply,o,emb,g,A]
        rcases p with ⟨k,a⟩
        fin_cases k
        · simp [hit,hf]
        · simpa [hit] using congrArg (fun q : ℚ => -1 + q = 0) ((Equiv.ofBijective _ hy).sum_comp (fun b => if b = a then (1:ℚ) else 0))
        · simpa [hit] using congrArg (fun q : ℚ => -1 + q = 0) ((Equiv.ofBijective _ hz).sum_comp (fun b => if b = a then (1:ℚ) else 0))
      have := V c Z o
      simp [c,oe] at this
  · rintro ⟨s,hs,hn⟩
    have cover (k : Fin 3) (a : Fin n) : ∃ j, some j ∈ s ∧ coord (t j) k = a := by
      by_contra! h
      have H := hs.2 (addGood hs.1 hn (p := (k,a)) h) (Finset.subset_insert ..)
      exact hn (H (Finset.mem_insert_self ..))
    choose f hf he using cover 0
    have hfirst (i) : (t (f i)).1 = i := by simpa [coord] using he i
    have allj (j) (hj : some j ∈ s) : f (t j).1 = j := injB hs.1 (hf _) hj (hfirst _)
    refine ⟨f,hfirst,?_,?_⟩
    · apply Finite.surjective_iff_bijective.mp
      intro a
      obtain ⟨j,hj,e⟩ := cover 1 a
      exact ⟨(t j).1,by simpa [allj j hj,coord] using e⟩
    · apply Finite.surjective_iff_bijective.mp
      intro a
      obtain ⟨j,hj,e⟩ := cover 2 a
      exact ⟨(t j).1,by simpa [allj j hj,coord] using e⟩
