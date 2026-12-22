import OMAStatements.S_arxiv_2411_10689

open OMA.S_arxiv_2411_10689 Function

namespace BryantWitness

private abbrev Lbl : Lang := fun k => {p : ℕ // k = 1}
private def pos {k} (r : Lbl k) : Fin k := ⟨0, by have := r.property; omega⟩
private def lab {X : Type} (c : X → ℕ) : Model Lbl X :=
  fun r v => c (v (pos r)) = r.val

private def obj {n : ℕ} (c : Fin n → ℕ) : Obj Lbl := ⟨n, lab c⟩
private abbrev Codes := Σ n : ℕ, {c : Fin n → ℕ // Injective c}
private def fromCode (s : Codes) : Obj Lbl := obj s.2.val

private def cls : Rules Lbl where
  mem := Set.range fromCode
  forbid _ := ∅

private theorem memObj {n : ℕ} {c : Fin n → ℕ} (hc : Injective c) :
    cls.mem (obj c) := ⟨⟨n, c, hc⟩, rfl⟩

private theorem strong {A B : Obj Lbl} {f} (h : Emb A B f) : Strong cls A B f :=
  ⟨h, by simp [cls]⟩

private theorem embComp {L : Lang} {A B C : Obj L} {f g}
    (ef : Emb A B f) (eg : Emb B C g) : Emb A C (g ∘ f) :=
  ⟨eg.1.comp ef.1, fun r v => (ef.2 r v).trans (eg.2 r (f ∘ v))⟩

private theorem byLabel {n m : ℕ} {c : Fin n → ℕ} {d : Fin m → ℕ}
    {f : Fin n → Fin m} (hf : Injective f) (h : ∀ x, d (f x) = c x) :
    Emb (obj c) (obj d) f :=
  ⟨hf, fun r v => (congrArg (fun z => z = r.val) (h (v (pos r)))).symm.to_iff⟩

private theorem getLabel {n m : ℕ} {c : Fin n → ℕ} {d : Fin m → ℕ}
    {f : Fin n → Fin m} (h : Emb (obj c) (obj d) f) (x : Fin n) : d (f x) = c x :=
  (h.2 (⟨c x, rfl⟩ : Lbl 1) (fun _ => x)).mp rfl

private theorem smooth : Smooth cls := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨n,M⟩ e he ⟨⟨m,c,hc⟩, rfl⟩
    refine ⟨⟨n, c ∘ e.symm, hc.comp e.symm.injective⟩, ?_⟩
    change Obj.mk n (lab (c ∘ e.symm)) = Obj.mk n M
    congr 1
    funext k r v
    apply propext
    have h := he.2 r (e.symm ∘ v)
    have hv : (e : Fin m → Fin n) ∘ (e.symm ∘ v) = v := funext (fun x => e.apply_symm_apply (v x))
    exact h.trans (congrArg (M r) hv).to_iff
  · intro A B D _ _ _ f g hf hg
    exact strong (embComp hf.1 hg.1)
  · refine ⟨lab (@Fin.val 0), memObj Fin.val_injective, ?_⟩
    rintro _ ⟨⟨m,c,hc⟩,rfl⟩
    exact strong (byLabel (Function.injective_of_subsingleton _) (fun x => Fin.elim0 x))

private def bound {m : ℕ} (c : Fin m → ℕ) : ℕ := Finset.univ.sup c

private def ix {m N : ℕ} (c : Fin m → ℕ) (h : bound c < N) (x : Fin m) : Fin N :=
  ⟨c x, lt_of_le_of_lt (Finset.le_sup (s := Finset.univ) (f := c) (Finset.mem_univ x)) h⟩

private theorem ix_inj {m N : ℕ} {c : Fin m → ℕ} (hc : Injective c)
    (h : bound c < N) : Injective (ix c h) :=
  fun _ _ e => hc (congrArg Fin.val e)

private theorem generic : HasGeneric cls.mem (Strong cls) := by
  refine ⟨Set.countable_range fromCode, ?_⟩
  rintro _ _ _ ⟨⟨a,ca,ha⟩,rfl⟩ ⟨⟨b,cb,hb⟩,rfl⟩ ⟨⟨d,cd,hd⟩,rfl⟩ f g hf hg
  let N := max (bound cb) (bound cd) + 1
  have h₁ : bound cb < N := Nat.lt_succ_of_le (le_max_left _ _)
  have h₂ : bound cd < N := Nat.lt_succ_of_le (le_max_right _ _)
  refine ⟨obj (@Fin.val N), memObj Fin.val_injective, ix cb h₁, ix cd h₂,
    strong (byLabel (ix_inj hb h₁) (fun _ => rfl)),
    strong (byLabel (ix_inj hd h₂) (fun _ => rfl)), ?_⟩
  funext x
  apply Fin.ext
  exact (getLabel hf.1 x).trans (getLabel hg.1 x).symm

private def pairObj {n} (a b : Fin n → ℕ) : Obj (SumLang Lbl Lbl) :=
  ⟨n, fun r v => r.elim (fun s => lab a s v) (fun s => lab b s v)⟩

private theorem pairMem {n} {a b : Fin n → ℕ} (ha : Injective a) (hb : Injective b) :
    cls.mem (left (pairObj a b)) ∧ cls.mem (right (pairObj a b)) :=
  ⟨memObj ha, memObj hb⟩

private def one (j : ℕ) : Fin 1 → ℕ := fun _ => j
private def empty : Fin 0 → ℕ := Fin.val
private theorem emptyTo (j : ℕ) : Strong cls (obj empty) (obj (one j)) Fin.elim0 :=
  strong (byLabel (injective_of_subsingleton _) (fun x => Fin.elim0 x))

private theorem faceLabel {n} {a : Fin n → ℕ} {B : Obj Lbl} {f} (h : Emb (obj a) B f)
    (d : Codes) (hd : fromCode d = B) (x : Fin n) :
    ∃ y : Fin d.1, y.val = (f x).val ∧ d.2.val y = a x := by
  subst B
  exact ⟨f x, rfl, getLabel h x⟩

private theorem failure : ¬ HasGeneric
    (fun A : Obj (SumLang Lbl Lbl) => cls.mem (left A) ∧ cls.mem (right A))
    (fun A B f => Strong cls (left A) (left B) f ∧ Strong cls (right A) (right B) f) := by
  intro h
  obtain ⟨D, ⟨⟨l,hl⟩,⟨r,hr⟩⟩, u, v, hu, hv, _⟩ := h.2
    (pairObj empty empty) (pairObj (one 0) (one 0)) (pairObj (one 0) (one 1))
    (pairMem Fin.val_injective Fin.val_injective)
    (pairMem (injective_of_subsingleton _) (injective_of_subsingleton _))
    (pairMem (injective_of_subsingleton _) (injective_of_subsingleton _))
    Fin.elim0 Fin.elim0 ⟨emptyTo 0, emptyTo 0⟩ ⟨emptyTo 0, emptyTo 1⟩
  obtain ⟨p,hp,lp⟩ := faceLabel hu.1.1 l hl (0 : Fin 1)
  obtain ⟨q,hq,lq⟩ := faceLabel hv.1.1 l hl (0 : Fin 1)
  obtain ⟨s,hs,rs⟩ := faceLabel hu.2.1 r hr (0 : Fin 1)
  obtain ⟨t,ht,rt⟩ := faceLabel hv.2.1 r hr (0 : Fin 1)
  have hpq : p = q := l.2.property (lp.trans lq.symm)
  have hst : s = t := Fin.ext (hs.trans (hp.symm.trans (hpq ▸ hq.trans ht.symm)))
  rw [hst] at rs
  have hall := rs.symm.trans rt
  contradiction

end BryantWitness

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2411_10689.main) := by
  intro h
  exact BryantWitness.failure (h _ _ (by infer_instance) (by infer_instance) _ _
    BryantWitness.smooth BryantWitness.smooth BryantWitness.generic BryantWitness.generic)
