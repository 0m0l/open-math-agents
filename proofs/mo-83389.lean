import OMAStatements.S_mo_83389

open CategoryTheory Opposite OMA.S_mo_83389

namespace FreydProof

instance : Category.{0} Stage := freydCategory

noncomputable abbrev J := doubleNegation
noncomputable abbrev L := presheafToSheaf J (Type 0)
noncomputable abbrev F (n : Stage) := L.obj (yoneda.obj n)
noncomputable abbrev P (n : Stage) := (F n).obj
abbrev Sec (m n : Stage) := (P n).obj (op m)

noncomputable def unit {m n : Stage} (a : m ⟶ n) : Sec m n :=
  (CategoryTheory.toSheafify J (yoneda.obj n)).app (op m) a

noncomputable def res {k m n : Stage} (g : k ⟶ m) (s : Sec m n) : Sec k n :=
  (P n).map g.op s

lemma res_comp {l k m n : Stage} (h : l ⟶ k) (g : k ⟶ m) (s : Sec m n) :
    res (h ≫ g) s = res h (res g s) := by
  simp only [res, op_comp, Functor.map_comp, types_comp_apply]

lemma res_unit {k m n : Stage} (g : k ⟶ m) (a : m ⟶ n) :
    res g (unit a) = unit (g ≫ a) := by
  exact (NatTrans.naturality_apply (CategoryTheory.toSheafify J (yoneda.obj n)) g.op a).symm

lemma cancel {l m n : Stage} (g : l ⟶ m) {a b : m ⟶ n} (h : g ≫ a = g ≫ b) : a = b := by
  change Retraction m n at a b
  apply Subtype.ext
  funext i
  change Retraction l m at g
  let j : Fin l.val := ⟨i.val, lt_of_lt_of_le i.isLt g.2.1⟩
  have hj : g.1 j = i := Fin.ext (g.2.2 j i.isLt)
  have H := congrArg (fun c : Retraction l n => c.1 j) h
  change a.1 (g.1 j) = b.1 (g.1 j) at H
  simpa only [hj] using H

lemma dense_def {m : Stage} (S : Sieve m) : S ∈ J m ↔
    ∀ (k : Stage) (g : k ⟶ m), ∃ (l : Stage) (h : l ⟶ k), S.arrows (h ≫ g) := by
  rfl

lemma unit_inj {m n : Stage} {a b : m ⟶ n} (h : unit a = unit b) : a = b := by
  let S := Presheaf.equalizerSieve (F := yoneda.obj n) (X := op m) a b
  have H : S ∈ J m := Presheaf.equalizerSieve_mem J
    (CategoryTheory.toSheafify J (yoneda.obj n)) (X := op m) a b h
  obtain ⟨k, g, hg⟩ := (dense_def _).1 H m (𝟙 m)
  exact cancel (g ≫ 𝟙 m) hg

lemma local_repr {m n : Stage} (s : Sec m n) (k : Stage) (g : k ⟶ m) :
    ∃ (l : Stage) (h : l ⟶ k) (a : l ⟶ n), res (h ≫ g) s = unit a := by
  let S := Presheaf.imageSieve (CategoryTheory.toSheafify J (yoneda.obj n)) (U := m) s
  have H : S ∈ J m := Presheaf.imageSieve_mem J
    (CategoryTheory.toSheafify J (yoneda.obj n)) (U := op m) s
  obtain ⟨l, h, hh⟩ := (dense_def _).1 H k g
  change ∃ a : l ⟶ n, unit a = res (h ≫ g) s at hh
  obtain ⟨a, ha⟩ := hh
  exact ⟨l, h, a, ha.symm⟩

abbrev next (k : Stage) : Stage := ⟨k.val + 1, Nat.zero_lt_succ _⟩

def stretch (k : Stage) (i : Fin k.val) : next k ⟶ k :=
  ⟨fun t => if ht : t.val < k.val then ⟨t.val, ht⟩ else i,
   Nat.le_succ _, by intro t ht; simp [ht]⟩

lemma descend {k m n : Stage} (g : k ⟶ m) (b : k ⟶ n)
    (H : ∀ (r r' : next k ⟶ k), r ≫ g = r' ≫ g → r ≫ b = r' ≫ b) :
    ∃ a : m ⟶ n, b = g ≫ a := by
  change Retraction k m at g
  change Retraction k n at b
  have fib (i j : Fin k.val) (h : g.1 i = g.1 j) : b.1 i = b.1 j := by
    have hh : stretch k i ≫ g = stretch k j ≫ g := by
      apply Subtype.ext
      funext t
      change g.1 ((stretch k i).1 t) = g.1 ((stretch k j).1 t)
      by_cases ht : t.val < k.val <;> simp [stretch, ht, h]
    have hb := congrArg (fun c : Retraction (next k) n => c.1 (Fin.last k.val))
      (H _ _ hh)
    change b.1 ((stretch k i).1 (Fin.last k.val)) = b.1 ((stretch k j).1 (Fin.last k.val)) at hb
    simpa [stretch] using hb
  let lift : Fin m.val → Fin k.val := Fin.castLE g.2.1
  have gl (i : Fin m.val) : g.1 (lift i) = i := Fin.ext (g.2.2 (lift i) i.isLt)
  have hnm : n.val ≤ m.val := by
    by_contra! hn
    let i : Fin k.val := ⟨m.val, lt_of_lt_of_le hn b.2.1⟩
    have hi := fib i (lift (g.1 i)) (gl _).symm
    have h1 := b.2.2 i hn
    have h2 := b.2.2 (lift (g.1 i)) (lt_trans (g.1 i).isLt hn)
    have h3 := congrArg Fin.val hi
    change (b.1 i).val = (b.1 (lift (g.1 i))).val at h3
    rw [h1, h2] at h3
    have h4 : m.val = (g.1 i).val := h3
    exact (Nat.ne_of_lt (g.1 i).isLt) h4.symm
  let a : m ⟶ n := ⟨fun i => b.1 (lift i), hnm, fun i hi => b.2.2 (lift i) hi⟩
  refine ⟨a, Subtype.ext (funext fun i => ?_)⟩
  exact fib i (lift (g.1 i)) (gl _).symm

lemma local_descend {k m n : Stage} (g : k ⟶ m) (s : Sec m n) (b : k ⟶ n)
    (hb : res g s = unit b) : ∃ a : m ⟶ n, b = g ≫ a := by
  apply descend g b
  intro r r' h
  apply unit_inj
  simp only [← res_unit, ← hb, ← res_comp, h]

lemma separate {m n : Stage} {s t : Sec m n} (S : Sieve m) (hS : S ∈ J m)
    (H : ∀ (k : Stage) (g : k ⟶ m), S.arrows g → res g s = res g t) : s = t := by
  exact ((F n).property.isSheafFor S hS).isSeparatedFor.ext (fun k g hg => H k g hg)

lemma sup_arrows {m : Stage} {ι : Type} (S : ι → Sieve m) {k : Stage} (g : k ⟶ m) :
    (⨆ i, S i).arrows g ↔ ∃ i, (S i).arrows g := by
  rw [iSup, Sieve.sSup_apply]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, hi⟩
    exact ⟨i, hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨S i, ⟨i, rfl⟩, hi⟩

noncomputable def labelSieve {m n : Stage} (s : Sec m n) (a : m ⟶ n) : Sieve m where
  arrows _ g := res g s = unit (g ≫ a)
  downward_closed := by
    intro k l g hg h
    change res g s = unit (g ≫ a) at hg
    rw [res_comp, hg, res_unit, Category.assoc]

lemma label_closed {m n : Stage} (s : Sec m n) (a : m ⟶ n) :
    J.IsClosed (labelSieve s a) := by
  intro k g hg
  change (labelSieve s a).pullback g ∈ J k at hg
  change res g s = unit (g ≫ a)
  apply separate _ hg
  intro l h hh
  change res (h ≫ g) s = unit ((h ≫ g) ≫ a) at hh
  simpa only [res_comp, res_unit, Category.assoc] using hh

noncomputable def partition {m n : Stage} (s : Sec m n) : SievePartition m n := by
  refine ⟨labelSieve s, label_closed s, ?_, ?_⟩
  · intro k g a b ha hb
    change res g s = unit (g ≫ a) at ha
    change res g s = unit (g ≫ b) at hb
    exact cancel g (unit_inj (ha.symm.trans hb))
  · apply (dense_def _).2
    intro k g
    obtain ⟨l, h, b, hb⟩ := local_repr s k g
    obtain ⟨a, ha⟩ := local_descend (h ≫ g) s b hb
    exact ⟨l, h, (sup_arrows _ _).2 ⟨a, hb.trans (congrArg unit ha)⟩⟩

lemma partition_inj {m n : Stage} : Function.Injective (@partition m n) := by
  intro s t he
  apply separate _ (partition s).2.2.2
  intro k g hg
  obtain ⟨a, ha⟩ := (sup_arrows (partition s).1 g).1 hg
  have hb : ((partition t).1 a).arrows g := he ▸ ha
  change res g s = unit (g ≫ a) at ha
  change res g t = unit (g ≫ a) at hb
  exact ha.trans hb.symm

lemma partition_surj {m n : Stage} : Function.Surjective (@partition m n) := by
  intro T
  let S : Sieve m := ⨆ a, T.1 a
  have hS : S ∈ J m := T.2.2.2
  have existsLabel {k : Stage} (g : k ⟶ m) (hg : S.arrows g) :
      ∃ a, (T.1 a).arrows g := (sup_arrows T.1 g).1 hg
  let label {k : Stage} (g : k ⟶ m) (hg : S.arrows g) := (existsLabel g hg).choose
  have label_mem {k : Stage} (g : k ⟶ m) (hg : S.arrows g) :
      (T.1 (label g hg)).arrows g := (existsLabel g hg).choose_spec
  let family : Presieve.FamilyOfElements (P n) S.arrows := fun _ g hg => unit (g ≫ label g hg)
  have compat : family.Compatible := by
    rw [Presieve.compatible_iff_sieveCompatible]
    intro k l g h hg
    have hh := S.downward_closed hg h
    have e : label (h ≫ g) hh = label g hg :=
      T.2.2.1 l (h ≫ g) _ _ (label_mem _ hh) ((T.1 _).downward_closed (label_mem g hg) h)
    change unit ((h ≫ g) ≫ label (h ≫ g) hh) = res h (unit (g ≫ label g hg))
    rw [e, res_unit, Category.assoc]
  obtain ⟨s, hs, _⟩ := (F n).property.isSheafFor S hS family compat
  have glued {k : Stage} (g : k ⟶ m) (hg : S.arrows g) :
      res g s = unit (g ≫ label g hg) := hs g hg
  refine ⟨s, Subtype.ext (funext fun a => Sieve.ext ?_)⟩
  intro k g
  change res g s = unit (g ≫ a) ↔ (T.1 a).arrows g
  constructor
  · intro ha
    apply T.2.1 a g
    change (T.1 a).pullback g ∈ J k
    apply (dense_def _).2
    intro l h
    obtain ⟨w, r, hr⟩ := (dense_def _).1 hS l (h ≫ g)
    have hr' : S.arrows ((r ≫ h) ≫ g) := by simpa only [Category.assoc] using hr
    have he : a = label ((r ≫ h) ≫ g) hr' := by
      apply cancel ((r ≫ h) ≫ g)
      apply unit_inj
      rw [← glued _ hr', res_comp, ha, res_unit, Category.assoc]
    refine ⟨w, r, ?_⟩
    change (T.1 a).arrows ((r ≫ h) ≫ g)
    exact he.symm ▸ label_mem _ hr'
  · intro ha
    have hg : S.arrows g := (sup_arrows T.1 g).2 ⟨a, ha⟩
    have he := T.2.2.1 k g _ a (label_mem g hg) ha
    rw [glued g hg, he]

noncomputable def ev (m n : Stage) : (F m ⟶ F n) ≃ Sec m n :=
  ((sheafificationAdjunction J (Type 0)).homEquiv (yoneda.obj m) (F n)).trans yonedaEquiv

lemma ev_nat {k m n : Stage} (f : k ⟶ m) (x : F m ⟶ F n) :
    ev k n (L.map (yoneda.map f) ≫ x) = res f (ev m n x) := by
  simp only [ev, Equiv.trans_apply, Adjunction.homEquiv_naturality_left]
  exact (yonedaEquiv_naturality _ f).symm

noncomputable def equiv (m n : Stage) : (F m ⟶ F n) ≃ SievePartition m n :=
  (ev m n).trans (Equiv.ofBijective partition ⟨partition_inj, partition_surj⟩)

lemma equiv_nat {k m n : Stage} (f : k ⟶ m) (x : F m ⟶ F n)
    (b : k ⟶ n) {l : Stage} (g : l ⟶ k) :
    ((equiv k n (L.map (yoneda.map f) ≫ x)).1 b).arrows g ↔
      ∃ a : m ⟶ n, f ≫ a = b ∧ ((equiv m n x).1 a).arrows (g ≫ f) := by
  change res g (ev k n (L.map (yoneda.map f) ≫ x)) = unit (g ≫ b) ↔
    ∃ a : m ⟶ n, f ≫ a = b ∧ res (g ≫ f) (ev m n x) = unit ((g ≫ f) ≫ a)
  rw [ev_nat, ← res_comp]
  constructor
  · intro h
    obtain ⟨a, ha⟩ := local_descend (g ≫ f) _ (g ≫ b) h
    refine ⟨a, cancel g ?_, h.trans (congrArg unit ha)⟩
    simpa only [Category.assoc] using ha.symm
  · rintro ⟨a, ha, h⟩
    simpa only [Category.assoc, ha] using h

end FreydProof

theorem OMA.solution : type_of% @OMA.S_mo_83389.main := by
  change ∀ n : Stage, _
  intro n
  refine ⟨fun m => FreydProof.equiv m n, ?_⟩
  intro k m f x b l g
  exact FreydProof.equiv_nat f x b g
