import OMAStatements.S_mo_433156
import Mathlib

-- Problem: mo-433156
-- Upstream: https://mathoverflow.net/questions/433156
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_433156
open OMA.S_mo_433156 Ordinal Cardinal
variable {n : ℕ} (M : LanModel n)

def vals (P : Prop → Prop → Prop) (A : FinLanModel n) : Set Ordinal.{0} :=
  let := A.linOrder
  {a | ∃ f : A.Carrier → Omega1Dom,
    (StrictMono f ∧ ∀ i x y, P (A.rel i x y) (M.rel i (f x) (f y))) ∧ (f A.top).val = a}

def level (P : Prop → Prop → Prop) (k : ℕ) : Set Ordinal.{0} :=
  {a | ∃ A : FinLanModel n, @Fintype.card A.Carrier A.fintype = k ∧ IsLeast (vals M P A) a}

lemma finiteLevel (P : Prop → Prop → Prop) (k : ℕ) : (level M P k).Finite := by
  classical
  let C := Fin k × (Fin n → Fin k → Fin k → Prop)
  let V : C → Set Ordinal.{0} := fun c =>
    {a | ∃ f : Fin k → Omega1Dom,
      (StrictMono f ∧ ∀ i x y, P (c.2 i x y) (M.rel i (f x) (f y))) ∧ (f c.1).val = a}
  have h : ∀ c, {a | IsLeast (V c) a}.Finite :=
    fun c => Set.Subsingleton.finite (fun _ ha _ hb => IsLeast.unique ha hb)
  apply (Set.finite_iUnion h).subset
  rintro a ⟨A, hk, ha⟩
  let := A.linOrder
  let := A.fintype
  let e := Fintype.orderIsoFinOfCardEq A.Carrier hk
  let c : C := (e.symm A.top, fun i x y => A.rel i (e x) (e y))
  refine Set.mem_iUnion.mpr ⟨c, ?_⟩
  obtain ⟨f, ⟨hf, hr⟩, rfl⟩ := ha.1
  refine ⟨⟨f ∘ e, ⟨hf.comp e.strictMono, fun i x y => hr i _ _⟩, ?_⟩, ?_⟩
  · simp [c]
  · rintro b ⟨g, ⟨hg, hs⟩, hb⟩
    refine ha.2 ⟨g ∘ e.symm, ⟨hg.comp e.symm.strictMono, ?_⟩, hb⟩
    intro i x y
    simpa [c] using hs i (e.symm x) (e.symm y)

lemma nextLt {a : Ordinal.{0}} (h : a < Omega1) : a + 1 < Omega1 := by
  unfold Omega1 at *
  rw [lt_ord, lt_aleph_one_iff] at *
  rw [card_add, card_one]
  exact (add_le_add h one_le_aleph0).trans (by simp)

lemma bounds (P : Prop → Prop → Prop) :
    let S := {a | ∃ A, IsLeast (vals M P A) a}
    S.Countable ∧ ordSetType S < Ordinal.lift.{1,0} Omega1 ∧
    ∃ b < Omega1, ∀ a ∈ S, a < b := by
  intro S
  have hc : S.Countable := by
    apply (Set.countable_iUnion (fun k => (finiteLevel M P k).countable)).mono
    rintro a ⟨A,h⟩
    exact Set.mem_iUnion.mpr ⟨_, A, rfl, h⟩
  refine ⟨hc, ?_, ?_⟩
  · unfold ordSetType Omega1
    rw [lift_ord, lift_aleph, Ordinal.lift_one, lt_ord, card_type]
    exact lt_aleph_one_iff.mpr (le_aleph0_iff_set_countable.mpr hc)
  · let := hc.to_subtype
    let f : S → Ordinal.{0} := fun a => a.val + 1
    refine ⟨⨆ i, f i, ?_, fun a ha => lt_of_lt_of_le (lt_add_one a) (Ordinal.le_iSup f ⟨a,ha⟩)⟩
    rw [Omega1, ord_aleph]
    apply iSup_lt_omega_one
    intro i
    rw [← ord_aleph]
    apply nextLt
    obtain ⟨A,h⟩ := i.property
    obtain ⟨g,_,hg⟩ := h.1
    rw [← hg]
    exact (g A.top).property

lemma smallOmega : omega0 < Omega1 := by
  rw [Omega1, ord_aleph]
  exact omega0_lt_omega_one

def point (b : Ordinal.{0}) (hb : b < Omega1) (k : ℕ) : Omega1Dom :=
  ⟨b + k, by
    induction k with
    | zero => simpa using hb
    | succ k ih => rw [Nat.cast_succ, ← add_assoc]; exact nextLt ih⟩

lemma pointMono (b : Ordinal.{0}) (hb : b < Omega1) : StrictMono (point b hb) := by
  intro i j h
  change b + (i : Ordinal) < b + (j : Ordinal)
  exact add_lt_add_right (Nat.cast_lt.mpr h) _

def shape {m : ℕ} (f : Fin (m+1) → Omega1Dom) : FinLanModel n :=
  ⟨Fin (m+1), inferInstance, inferInstance, inferInstance, fun i x y => M.rel i (f x) (f y)⟩

lemma shapeTop {m : ℕ} (f : Fin (m+1) → Omega1Dom) :
    (shape M f).top = (Fin.last m : Fin (m+1)) := by
  change (Finset.univ : Finset (Fin (m+1))).max' _ = _
  exact le_antisymm (Fin.le_last _) (Finset.le_max' _ _ (Finset.mem_univ _))

lemma chain (m : ℕ) (b : Ordinal.{0}) (hb : b < Omega1)
    (h : ∀ g : Fin (m+1) → Omega1Dom,
      IsLanEmbedding M (shape M (fun i : Fin (m+1) => point b hb i.val)) g →
      b ≤ (g 0).val) : b + m ∈ minimalTopSetEmb M := by
  let f := fun i : Fin (m+1) => point b hb i.val
  have hf : StrictMono f := fun _ _ hij => pointMono b hb hij
  refine ⟨shape M f, ⟨f, ⟨hf, fun _ _ _ => Iff.rfl⟩, ?_⟩, ?_⟩
  · rw [shapeTop]; rfl
  · rintro a ⟨g,hg,rfl⟩
    have hm : StrictMono (show Fin (m+1) → Omega1Dom from g) := hg.1
    have hl : ∀ i : Fin (m+1), b + i.val ≤ (g i).val := by
      intro i
      induction i using Fin.induction with
      | zero => simpa using h g hg
      | succ i ih =>
        rw [Fin.val_succ, Nat.cast_succ, ← add_assoc]
        exact Order.succ_le_iff.mpr (lt_of_le_of_lt ih (hm Fin.castSucc_lt_succ))
    rw [shapeTop]
    exact hl (Fin.last m)

lemma naturals (m : ℕ) : (m : Ordinal) ∈ minimalTopSetEmb M := by
  simpa using chain M m 0 (lt_trans (by simp : (0 : Ordinal) < omega0) smallOmega) (fun _ _ => bot_le)

def idx {S : Set Ordinal.{0}} (a : S) : Ordinal.{1} :=
  typein ((· < ·) : S → S → Prop) a

lemma idxMono {S : Set Ordinal.{0}} : StrictMono (@idx S) :=
  fun _ _ h => (typein_lt_typein _).mpr h

lemma idxLt {S : Set Ordinal.{0}} (a : S) : idx a < ordSetType S :=
  typein_lt_type _ a

lemma rankNat (m : ℕ) : (m : Ordinal.{1}) ≤ idx ⟨_, naturals M m⟩ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ]
    apply Order.succ_le_iff.mpr
    apply lt_of_le_of_lt ih
    apply idxMono
    change (m : Ordinal.{0}) < ((m+1 : ℕ) : Ordinal)
    exact Nat.cast_lt.mpr (Nat.lt_succ_self _)

lemma rankOmega {a : Ordinal.{0}} (ha : a ∈ minimalTopSetEmb M) (h : omega0 ≤ a) :
    omega0 ≤ idx ⟨a,ha⟩ := by
  apply omega0_le.mpr
  intro m
  exact (rankNat M m).trans (idxMono.monotone (show (m : Ordinal.{0}) ≤ a from (natCast_lt_omega0 m).le.trans h))

lemma jump (i : Fin n)
    (ht : ∀ a b : Omega1Dom, a.val < omega0 → b.val < omega0 → (M.rel i a b ↔ a = b))
    (a b : Omega1Dom) (hab : a.val < b.val) (hr : M.rel i a b) :
    omega0 + 1 ≤ ordSetType (minimalTopSetEmb M) := by
  let f : Fin 2 → Omega1Dom := ![a,b]
  have hf : StrictMono f := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro j
    fin_cases j
    exact hab
  let T := embTopValues M (shape M f)
  have ht' : T.Nonempty := ⟨_, f, ⟨hf, fun _ _ _ => Iff.rfl⟩, rfl⟩
  let c := wellFounded_lt.min T ht'
  have hc : IsLeast T c := ⟨wellFounded_lt.min_mem T ht',
    fun _ hx => le_of_not_gt (wellFounded_lt.not_lt_min T hx)⟩
  change Order.succ omega0 ≤ ordSetType (minimalTopSetEmb M)
  apply Order.succ_le_iff.mpr
  apply lt_of_le_of_lt (rankOmega M (show c ∈ minimalTopSetEmb M from ⟨_, hc⟩) _) (idxLt _)
  obtain ⟨g, hg, he⟩ := hc.1
  rw [shapeTop] at he
  have hlt : g (0 : Fin 2) < g (1 : Fin 2) := hg.1 (show (0 : Fin 2) < 1 by decide)
  apply le_of_not_gt
  rw [← he]
  intro h
  exact hlt.ne ((ht _ _ (lt_trans (show (g (0 : Fin 2)).val < (g (1 : Fin 2)).val from hlt) h) h).mp
    ((hg.2 i (0 : Fin 2) (1 : Fin 2)).mp hr))

def exampleModel : LanModel 1 :=
  ⟨fun _ a b => a = b ∨ (omega0 ≤ a.val ∧ a < b)⟩

lemma above (m : ℕ) : omega0 + ((m+1 : ℕ) : Ordinal.{0}) ∈ minimalTopSetEmb exampleModel := by
  apply chain exampleModel (m+1) omega0 smallOmega
  intro g hg
  have hlt : g 0 < g 1 := hg.1 (show (0 : Fin (m+1+1)) < 1 by simp)
  have hr := (hg.2 0 (0 : Fin (m+1+1)) (1 : Fin (m+1+1))).mp
  have hp : exampleModel.rel 0 (point omega0 smallOmega 0) (point omega0 smallOmega 1) :=
    Or.inr ⟨by simp [point], pointMono _ _ Nat.zero_lt_one⟩
  exact ((hr hp).resolve_left hlt.ne).1

lemma missing : omega0 ∉ minimalTopSetEmb exampleModel := by
  rintro ⟨A, ⟨⟨f, ⟨hf,hr⟩, he⟩, hmin⟩⟩
  let := A.linOrder
  let := A.fintype
  let := A.nonempty
  have hb (x : A.Carrier) : (f x).val ≤ omega0 := by
    rw [← he]
    exact hf.monotone (Finset.le_max' _ _ (Finset.mem_univ _))
  let e := (Fintype.orderIsoFinOfCardEq A.Carrier rfl).symm
  let g : A.Carrier → Omega1Dom := fun x => point 0 (lt_trans (by simp : (0 : Ordinal) < omega0) smallOmega) (e x).val
  have hg : StrictMono g := fun _ _ h => pointMono _ _ (e.strictMono h)
  have low (x : A.Carrier) : (g x).val < omega0 := by
    simp [g,point]
  apply (low A.top).not_ge
  refine hmin ⟨g, ⟨hg, ?_⟩, rfl⟩
  intro i x y
  rw [hr]
  constructor
  · rintro (h | ⟨h,l⟩)
    · exact Or.inl (congrArg g (hf.injective h))
    · exact False.elim ((lt_of_le_of_lt h (show (f x).val < (f y).val from l)).not_ge (hb y))
  · rintro (h | ⟨h,_⟩)
    · exact Or.inl (congrArg f (hg.injective h))
    · exact False.elim ((low x).not_ge h)

lemma twice : omega0 + omega0 ≤ ordSetType (minimalTopSetEmb exampleModel) := by
  have h (m : ℕ) : omega0 + (m : Ordinal.{1}) ≤ idx ⟨_, above m⟩ := by
    induction m with
    | zero =>
      rw [Nat.cast_zero, add_zero]
      exact rankOmega _ _ le_self_add
    | succ m ih =>
      rw [Nat.cast_succ, ← add_assoc]
      apply Order.succ_le_iff.mpr
      apply lt_of_le_of_lt ih
      apply idxMono
      exact add_lt_add_right (Nat.cast_lt.mpr (Nat.lt_succ_self (m+1))) omega0
  apply le_of_not_gt
  intro hl
  obtain ⟨d,hd,hle⟩ := (lt_add_iff (by simp : omega0.{1} ≠ 0)).mp hl
  obtain ⟨m,rfl⟩ := lt_omega0.mp hd
  exact (lt_of_le_of_lt (h m) (idxLt _)).not_ge hle

end OMA.Aux_mo_433156

open OMA.S_mo_433156 OMA.Aux_mo_433156 Ordinal in
theorem OMA.solution : type_of% @OMA.S_mo_433156.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n M
    obtain ⟨hc,ho,hb⟩ := bounds M Iff
    exact ⟨hc,ho,hb,bounds M (fun p q => p → q)⟩
  · intro n M
    constructor
    · intro k
      apply (Set.finite_iUnion (fun j : Fin (k+1) => finiteLevel M Iff j.val)).subset
      rintro a ⟨A,hk,ha⟩
      exact Set.mem_iUnion.mpr ⟨⟨_,Nat.lt_succ_of_le hk⟩, A, rfl, ha⟩
    · ext a
      rw [Set.mem_iUnion]
      constructor
      · rintro ⟨A,h⟩
        exact ⟨_, A, le_rfl, h⟩
      · rintro ⟨_,A,_,h⟩
        exact ⟨A,h⟩
  · intro n M ht
    refine ⟨naturals M, omega0_le.mpr (fun m => (rankNat M m).trans (idxLt _).le), ?_⟩
    rintro hn _ _ ⟨a,b,hab,hr⟩
    exact jump M ⟨0,hn⟩ (ht _) a b hab hr
  · exact ⟨exampleModel, naturals _, missing, above, twice, (bounds exampleModel Iff).2.1⟩
