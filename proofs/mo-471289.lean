import OMAStatements.S_mo_471289
import Mathlib.SetTheory.Cardinal.Arithmetic

open OMA.S_mo_471289 ZFSet Cardinal

namespace OMA.P_mo_471289

universe u
variable {x y z : ZFSet.{u}}

lemma tc_mem : z ∈ transitiveClosure x ↔ ∃ n, z ∈ iterSUnion n x := ZFSet.mem_iUnion

lemma tc_sub (x : ZFSet) : x ⊆ transitiveClosure x := fun _ h => tc_mem.mpr ⟨0,h⟩

lemma tc_trans (x : ZFSet) : (transitiveClosure x).IsTransitive := by
  intro a ha b hb
  obtain ⟨n,hn⟩ := tc_mem.mp ha
  exact tc_mem.mpr ⟨n+1, ZFSet.mem_sUnion_of_mem hb hn⟩

lemma tc_min {t : ZFSet} (h : x ⊆ t) (ht : t.IsTransitive) :
    transitiveClosure x ⊆ t := by
  have h' : ∀ n, iterSUnion n x ⊆ t := by
    intro n
    induction n with
    | zero => exact h
    | succ n ih =>
      intro a ha
      obtain ⟨b,hb,hab⟩ := ZFSet.mem_sUnion.mp ha
      exact ht b (ih hb) hab
  intro a ha
  obtain ⟨n, hn⟩ := tc_mem.mp ha
  exact h' n hn

lemma root (y : ZFSet) : y ∈ transitiveClosure ({y} : ZFSet) :=
  tc_sub _ (ZFSet.mem_singleton.mpr rfl)

lemma tc_h (h : y ∈ HStarTC x) : y ∈ HStar x := by
  intro z hz
  exact ⟨(⟨fun a => ⟨a.val,tc_trans _ z hz a.2⟩, fun a b hab => Subtype.ext (congrArg (fun q : (transitiveClosure ({y} : ZFSet)).toSet => q.val) hab)⟩ : z.toSet ↪ _).trans h.some⟩

lemma coe_single (y : ZFSet) : ({y} : ZFSet).toSet = {y} := by
  ext z
  exact ZFSet.mem_singleton

lemma level_bound (hx : ℵ₀ ≤ #x.toSet) (hy : y ∈ HStar x) :
    ∀ n, #(iterSUnion n ({y} : ZFSet)).toSet ≤ #x.toSet := by
  intro n
  induction n with
  | zero => simpa [iterSUnion, coe_single] using (natCast_le_aleph0 (n := 1)).trans hx
  | succ n ih =>
    let s := iterSUnion n ({y} : ZFSet)
    have he : (ZFSet.sUnion s).toSet = ⋃ i : s.toSet, i.1.toSet := by
      ext a
      change a ∈ ZFSet.sUnion s ↔ _
      rw [ZFSet.mem_sUnion, Set.mem_iUnion]
      exact ⟨fun ⟨i,hi,ha⟩ => ⟨⟨i,hi⟩,ha⟩, fun ⟨i,ha⟩ => ⟨i.val,i.2,ha⟩⟩
    change #(ZFSet.sUnion s).toSet ≤ _
    rw [he]
    apply (mk_iUnion_le _).trans
    calc
      #s.toSet * (⨆ i : s.toSet, #i.1.toSet) ≤ #x.toSet * #x.toSet :=
        mul_le_mul' ih (ciSup_le' fun i => (Cardinal.le_def _ _).mpr (hy _ (tc_mem.mpr ⟨n,i.2⟩)))
      _ = _ := mul_eq_self hx

lemma h_tc (hx : ℵ₀ ≤ #x.toSet) (hy : y ∈ HStar x) : y ∈ HStarTC x := by
  apply (Cardinal.le_def _ _).mp
  have he : (transitiveClosure ({y} : ZFSet)).toSet =
      ⋃ i : ULift.{u+1} ℕ, (iterSUnion i.down ({y} : ZFSet)).toSet := by
    ext a
    change a ∈ transitiveClosure ({y} : ZFSet) ↔ _
    rw [tc_mem, Set.mem_iUnion]
    exact ⟨fun ⟨n,h⟩ => ⟨⟨n⟩,h⟩, fun ⟨n,h⟩ => ⟨n.down,h⟩⟩
  rw [he]
  apply (mk_iUnion_le _).trans
  simpa [mk_uLift, mk_nat, aleph0_mul_eq hx] using
    (mul_le_mul' (le_rfl : (ℵ₀ : Cardinal.{u+1}) ≤ ℵ₀) (ciSup_le' fun i : ULift.{u+1} ℕ => level_bound hx hy i.down))

noncomputable def enc (x : ZFSet) (y : HStarTC x) :
    (transitiveClosure ({y.val} : ZFSet)).toSet ↪ x.toSet := y.property.some

noncomputable def code (x : ZFSet) (y : HStarTC x) :
    x.toSet × Set (x.toSet × x.toSet) :=
  (enc x y ⟨y.val,root _⟩,
    {p | ∃ a b : (transitiveClosure ({y.val} : ZFSet)).toSet,
      a.val ∈ b.val ∧ enc x y a = p.1 ∧ enc x y b = p.2})

lemma code_inj (x : ZFSet) : Function.Injective (code x) := by
  intro y z h
  have hr := congrArg Prod.snd h
  have hd : ∀ a : ZFSet, ∀ (ha : a ∈ transitiveClosure ({y.val} : ZFSet))
      (b : (transitiveClosure ({z.val} : ZFSet)).toSet),
      enc x y ⟨a,ha⟩ = enc x z b → a = b.val := by
    intro a
    induction a using ZFSet.inductionOn with
    | h a ih =>
      intro ha b hab
      ext w
      constructor
      · intro hw
        let w' : (transitiveClosure ({y.val} : ZFSet)).toSet := ⟨w, tc_trans _ _ ha hw⟩
        have hm : (enc x y w', enc x z b) ∈ (code x y).2 :=
          ⟨w',⟨a,ha⟩,hw,rfl,hab⟩
        rw [hr] at hm
        obtain ⟨c,d,hcd,hc,hd⟩ := hm
        have de := (enc x z).injective hd
        have ce := ih w hw w'.2 c hc.symm
        simpa [ce, de] using hcd
      · intro hw
        let w' : (transitiveClosure ({z.val} : ZFSet)).toSet := ⟨w, tc_trans _ _ b.2 hw⟩
        have hm : (enc x z w', enc x z b) ∈ (code x z).2 := ⟨w',b,hw,rfl,rfl⟩
        rw [← hr] at hm
        obtain ⟨c,d,hcd,hc,hd⟩ := hm
        have de := (enc x y).injective (hd.trans hab.symm)
        have hca : c.val ∈ a := by simpa [de] using hcd
        have ce := ih c.val hca c.2 w' hc
        change c.val = w at ce
        rwa [← ce]
  exact Subtype.ext (hd _ (root _) ⟨_,root _⟩ (congrArg Prod.fst h))

lemma count_tc (hx : ℵ₀ ≤ #x.toSet) : #(HStarTC x) ≤ 2 ^ #x.toSet := by
  apply (mk_le_of_injective (code_inj x)).trans
  rw [mk_prod, mk_set, mk_prod]
  simp only [lift_id, mul_eq_self hx]
  exact (mul_eq_max hx (hx.trans (le_of_lt (cantor _)))).le.trans
    (max_le (le_of_lt (cantor _)) le_rfl)

lemma pcard (x : ZFSet) : #x.powerset.toSet = 2 ^ #x.toSet := by
  change #x.powerset = 2 ^ #x
  rw [mk_congr (ZFSet.powersetEquiv x), mk_powerset]
  rfl

lemma lower_h (x : ZFSet) : 2 ^ #x.toSet ≤ #(HStar x) := by
  let t := x.card.ord.toZFSet
  have ht : t.IsTransitive := (ZFSet.isOrdinal_toZFSet _).isTransitive
  have hc : #t.toSet = #x.toSet := by
    change #t = #x
    simp [t, ZFSet.cardinalMk_coe_sort]
  have sub : t.powerset.toSet ⊆ HStar x := by
    intro a ha z hz
    have hat : a ⊆ t := ZFSet.mem_powerset.mp ha
    have hz' : z ∈ insert a t := tc_min (by intro b hb; rw [ZFSet.mem_singleton.mp hb]; exact ZFSet.mem_insert _ _)
      (by
        intro b hb
        rcases ZFSet.mem_insert_iff.mp hb with rfl | hb
        · exact fun c hc => ZFSet.mem_insert_of_mem _ (hat hc)
        · exact fun c hc => ZFSet.mem_insert_of_mem _ (ht b hb hc)) hz
    apply (Cardinal.le_def _ _).mp
    rw [← hc]
    apply mk_le_mk_of_subset
    rcases ZFSet.mem_insert_iff.mp hz' with rfl | hz'
    · exact hat
    · exact ht z hz'
  have hh := mk_le_mk_of_subset sub
  simpa [pcard, hc] using hh

lemma empty_tc : transitiveClosure ({∅} : ZFSet.{u}) = {∅} := by
  apply le_antisymm (tc_min (fun _ h => h) _) (tc_sub _)
  intro z hz
  rw [ZFSet.mem_singleton.mp hz]
  exact ZFSet.empty_subset _

lemma empty_h : HStar (∅ : ZFSet.{u}) = {∅} := by
  ext y
  constructor
  · intro hy
    apply Set.mem_singleton_iff.mpr
    apply (ZFSet.eq_empty y).mpr
    intro a ha
    exact ZFSet.notMem_empty _ ((hy y (root y)).some ⟨a,ha⟩).2
  · intro hy
    have : y = ∅ := hy
    subst y
    rw [HStar, Set.mem_setOf_eq, empty_tc]
    intro z hz
    rw [ZFSet.mem_singleton.mp hz]
    exact ⟨Function.Embedding.refl _⟩

lemma empty_htc : HStarTC (∅ : ZFSet.{u}) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro y hy
  exact ZFSet.notMem_empty _ (hy.some ⟨y,root y⟩).2

lemma singleton_htc : HStarTC ({∅} : ZFSet.{u}) = {∅} := by
  ext y
  constructor
  · intro hy
    apply Set.mem_singleton_iff.mpr
    apply (ZFSet.eq_empty y).mpr
    intro a ha
    have e := hy.some
    have he : e ⟨a,tc_trans _ _ (root y) ha⟩ = e ⟨y,root y⟩ :=
      Subtype.ext ((ZFSet.mem_singleton.mp (e _).2).trans (ZFSet.mem_singleton.mp (e _).2).symm)
    have hae : a = y := congrArg Subtype.val (e.injective he)
    exact ZFSet.mem_irrefl y (hae ▸ ha)
  · intro hy
    have : y = ∅ := hy
    subst y
    rw [HStarTC, Set.mem_setOf_eq, empty_tc]
    exact ⟨Function.Embedding.refl _⟩

lemma singleton_h (hy : y ∈ HStar ({∅} : ZFSet.{u})) :
    ({y} : ZFSet) ∈ HStar ({∅} : ZFSet) := by
  have he : ∀ n, iterSUnion (n+1) ({{y}} : ZFSet) = iterSUnion n ({y} : ZFSet) := by
    intro n
    induction n with
    | zero => simp [iterSUnion, ZFSet.sUnion_singleton]
    | succ n ih =>
      change ZFSet.sUnion (iterSUnion (n+1) ({{y}} : ZFSet)) = _
      rw [ih]
      rfl
  intro z hz
  obtain ⟨n,hn⟩ := tc_mem.mp hz
  cases n with
  | zero =>
    change z ∈ ({{y}} : ZFSet) at hn
    rw [ZFSet.mem_singleton.mp hn]
    apply (Cardinal.le_def _ _).mp
    simp [coe_single]
  | succ n =>
    rw [he] at hn
    exact hy z (tc_mem.mpr ⟨n,hn⟩)

def chain : ℕ → ZFSet.{u}
  | 0 => ∅
  | n+1 => {chain n}

lemma chain_inj : Function.Injective (chain : ℕ → ZFSet.{u}) := by
  have hr : ∀ n, (chain n : ZFSet.{u}).rank = (n : Ordinal.{u}) := by
    intro n
    induction n with
    | zero => simp [chain]
    | succ n ih => simp [chain, ZFSet.rank_singleton, ih, Order.succ_eq_add_one]
  intro a b h
  simpa [hr] using congrArg ZFSet.rank h

lemma singleton_inf : (HStar ({∅} : ZFSet.{u})).Infinite := by
  have h : ∀ n, chain n ∈ HStar ({∅} : ZFSet.{u}) := by
    intro n
    induction n with
    | zero =>
      change ∅ ∈ HStar ({∅} : ZFSet.{u})
      exact tc_h (by rw [singleton_htc]; rfl)
    | succ n ih => exact singleton_h ih
  exact Set.infinite_of_injective_forall_mem chain_inj h

end OMA.P_mo_471289

open OMA.P_mo_471289

theorem OMA.solution : type_of% @OMA.S_mo_471289.main := by
  refine ⟨fun x => ⟨tc_sub x,tc_trans x,fun _ => tc_min⟩,fun x _ => tc_h,?_,
    ⟨empty_h,empty_htc⟩,⟨singleton_inf,singleton_htc⟩⟩
  intro x hx
  have hc := Cardinal.aleph0_le_mk_iff.mpr (Set.infinite_coe_iff.mpr hx)
  have he : HStar x = HStarTC x := Set.Subset.antisymm (fun _ => h_tc hc) (fun _ => tc_h)
  refine ⟨he,Cardinal.eq.mp (le_antisymm ?_ ?_)⟩
  · rw [he]
    simpa [pcard] using count_tc hc
  · simpa [pcard] using lower_h x
