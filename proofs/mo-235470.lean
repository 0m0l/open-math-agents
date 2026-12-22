import OMAStatements.S_mo_235470
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Tactic.Group

open OMA.S_mo_235470

namespace OMA.P_mo_235470

/-! ### Basic GroupHom and Quotient Group Infrastructure -/

lemma groupHom_map_one {A B : Type} [Group A] [Group B] (f : GroupHom A B) :
    f.toFun 1 = 1 := by
  have h1 : f.toFun 1 * f.toFun 1 = f.toFun 1 := by
    rw [← f.map_mul, one_mul]
  have h2 := congrArg (fun z => (f.toFun 1)⁻¹ * z) h1
  rw [← mul_assoc, inv_mul_cancel, one_mul] at h2
  exact h2

lemma groupHom_map_inv {A B : Type} [Group A] [Group B] (f : GroupHom A B) (x : A) :
    f.toFun x⁻¹ = (f.toFun x)⁻¹ := by
  have hmul : f.toFun x * f.toFun x⁻¹ = 1 := by
    rw [← f.map_mul, mul_inv_cancel, groupHom_map_one]
  have h2 := congrArg (fun z => (f.toFun x)⁻¹ * z) hmul
  rw [← mul_assoc, inv_mul_cancel, one_mul, mul_one] at h2
  exact h2

def groupHomId (A : Type) [Group A] : GroupHom A A where
  toFun := id
  map_mul := fun _ _ => rfl

def groupHomComp {A B C : Type} [Group A] [Group B] [Group C]
    (g : GroupHom B C) (f : GroupHom A B) : GroupHom A C where
  toFun := fun x => g.toFun (f.toFun x)
  map_mul := fun x y => by rw [f.map_mul, g.map_mul]

def groupHomOfMonoidHom {A B : Type} [Group A] [Group B] (f : A →* B) : GroupHom A B where
  toFun := f
  map_mul := f.map_mul

def monoidHomOfGroupHom {A B : Type} [Group A] [Group B] (f : GroupHom A B) : A →* B where
  toFun := f.toFun
  map_one' := groupHom_map_one f
  map_mul' := f.map_mul

abbrev quotRel {G : Type} [Group G] (N : SubgroupP G) (x y : G) : Prop :=
  N.mem (x⁻¹ * y)

lemma quotRel_equiv {G : Type} [Group G] (N : SubgroupP G) :
    Equivalence (quotRel N) where
  refl x := by
    change N.mem (x⁻¹ * x)
    rw [inv_mul_cancel]
    exact N.one_mem
  symm {x y} h := by
    change N.mem (y⁻¹ * x)
    have hinv := N.inv_mem h
    simpa [mul_inv_rev, inv_inv] using hinv
  trans {x y z} hxy hyz := by
    change N.mem (x⁻¹ * z)
    have hmul := N.mul_mem hxy hyz
    simpa [mul_assoc] using hmul

lemma quotMk_eq_iff {G : Type} [Group G] (N : SubgroupP G) (x y : G) :
    Quot.mk (quotRel N) x = Quot.mk (quotRel N) y ↔ N.mem (x⁻¹ * y) := by
  constructor
  · intro h
    let P : Quot (quotRel N) → Prop := Quot.lift (fun z => N.mem (x⁻¹ * z))
      (fun a b hab => propext ⟨
        fun hxa => by
          have := N.mul_mem hxa hab
          simpa [mul_assoc] using this,
        fun hxb => by
          have := N.mul_mem hxb (N.inv_mem hab)
          simpa [mul_assoc] using this⟩)
    have hx : P (Quot.mk (quotRel N) x) := by
      change N.mem (x⁻¹ * x)
      rw [inv_mul_cancel]
      exact N.one_mem
    have hy : P (Quot.mk (quotRel N) y) := h ▸ hx
    exact hy
  · intro h
    exact Quot.sound h

abbrev quotGroup (G : Type) [Group G] (N : SubgroupP G)
    (hNorm : ∀ z x : G, N.mem x → N.mem (z * x * z⁻¹)) : Group (Quot (quotRel N)) where
  mul := fun u v => Quot.lift
    (fun x => Quot.lift (fun y => Quot.mk (quotRel N) (x * y))
      (fun b1 b2 hb => Quot.sound (by
        change N.mem ((x * b1)⁻¹ * (x * b2))
        have : (x * b1)⁻¹ * (x * b2) = b1⁻¹ * b2 := by group
        rw [this]
        exact hb)) v)
    (fun a1 a2 ha => by
      refine Quot.inductionOn v fun b => Quot.sound (by
        change N.mem ((a1 * b)⁻¹ * (a2 * b))
        have : (a1 * b)⁻¹ * (a2 * b) = b⁻¹ * (a1⁻¹ * a2) * b := by group
        rw [this]
        have hconj := hNorm b⁻¹ (a1⁻¹ * a2) ha
        simpa [inv_inv, mul_assoc] using hconj))
    u
  mul_assoc := fun x y z =>
    Quot.inductionOn x fun a => Quot.inductionOn y fun b => Quot.inductionOn z fun c =>
      congrArg (Quot.mk (quotRel N)) (mul_assoc a b c)
  one := Quot.mk (quotRel N) 1
  one_mul := fun x => Quot.inductionOn x fun a =>
    congrArg (Quot.mk (quotRel N)) (one_mul a)
  mul_one := fun x => Quot.inductionOn x fun a =>
    congrArg (Quot.mk (quotRel N)) (mul_one a)
  inv := Quot.lift (fun x => Quot.mk (quotRel N) x⁻¹)
    (fun a b hab => Quot.sound (by
      change N.mem (a⁻¹⁻¹ * b⁻¹)
      have : a⁻¹⁻¹ * b⁻¹ = a * (a⁻¹ * b)⁻¹ * a⁻¹ := by group
      rw [this]
      exact hNorm a (a⁻¹ * b)⁻¹ (N.inv_mem hab)))
  inv_mul_cancel := fun x => Quot.inductionOn x fun a =>
    congrArg (Quot.mk (quotRel N)) (inv_mul_cancel a)

lemma quotGroup_one_eq {G : Type} [Group G] (N : SubgroupP G)
    (hNorm : ∀ z x : G, N.mem x → N.mem (z * x * z⁻¹)) :
    (quotGroup G N hNorm).one = Quot.mk (quotRel N) 1 :=
  rfl

lemma quotGroup_mul_eq {G : Type} [Group G] (N : SubgroupP G)
    (hNorm : ∀ z x : G, N.mem x → N.mem (z * x * z⁻¹)) (x y : G) :
    (quotGroup G N hNorm).mul (Quot.mk (quotRel N) x) (Quot.mk (quotRel N) y) =
      Quot.mk (quotRel N) (x * y) :=
  rfl

lemma quotGroup_isInduced {G : Type} [Group G] (N : SubgroupP G)
    (hNorm : ∀ z x : G, N.mem x → N.mem (z * x * z⁻¹)) :
    @IsInducedGroupOp G (Quot (quotRel N)) _ (Quot.mk (quotRel N)) (quotGroup G N hNorm) :=
  ⟨rfl, fun _ _ => rfl⟩

/-! ### Part 1: Moore Complex and Absolute Homotopy Groups -/

lemma mooreMem_one (S : SimplicialGroup) (n : Nat) : mooreMem S n 1 := by
  cases n with
  | zero => trivial
  | succ k =>
    intro i hi
    exact groupHom_map_one (S.d k (i + 1) (by omega))

lemma mooreMem_mul (S : SimplicialGroup) (n : Nat) {x y : S.G n}
    (hx : mooreMem S n x) (hy : mooreMem S n y) : mooreMem S n (x * y) := by
  cases n with
  | zero => trivial
  | succ k =>
    intro i hi
    rw [(S.d k (i + 1) (by omega)).map_mul, hx i hi, hy i hi, one_mul]

lemma mooreMem_inv (S : SimplicialGroup) (n : Nat) {x : S.G n}
    (hx : mooreMem S n x) : mooreMem S n x⁻¹ := by
  cases n with
  | zero => trivial
  | succ k =>
    intro i hi
    rw [groupHom_map_inv, hx i hi, inv_one]

lemma mooreMem_conj (S : SimplicialGroup) (n : Nat) (z : S.G n) {x : S.G n}
    (hx : mooreMem S n x) : mooreMem S n (z * x * z⁻¹) := by
  cases n with
  | zero => trivial
  | succ k =>
    intro i hi
    rw [(S.d k (i + 1) (by omega)).map_mul, (S.d k (i + 1) (by omega)).map_mul,
      hx i hi, mul_one, ← (S.d k (i + 1) (by omega)).map_mul, mul_inv_cancel, groupHom_map_one]

def mooreSubgroup (S : SimplicialGroup) (n : Nat) : SubgroupP (S.G n) where
  mem := mooreMem S n
  one_mem := mooreMem_one S n
  mul_mem := mooreMem_mul S n
  inv_mem := mooreMem_inv S n

lemma mooreCycleMem_one (S : SimplicialGroup) (n : Nat) : mooreCycleMem S n 1 := by
  cases n with
  | zero => trivial
  | succ k => exact ⟨mooreMem_one S (k + 1), groupHom_map_one _⟩

lemma mooreCycleMem_mul (S : SimplicialGroup) (n : Nat) {x y : S.G n}
    (hx : mooreCycleMem S n x) (hy : mooreCycleMem S n y) : mooreCycleMem S n (x * y) := by
  cases n with
  | zero => trivial
  | succ k =>
    refine ⟨mooreMem_mul S (k + 1) hx.1 hy.1, ?_⟩
    rw [(S.d k 0 (Nat.zero_le (k + 1))).map_mul, hx.2, hy.2, one_mul]

lemma mooreCycleMem_inv (S : SimplicialGroup) (n : Nat) {x : S.G n}
    (hx : mooreCycleMem S n x) : mooreCycleMem S n x⁻¹ := by
  cases n with
  | zero => trivial
  | succ k =>
    refine ⟨mooreMem_inv S (k + 1) hx.1, ?_⟩
    rw [groupHom_map_inv, hx.2, inv_one]

def mooreCycleSubgroup (S : SimplicialGroup) (n : Nat) : SubgroupP (S.G n) where
  mem := mooreCycleMem S n
  one_mem := mooreCycleMem_one S n
  mul_mem := mooreCycleMem_mul S n
  inv_mem := mooreCycleMem_inv S n

lemma mooreBoundary_subset_cycle (S : SimplicialGroup) (n : Nat) {x : S.G n}
    (hx : mooreBoundaryMem S n x) : mooreCycleMem S n x := by
  rcases hx with ⟨y, hy, rfl⟩
  cases n with
  | zero => trivial
  | succ k =>
    refine ⟨?_, ?_⟩
    · intro i hi
      have hdd := S.d_d k 0 (i + 2) (Nat.zero_le (k + 1)) (by omega) (by omega) y
      have hsub : i + 2 - 1 = i + 1 := by omega
      have hy1 : (S.d (k + 1) (i + 2) (by omega)).toFun y = 1 := hy (i + 1) (by omega)
      rw [hy1, groupHom_map_one] at hdd
      simpa [hsub] using hdd.symm
    · have hdd := S.d_d k 0 1 (Nat.zero_le (k + 1)) (by omega) (by omega) y
      have hy0 : (S.d (k + 1) 1 (by omega)).toFun y = 1 := hy 0 (Nat.zero_le (k + 1))
      rw [hy0, groupHom_map_one] at hdd
      simpa using hdd.symm

lemma mooreBoundary_one (S : SimplicialGroup) (n : Nat) : mooreBoundaryMem S n 1 :=
  ⟨1, mooreMem_one S (n + 1), groupHom_map_one _⟩

lemma mooreBoundary_mul (S : SimplicialGroup) (n : Nat) {x y : S.G n}
    (hx : mooreBoundaryMem S n x) (hy : mooreBoundaryMem S n y) : mooreBoundaryMem S n (x * y) := by
  rcases hx with ⟨u, hu, rfl⟩
  rcases hy with ⟨v, hv, rfl⟩
  exact ⟨u * v, mooreMem_mul S (n + 1) hu hv, (S.d n 0 (Nat.zero_le (n + 1))).map_mul u v⟩

lemma mooreBoundary_inv (S : SimplicialGroup) (n : Nat) {x : S.G n}
    (hx : mooreBoundaryMem S n x) : mooreBoundaryMem S n x⁻¹ := by
  rcases hx with ⟨u, hu, rfl⟩
  exact ⟨u⁻¹, mooreMem_inv S (n + 1) hu, groupHom_map_inv (S.d n 0 (Nat.zero_le (n + 1))) u⟩

lemma mooreBoundary_conj (S : SimplicialGroup) (n : Nat) (z x : S.G n)
    (hz : mooreMem S n z) (hx : mooreBoundaryMem S n x) : mooreBoundaryMem S n (z * x * z⁻¹) := by
  rcases hx with ⟨y, hy, rfl⟩
  let sz := (S.s n 0 (Nat.zero_le n)).toFun z
  refine ⟨sz * y * sz⁻¹, ?_, ?_⟩
  · intro i hi
    rw [(S.d n (i + 1) (by omega)).map_mul, (S.d n (i + 1) (by omega)).map_mul,
      hy i hi, mul_one, ← (S.d n (i + 1) (by omega)).map_mul, mul_inv_cancel, groupHom_map_one]
  · have hd0 : (S.d n 0 (Nat.zero_le (n + 1))).toFun sz = z := S.d_s_eq n 0 (Nat.zero_le n) z
    rw [(S.d n 0 (Nat.zero_le (n + 1))).map_mul, (S.d n 0 (Nat.zero_le (n + 1))).map_mul,
      groupHom_map_inv, hd0]

def mooreBoundarySubgroupZ (S : SimplicialGroup) (n : Nat) :
    @SubgroupP {a : S.G n // mooreCycleMem S n a} (subgroupGroup (mooreCycleSubgroup S n)) :=
  @SubgroupP.mk {a : S.G n // mooreCycleMem S n a} (subgroupGroup (mooreCycleSubgroup S n))
    (fun x => mooreBoundaryMem S n x.1)
    (mooreBoundary_one S n)
    (fun hx hy => mooreBoundary_mul S n hx hy)
    (fun hx => mooreBoundary_inv S n hx)

lemma mooreBoundarySubgroupZ_norm (S : SimplicialGroup) (n : Nat)
    (z x : {a : S.G n // mooreCycleMem S n a}) (hx : mooreBoundaryMem S n x.1) :
    mooreBoundaryMem S n (z.1 * x.1 * z.1⁻¹) := by
  have hz : mooreMem S n z.1 := by
    cases n with
    | zero => trivial
    | succ k => exact z.2.1
  exact mooreBoundary_conj S n z.1 x.1 hz hx

lemma mooreCycle_comm_mem_boundary (S : SimplicialGroup) (k : Nat) (a b : S.G (k + 1))
    (ha : mooreCycleMem S (k + 1) a) (hb : mooreCycleMem S (k + 1) b) :
    mooreBoundaryMem S (k + 1) (a * b * a⁻¹ * b⁻¹) := by
  let u := (S.s (k + 1) 0 (Nat.zero_le (k + 1))).toFun a
  let v := (S.s (k + 1) 0 (Nat.zero_le (k + 1))).toFun b *
           ((S.s (k + 1) 1 (by omega)).toFun b)⁻¹
  refine ⟨u * v * u⁻¹ * v⁻¹, ?_, ?_⟩
  · intro i hi
    rcases i with _ | m
    · have hdv : (S.d (k + 1) 1 (by omega)).toFun v = 1 := by
        dsimp [v]
        rw [(S.d (k + 1) 1 (by omega)).map_mul, groupHom_map_inv,
          S.d_s_succ (k + 1) 0 (Nat.zero_le (k + 1)) b,
          S.d_s_eq (k + 1) 1 (by omega) b, mul_inv_cancel]
      rw [(S.d (k + 1) 1 (by omega)).map_mul, (S.d (k + 1) 1 (by omega)).map_mul,
        (S.d (k + 1) 1 (by omega)).map_mul, groupHom_map_inv, groupHom_map_inv, hdv]
      group
    · have hdu : (S.d (k + 1) (m + 2) (by omega)).toFun u = 1 := by
        dsimp [u]
        have hgt := S.d_s_gt k (m + 2) 0 (by omega) (Nat.zero_le (k + 1)) (by omega) a
        have hda : (S.d k (m + 1) (by omega)).toFun a = 1 := ha.1 m (by omega)
        simpa [show m + 2 - 1 = m + 1 from by omega, hda, groupHom_map_one] using hgt
      rw [(S.d (k + 1) (m + 2) (by omega)).map_mul, (S.d (k + 1) (m + 2) (by omega)).map_mul,
        (S.d (k + 1) (m + 2) (by omega)).map_mul, groupHom_map_inv, groupHom_map_inv, hdu]
      group
  · have hdu0 : (S.d (k + 1) 0 (Nat.zero_le (k + 2))).toFun u = a :=
      S.d_s_eq (k + 1) 0 (Nat.zero_le (k + 1)) a
    have hdv0 : (S.d (k + 1) 0 (Nat.zero_le (k + 2))).toFun v = b := by
      dsimp [v]
      have hlt := S.d_s_lt k 0 1 (Nat.zero_le (k + 1)) (by omega) (by omega) b
      rw [hb.2, groupHom_map_one] at hlt
      rw [(S.d (k + 1) 0 (Nat.zero_le (k + 2))).map_mul, groupHom_map_inv,
        S.d_s_eq (k + 1) 0 (Nat.zero_le (k + 1)) b, hlt, inv_one, mul_one]
    rw [(S.d (k + 1) 0 (Nat.zero_le (k + 2))).map_mul,
      (S.d (k + 1) 0 (Nat.zero_le (k + 2))).map_mul,
      (S.d (k + 1) 0 (Nat.zero_le (k + 2))).map_mul,
      groupHom_map_inv, groupHom_map_inv, hdu0, hdv0]

abbrev piGroup (S : SimplicialGroup) (n : Nat) : Group (OMA.S_mo_235470.PiType S n) :=
  @quotGroup _ (subgroupGroup (mooreCycleSubgroup S n)) (mooreBoundarySubgroupZ S n)
    (fun z x hx => mooreBoundarySubgroupZ_norm S n z x hx)

lemma piGroup_mul (S : SimplicialGroup) (n : Nat)
    (x y : {a : S.G n // mooreCycleMem S n a}) :
    (piGroup S n).mul (piMk S n x) (piMk S n y) =
      piMk S n ⟨x.1 * y.1, mooreCycleMem_mul S n x.2 y.2⟩ :=
  @quotGroup_mul_eq _ (subgroupGroup (mooreCycleSubgroup S n)) (mooreBoundarySubgroupZ S n)
    (fun z x hx => mooreBoundarySubgroupZ_norm S n z x hx) x y

lemma piMk_eq_iff (S : SimplicialGroup) (n : Nat)
    (x y : {a : S.G n // mooreCycleMem S n a}) :
    piMk S n x = piMk S n y ↔ mooreBoundaryMem S n (x.1⁻¹ * y.1) :=
  @quotMk_eq_iff _ (subgroupGroup (mooreCycleSubgroup S n)) (mooreBoundarySubgroupZ S n) x y

lemma piGroup_comm (S : SimplicialGroup) (n : Nat) (hn : n ≥ 1) (u v : OMA.S_mo_235470.PiType S n) :
    (piGroup S n).mul u v = (piGroup S n).mul v u := by
  rcases n with _ | k
  · omega
  · refine Quot.inductionOn u fun x => Quot.inductionOn v fun y => ?_
    change (piGroup S (k + 1)).mul (piMk S (k + 1) x) (piMk S (k + 1) y) =
      (piGroup S (k + 1)).mul (piMk S (k + 1) y) (piMk S (k + 1) x)
    rw [piGroup_mul, piGroup_mul, piMk_eq_iff]
    change mooreBoundaryMem S (k + 1) ((x.1 * y.1)⁻¹ * (y.1 * x.1))
    have hinv : (x.1 * y.1)⁻¹ * (y.1 * x.1) = y.1⁻¹ * x.1⁻¹ * (y.1⁻¹)⁻¹ * (x.1⁻¹)⁻¹ := by group
    rw [hinv]
    exact mooreCycle_comm_mem_boundary S k y.1⁻¹ x.1⁻¹
      (mooreCycleMem_inv S (k + 1) y.2) (mooreCycleMem_inv S (k + 1) x.2)

/-! ### Part 2: Relative Moore Homotopy Groups and Long Exact Sequence -/

lemma relCycleMem_one (S : SimplicialGroup) (H : SimplicialSubgroup S) (n : Nat) :
    relCycleMem S H n 1 := by
  refine ⟨mooreMem_one S (n + 1), ?_⟩
  rw [groupHom_map_one]
  exact (H.sub n).one_mem

lemma relCycleMem_mul (S : SimplicialGroup) (H : SimplicialSubgroup S) (n : Nat)
    {x y : S.G (n + 1)} (hx : relCycleMem S H n x) (hy : relCycleMem S H n y) :
    relCycleMem S H n (x * y) := by
  refine ⟨mooreMem_mul S (n + 1) hx.1 hy.1, ?_⟩
  rw [(S.d n 0 (Nat.zero_le (n + 1))).map_mul]
  exact (H.sub n).mul_mem hx.2 hy.2

lemma relCycleMem_inv (S : SimplicialGroup) (H : SimplicialSubgroup S) (n : Nat)
    {x : S.G (n + 1)} (hx : relCycleMem S H n x) :
    relCycleMem S H n x⁻¹ := by
  refine ⟨mooreMem_inv S (n + 1) hx.1, ?_⟩
  rw [groupHom_map_inv]
  exact (H.sub n).inv_mem hx.2

def relCycleSubgroup (S : SimplicialGroup) (H : SimplicialSubgroup S) (n : Nat) :
    SubgroupP (S.G (n + 1)) where
  mem := relCycleMem S H n
  one_mem := relCycleMem_one S H n
  mul_mem := relCycleMem_mul S H n
  inv_mem := relCycleMem_inv S H n

lemma relBoundary_subset_relCycle (S : SimplicialGroup) (H : SimplicialSubgroup S) (n : Nat)
    {x : S.G (n + 1)} (hx : relBoundaryMem S H n x) : relCycleMem S H n x := by
  rcases hx with ⟨b, h, hb, hh, hH, rfl⟩
  have hbc := mooreBoundary_subset_cycle S (n + 1) hb
  refine ⟨mooreMem_mul S (n + 1) hbc.1 hh, ?_⟩
  rw [(S.d n 0 (Nat.zero_le (n + 1))).map_mul, hbc.2, one_mul]
  exact H.d_closed n 0 (Nat.zero_le (n + 1)) h hH

lemma relBoundary_one (S : SimplicialGroup) (H : SimplicialSubgroup S) (n : Nat) :
    relBoundaryMem S H n 1 :=
  ⟨1, 1, mooreBoundary_one S (n + 1), mooreMem_one S (n + 1), (H.sub (n + 1)).one_mem, (mul_one 1).symm⟩

lemma relBoundary_mul (S : SimplicialGroup) (H : SimplicialSubgroup S) (n : Nat)
    {x y : S.G (n + 1)} (hx : relBoundaryMem S H n x) (hy : relBoundaryMem S H n y) :
    relBoundaryMem S H n (x * y) := by
  rcases hx with ⟨b1, h1, hb1, hh1, hH1, rfl⟩
  rcases hy with ⟨b2, h2, hb2, hh2, hH2, rfl⟩
  have hconj := mooreBoundary_conj S (n + 1) h1 b2 hh1 hb2
  refine ⟨b1 * (h1 * b2 * h1⁻¹), h1 * h2,
    mooreBoundary_mul S (n + 1) hb1 hconj,
    mooreMem_mul S (n + 1) hh1 hh2,
    (H.sub (n + 1)).mul_mem hH1 hH2, ?_⟩
  group

lemma relBoundary_inv (S : SimplicialGroup) (H : SimplicialSubgroup S) (n : Nat)
    {x : S.G (n + 1)} (hx : relBoundaryMem S H n x) :
    relBoundaryMem S H n x⁻¹ := by
  rcases hx with ⟨b, h, hb, hh, hH, rfl⟩
  have hconj := mooreBoundary_conj S (n + 1) h⁻¹ b⁻¹ (mooreMem_inv S (n + 1) hh)
    (mooreBoundary_inv S (n + 1) hb)
  refine ⟨h⁻¹ * b⁻¹ * h⁻¹⁻¹, h⁻¹, hconj,
    mooreMem_inv S (n + 1) hh, (H.sub (n + 1)).inv_mem hH, ?_⟩
  group

lemma relCycle_conj_mooreH (S : SimplicialGroup) (H : SimplicialSubgroup S) (n : Nat)
    (z h : S.G (n + 1)) (hz : relCycleMem S H n z) (hh : mooreMem S (n + 1) h)
    (hH : (H.sub (n + 1)).mem h) :
    relBoundaryMem S H n (z * h * z⁻¹) := by
  let z0 := (S.s n 0 (Nat.zero_le n)).toFun ((S.d n 0 (Nat.zero_le (n + 1))).toFun z)
  have hz0H : (H.sub (n + 1)).mem z0 := H.s_closed n 0 (Nat.zero_le n) _ hz.2
  let h1 := z0 * h * z0⁻¹
  have hh1 : mooreMem S (n + 1) h1 := mooreMem_conj S (n + 1) z0 hh
  have hh1H : (H.sub (n + 1)).mem h1 :=
    (H.sub (n + 1)).mul_mem ((H.sub (n + 1)).mul_mem hz0H hH) ((H.sub (n + 1)).inv_mem hz0H)
  let u := (S.s (n + 1) 0 (Nat.zero_le (n + 1))).toFun z *
           ((S.s (n + 1) 1 (by omega)).toFun z)⁻¹
  let v := (S.s (n + 1) 0 (Nat.zero_le (n + 1))).toFun h1
  have hw_moore : mooreMem S (n + 2) (u * v * u⁻¹ * v⁻¹) := by
    intro i hi
    rcases i with _ | m
    · have hdu : (S.d (n + 1) 1 (by omega)).toFun u = 1 := by
        dsimp [u]
        rw [(S.d (n + 1) 1 (by omega)).map_mul, groupHom_map_inv,
          S.d_s_succ (n + 1) 0 (Nat.zero_le (n + 1)) z,
          S.d_s_eq (n + 1) 1 (by omega) z, mul_inv_cancel]
      rw [(S.d (n + 1) 1 (by omega)).map_mul, (S.d (n + 1) 1 (by omega)).map_mul,
        (S.d (n + 1) 1 (by omega)).map_mul, groupHom_map_inv, groupHom_map_inv, hdu]
      group
    · have hdv : (S.d (n + 1) (m + 2) (by omega)).toFun v = 1 := by
        dsimp [v]
        have hgt := S.d_s_gt n (m + 2) 0 (by omega) (Nat.zero_le (n + 1)) (by omega) h1
        have hdh : (S.d n (m + 1) (by omega)).toFun h1 = 1 := hh1 m (by omega)
        simpa [show m + 2 - 1 = m + 1 from by omega, hdh, groupHom_map_one] using hgt
      rw [(S.d (n + 1) (m + 2) (by omega)).map_mul, (S.d (n + 1) (m + 2) (by omega)).map_mul,
        (S.d (n + 1) (m + 2) (by omega)).map_mul, groupHom_map_inv, groupHom_map_inv, hdv]
      group
  have hdu0 : (S.d (n + 1) 0 (Nat.zero_le (n + 2))).toFun u = z * z0⁻¹ := by
    dsimp [u, z0]
    have hlt := S.d_s_lt n 0 1 (Nat.zero_le (n + 1)) (by omega) (by omega) z
    rw [(S.d (n + 1) 0 (Nat.zero_le (n + 2))).map_mul, groupHom_map_inv,
      S.d_s_eq (n + 1) 0 (Nat.zero_le (n + 1)) z, hlt]
  have hdv0 : (S.d (n + 1) 0 (Nat.zero_le (n + 2))).toFun v = h1 :=
    S.d_s_eq (n + 1) 0 (Nat.zero_le (n + 1)) h1
  have hdw0 : (S.d (n + 1) 0 (Nat.zero_le (n + 2))).toFun (u * v * u⁻¹ * v⁻¹) =
      z * h * z⁻¹ * h1⁻¹ := by
    rw [(S.d (n + 1) 0 (Nat.zero_le (n + 2))).map_mul,
      (S.d (n + 1) 0 (Nat.zero_le (n + 2))).map_mul,
      (S.d (n + 1) 0 (Nat.zero_le (n + 2))).map_mul,
      groupHom_map_inv, groupHom_map_inv, hdu0, hdv0]
    dsimp [h1]
    group
  refine ⟨z * h * z⁻¹ * h1⁻¹, h1, ⟨u * v * u⁻¹ * v⁻¹, hw_moore, hdw0⟩, hh1, hh1H, ?_⟩
  group

lemma relBoundary_conj (S : SimplicialGroup) (H : SimplicialSubgroup S) (n : Nat)
    (z x : S.G (n + 1)) (hz : relCycleMem S H n z) (hx : relBoundaryMem S H n x) :
    relBoundaryMem S H n (z * x * z⁻¹) := by
  rcases hx with ⟨b, h, hb, hh, hH, rfl⟩
  have h1 : relBoundaryMem S H n (z * b * z⁻¹) :=
    ⟨z * b * z⁻¹, 1, mooreBoundary_conj S (n + 1) z b hz.1 hb,
      mooreMem_one S (n + 1), (H.sub (n + 1)).one_mem, (mul_one _).symm⟩
  have h2 : relBoundaryMem S H n (z * h * z⁻¹) :=
    relCycle_conj_mooreH S H n z h hz hh hH
  have heq : z * (b * h) * z⁻¹ = (z * b * z⁻¹) * (z * h * z⁻¹) := by group
  rw [heq]
  exact relBoundary_mul S H n h1 h2

def relBoundarySubgroupZ (S : SimplicialGroup) (H : SimplicialSubgroup S) (n : Nat) :
    @SubgroupP {a : S.G (n + 1) // relCycleMem S H n a} (subgroupGroup (relCycleSubgroup S H n)) :=
  @SubgroupP.mk {a : S.G (n + 1) // relCycleMem S H n a} (subgroupGroup (relCycleSubgroup S H n))
    (fun x => relBoundaryMem S H n x.1)
    (relBoundary_one S H n)
    (fun hx hy => relBoundary_mul S H n hx hy)
    (fun hx => relBoundary_inv S H n hx)

abbrev piRelGroup (S : SimplicialGroup) (H : SimplicialSubgroup S) (n : Nat) :
    Group (PiRelType S H n) :=
  @quotGroup _ (subgroupGroup (relCycleSubgroup S H n)) (relBoundarySubgroupZ S H n)
    (fun z x hx => relBoundary_conj S H n z.1 x.1 z.2 hx)

lemma piRelGroup_mul (S : SimplicialGroup) (H : SimplicialSubgroup S) (n : Nat)
    (x y : {a : S.G (n + 1) // relCycleMem S H n a}) :
    (piRelGroup S H n).mul (piRelMk S H n x) (piRelMk S H n y) =
      piRelMk S H n ⟨x.1 * y.1, relCycleMem_mul S H n x.2 y.2⟩ :=
  @quotGroup_mul_eq _ (subgroupGroup (relCycleSubgroup S H n)) (relBoundarySubgroupZ S H n)
    (fun z x hx => relBoundary_conj S H n z.1 x.1 z.2 hx) x y

lemma piRelMk_eq_iff (S : SimplicialGroup) (H : SimplicialSubgroup S) (n : Nat)
    (x y : {a : S.G (n + 1) // relCycleMem S H n a}) :
    piRelMk S H n x = piRelMk S H n y ↔ relBoundaryMem S H n (x.1⁻¹ * y.1) :=
  @quotMk_eq_iff _ (subgroupGroup (relCycleSubgroup S H n)) (relBoundarySubgroupZ S H n) x y

lemma relCycle_comm_mem_relBoundary (S : SimplicialGroup) (H : SimplicialSubgroup S) (k : Nat)
    (x y : S.G (k + 2)) (hx : relCycleMem S H (k + 1) x) (hy : relCycleMem S H (k + 1) y) :
    relBoundaryMem S H (k + 1) (x * y * x⁻¹ * y⁻¹) := by
  let sx0 := (S.s (k + 2) 0 (Nat.zero_le (k + 2))).toFun x
  let sx1 := (S.s (k + 2) 1 (by omega)).toFun x
  let sy0 := (S.s (k + 2) 0 (Nat.zero_le (k + 2))).toFun y
  let sy1 := (S.s (k + 2) 1 (by omega)).toFun y
  let sy2 := (S.s (k + 2) 2 (by omega)).toFun y
  let w1 := sx0 * sy0 * sx0⁻¹ * sy0⁻¹
  let w2 := (sx1 * (sy2⁻¹ * sy1) * sx1⁻¹ * (sy2⁻¹ * sy1)⁻¹)⁻¹
  let w := w1 * w2
  have hw_moore : mooreMem S (k + 3) w := by
    intro i hi
    rcases i with _ | _ | m
    · -- i = 0, face d_1
      have hd1_sx0 : (S.d (k + 2) 1 (by omega)).toFun sx0 = x :=
        S.d_s_succ (k + 2) 0 (Nat.zero_le (k + 2)) x
      have hd1_sx1 : (S.d (k + 2) 1 (by omega)).toFun sx1 = x :=
        S.d_s_eq (k + 2) 1 (by omega) x
      have hd1_sy0 : (S.d (k + 2) 1 (by omega)).toFun sy0 = y :=
        S.d_s_succ (k + 2) 0 (Nat.zero_le (k + 2)) y
      have hd1_sy1 : (S.d (k + 2) 1 (by omega)).toFun sy1 = y :=
        S.d_s_eq (k + 2) 1 (by omega) y
      have hd1_sy2 : (S.d (k + 2) 1 (by omega)).toFun sy2 = 1 := by
        dsimp [sy2]
        have hlt := S.d_s_lt (k + 1) 1 2 (by omega) (by omega) (by omega) y
        have hdy1 : (S.d (k + 1) 1 (by omega)).toFun y = 1 := hy.1 0 (Nat.zero_le (k + 1))
        rw [hdy1, groupHom_map_one] at hlt
        exact hlt
      have hd1_w1 : (S.d (k + 2) 1 (by omega)).toFun w1 = x * y * x⁻¹ * y⁻¹ := by
        dsimp [w1]
        rw [(S.d (k + 2) 1 (by omega)).map_mul, (S.d (k + 2) 1 (by omega)).map_mul,
          (S.d (k + 2) 1 (by omega)).map_mul, groupHom_map_inv, groupHom_map_inv,
          hd1_sx0, hd1_sy0]
      have hd1_w2 : (S.d (k + 2) 1 (by omega)).toFun w2 = (x * y * x⁻¹ * y⁻¹)⁻¹ := by
        dsimp [w2]
        rw [groupHom_map_inv, (S.d (k + 2) 1 (by omega)).map_mul,
          (S.d (k + 2) 1 (by omega)).map_mul, (S.d (k + 2) 1 (by omega)).map_mul,
          groupHom_map_inv, (S.d (k + 2) 1 (by omega)).map_mul, groupHom_map_inv,
          groupHom_map_inv, (S.d (k + 2) 1 (by omega)).map_mul, groupHom_map_inv,
          hd1_sx1, hd1_sy2, hd1_sy1, inv_one, one_mul]
      dsimp [w]
      rw [(S.d (k + 2) 1 (by omega)).map_mul, hd1_w1, hd1_w2, mul_inv_cancel]
    · -- i = 1, face d_2
      have hd2_sx0 : (S.d (k + 2) 2 (by omega)).toFun sx0 = 1 := by
        dsimp [sx0]
        have hgt := S.d_s_gt (k + 1) 2 0 (by omega) (Nat.zero_le (k + 2)) (by omega) x
        have hdx1 : (S.d (k + 1) 1 (by omega)).toFun x = 1 := hx.1 0 (Nat.zero_le (k + 1))
        simpa [hdx1, groupHom_map_one] using hgt
      have hd2_sy21 : (S.d (k + 2) 2 (by omega)).toFun (sy2⁻¹ * sy1) = 1 := by
        dsimp [sy2, sy1]
        rw [(S.d (k + 2) 2 (by omega)).map_mul, groupHom_map_inv,
          S.d_s_eq (k + 2) 2 (by omega) y,
          S.d_s_succ (k + 2) 1 (by omega) y, inv_mul_cancel]
      have hd2_w1 : (S.d (k + 2) 2 (by omega)).toFun w1 = 1 := by
        dsimp [w1]
        rw [(S.d (k + 2) 2 (by omega)).map_mul, (S.d (k + 2) 2 (by omega)).map_mul,
          (S.d (k + 2) 2 (by omega)).map_mul, groupHom_map_inv, groupHom_map_inv, hd2_sx0]
        group
      have hd2_w2 : (S.d (k + 2) 2 (by omega)).toFun w2 = 1 := by
        dsimp [w2]
        rw [groupHom_map_inv, (S.d (k + 2) 2 (by omega)).map_mul,
          (S.d (k + 2) 2 (by omega)).map_mul, (S.d (k + 2) 2 (by omega)).map_mul,
          groupHom_map_inv, groupHom_map_inv, hd2_sy21]
        group
      dsimp [w]
      rw [(S.d (k + 2) 2 (by omega)).map_mul, hd2_w1, hd2_w2, one_mul]
    · -- i = m + 2, face d_{m+3}
      have hd_sx0 : (S.d (k + 2) (m + 3) (by omega)).toFun sx0 = 1 := by
        dsimp [sx0]
        have hgt := S.d_s_gt (k + 1) (m + 3) 0 (by omega) (Nat.zero_le (k + 2)) (by omega) x
        have hdx : (S.d (k + 1) (m + 2) (by omega)).toFun x = 1 := hx.1 (m + 1) (by omega)
        simpa [show m + 3 - 1 = m + 2 from by omega, hdx, groupHom_map_one] using hgt
      have hd_sx1 : (S.d (k + 2) (m + 3) (by omega)).toFun sx1 = 1 := by
        dsimp [sx1]
        have hgt := S.d_s_gt (k + 1) (m + 3) 1 (by omega) (by omega) (by omega) x
        have hdx : (S.d (k + 1) (m + 2) (by omega)).toFun x = 1 := hx.1 (m + 1) (by omega)
        simpa [show m + 3 - 1 = m + 2 from by omega, hdx, groupHom_map_one] using hgt
      have hd_w1 : (S.d (k + 2) (m + 3) (by omega)).toFun w1 = 1 := by
        dsimp [w1]
        rw [(S.d (k + 2) (m + 3) (by omega)).map_mul,
          (S.d (k + 2) (m + 3) (by omega)).map_mul,
          (S.d (k + 2) (m + 3) (by omega)).map_mul,
          groupHom_map_inv, groupHom_map_inv, hd_sx0]
        group
      have hd_w2 : (S.d (k + 2) (m + 3) (by omega)).toFun w2 = 1 := by
        dsimp [w2]
        rw [groupHom_map_inv,
          (S.d (k + 2) (m + 3) (by omega)).map_mul,
          (S.d (k + 2) (m + 3) (by omega)).map_mul,
          (S.d (k + 2) (m + 3) (by omega)).map_mul,
          groupHom_map_inv, groupHom_map_inv, hd_sx1]
        group
      dsimp [w]
      rw [(S.d (k + 2) (m + 3) (by omega)).map_mul, hd_w1, hd_w2, one_mul]
  let a := (S.d (k + 1) 0 (Nat.zero_le (k + 2))).toFun x
  let b := (S.d (k + 1) 0 (Nat.zero_le (k + 2))).toFun y
  let sa0 := (S.s (k + 1) 0 (Nat.zero_le (k + 1))).toFun a
  let sb0 := (S.s (k + 1) 0 (Nat.zero_le (k + 1))).toFun b
  let sb1 := (S.s (k + 1) 1 (by omega)).toFun b
  let h := (sa0 * (sb1⁻¹ * sb0) * sa0⁻¹ * (sb1⁻¹ * sb0)⁻¹)⁻¹
  have hd0_w : (S.d (k + 2) 0 (Nat.zero_le (k + 3))).toFun w =
      (x * y * x⁻¹ * y⁻¹) * h := by
    have hd0_sx0 : (S.d (k + 2) 0 (Nat.zero_le (k + 3))).toFun sx0 = x :=
      S.d_s_eq (k + 2) 0 (Nat.zero_le (k + 2)) x
    have hd0_sy0 : (S.d (k + 2) 0 (Nat.zero_le (k + 3))).toFun sy0 = y :=
      S.d_s_eq (k + 2) 0 (Nat.zero_le (k + 2)) y
    have hd0_sx1 : (S.d (k + 2) 0 (Nat.zero_le (k + 3))).toFun sx1 = sa0 :=
      S.d_s_lt (k + 1) 0 1 (Nat.zero_le (k + 2)) (by omega) (by omega) x
    have hd0_sy1 : (S.d (k + 2) 0 (Nat.zero_le (k + 3))).toFun sy1 = sb0 :=
      S.d_s_lt (k + 1) 0 1 (Nat.zero_le (k + 2)) (by omega) (by omega) y
    have hd0_sy2 : (S.d (k + 2) 0 (Nat.zero_le (k + 3))).toFun sy2 = sb1 :=
      S.d_s_lt (k + 1) 0 2 (Nat.zero_le (k + 2)) (by omega) (by omega) y
    dsimp [w, w1, w2, h]
    rw [(S.d (k + 2) 0 (Nat.zero_le (k + 3))).map_mul,
      (S.d (k + 2) 0 (Nat.zero_le (k + 3))).map_mul,
      (S.d (k + 2) 0 (Nat.zero_le (k + 3))).map_mul,
      (S.d (k + 2) 0 (Nat.zero_le (k + 3))).map_mul,
      groupHom_map_inv, groupHom_map_inv, groupHom_map_inv,
      (S.d (k + 2) 0 (Nat.zero_le (k + 3))).map_mul,
      (S.d (k + 2) 0 (Nat.zero_le (k + 3))).map_mul,
      (S.d (k + 2) 0 (Nat.zero_le (k + 3))).map_mul,
      groupHom_map_inv,
      (S.d (k + 2) 0 (Nat.zero_le (k + 3))).map_mul,
      groupHom_map_inv, groupHom_map_inv,
      (S.d (k + 2) 0 (Nat.zero_le (k + 3))).map_mul,
      groupHom_map_inv,
      hd0_sx0, hd0_sy0, hd0_sx1, hd0_sy1, hd0_sy2]
  have hh_moore : mooreMem S (k + 2) h := by
    intro i hi
    rcases i with _ | m
    · have hd1_b : (S.d (k + 1) 1 (by omega)).toFun (sb1⁻¹ * sb0) = 1 := by
        dsimp [sb1, sb0]
        rw [(S.d (k + 1) 1 (by omega)).map_mul, groupHom_map_inv,
          S.d_s_eq (k + 1) 1 (by omega) b,
          S.d_s_succ (k + 1) 0 (Nat.zero_le (k + 1)) b, inv_mul_cancel]
      dsimp [h]
      rw [groupHom_map_inv, (S.d (k + 1) 1 (by omega)).map_mul,
        (S.d (k + 1) 1 (by omega)).map_mul, (S.d (k + 1) 1 (by omega)).map_mul,
        groupHom_map_inv, groupHom_map_inv, hd1_b]
      group
    · have hd_a : (S.d k (m + 1) (by omega)).toFun a = 1 := by
        dsimp [a]
        have hdd := S.d_d k 0 (m + 2) (Nat.zero_le (k + 1)) (by omega) (by omega) x
        have hdx : (S.d (k + 1) (m + 2) (by omega)).toFun x = 1 := hx.1 (m + 1) (by omega)
        rw [hdx, groupHom_map_one] at hdd
        simpa using hdd.symm
      have hd_sa0 : (S.d (k + 1) (m + 2) (by omega)).toFun sa0 = 1 := by
        dsimp [sa0]
        have hgt := S.d_s_gt k (m + 2) 0 (by omega) (Nat.zero_le (k + 1)) (by omega) a
        simpa [hd_a, groupHom_map_one] using hgt
      dsimp [h]
      rw [groupHom_map_inv, (S.d (k + 1) (m + 2) (by omega)).map_mul,
        (S.d (k + 1) (m + 2) (by omega)).map_mul, (S.d (k + 1) (m + 2) (by omega)).map_mul,
        groupHom_map_inv, groupHom_map_inv, hd_sa0]
      group
  have hh_H : (H.sub (k + 2)).mem h := by
    have hsa0H : (H.sub (k + 2)).mem sa0 := H.s_closed (k + 1) 0 (Nat.zero_le (k + 1)) a hx.2
    have hsb0H : (H.sub (k + 2)).mem sb0 := H.s_closed (k + 1) 0 (Nat.zero_le (k + 1)) b hy.2
    have hsb1H : (H.sub (k + 2)).mem sb1 := H.s_closed (k + 1) 1 (by omega) b hy.2
    have hsbH : (H.sub (k + 2)).mem (sb1⁻¹ * sb0) :=
      (H.sub (k + 2)).mul_mem ((H.sub (k + 2)).inv_mem hsb1H) hsb0H
    exact (H.sub (k + 2)).inv_mem ((H.sub (k + 2)).mul_mem
      ((H.sub (k + 2)).mul_mem ((H.sub (k + 2)).mul_mem hsa0H hsbH)
        ((H.sub (k + 2)).inv_mem hsa0H))
      ((H.sub (k + 2)).inv_mem hsbH))
  refine ⟨(S.d (k + 2) 0 (Nat.zero_le (k + 3))).toFun w, h⁻¹,
    ⟨w, hw_moore, rfl⟩, mooreMem_inv S (k + 2) hh_moore, (H.sub (k + 2)).inv_mem hh_H, ?_⟩
  rw [hd0_w]
  group

lemma piRelGroup_comm (S : SimplicialGroup) (H : SimplicialSubgroup S) (n : Nat) (hn : n ≥ 1)
    (u v : PiRelType S H n) :
    (piRelGroup S H n).mul u v = (piRelGroup S H n).mul v u := by
  rcases n with _ | k
  · omega
  · refine Quot.inductionOn u fun x => Quot.inductionOn v fun y => ?_
    change (piRelGroup S H (k + 1)).mul (piRelMk S H (k + 1) x) (piRelMk S H (k + 1) y) =
      (piRelGroup S H (k + 1)).mul (piRelMk S H (k + 1) y) (piRelMk S H (k + 1) x)
    rw [piRelGroup_mul, piRelGroup_mul, piRelMk_eq_iff]
    change relBoundaryMem S H (k + 1) ((x.1 * y.1)⁻¹ * (y.1 * x.1))
    have hinv : (x.1 * y.1)⁻¹ * (y.1 * x.1) = y.1⁻¹ * x.1⁻¹ * (y.1⁻¹)⁻¹ * (x.1⁻¹)⁻¹ := by group
    rw [hinv]
    exact relCycle_comm_mem_relBoundary S H k y.1⁻¹ x.1⁻¹
      (relCycleMem_inv S H (k + 1) y.2) (relCycleMem_inv S H (k + 1) x.2)

lemma subMooreMem_of_mooreMem (S : SimplicialGroup) (H : SimplicialSubgroup S) (n : Nat)
    (x : {a : S.G n // (H.sub n).mem a}) :
    mooreMem (subSimplicialGroup S H) n x ↔ mooreMem S n x.1 := by
  cases n with
  | zero => simp [mooreMem]
  | succ k =>
    constructor
    · intro hx i hi
      exact congrArg Subtype.val (hx i hi)
    · intro hx i hi
      exact Subtype.ext (hx i hi)

lemma subMooreCycleMem_of_mooreCycleMem (S : SimplicialGroup) (H : SimplicialSubgroup S) (n : Nat)
    (x : {a : S.G n // (H.sub n).mem a}) :
    mooreCycleMem (subSimplicialGroup S H) n x ↔ mooreCycleMem S n x.1 := by
  cases n with
  | zero => simp [mooreCycleMem]
  | succ k =>
    dsimp only [mooreCycleMem]
    rw [subMooreMem_of_mooreMem]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, congrArg Subtype.val h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, Subtype.ext h2⟩

def relLesIMap (S : SimplicialGroup) (H : SimplicialSubgroup S) (n : Nat) :
    @GroupHom (OMA.S_mo_235470.PiType (subSimplicialGroup S H) n) (OMA.S_mo_235470.PiType S n)
      (piGroup (subSimplicialGroup S H) n) (piGroup S n) :=
  @GroupHom.mk (OMA.S_mo_235470.PiType (subSimplicialGroup S H) n) (OMA.S_mo_235470.PiType S n)
    (piGroup (subSimplicialGroup S H) n) (piGroup S n)
    (Quot.lift
      (fun x => piMk S n ⟨x.1.1, (subMooreCycleMem_of_mooreCycleMem S H n x.1).mp x.2⟩)
      (fun x y hxy => Quot.sound (by
        rcases hxy with ⟨w, hw, hdw⟩
        change mooreBoundaryMem S n (x.1.1⁻¹ * y.1.1)
        refine ⟨w.1, (subMooreMem_of_mooreMem S H (n + 1) w).mp hw, ?_⟩
        exact congrArg Subtype.val hdw)))
    (fun u v => Quot.inductionOn u fun x => Quot.inductionOn v fun y => by
      refine Eq.trans (congrArg _ (piGroup_mul (subSimplicialGroup S H) n x y)) ?_
      refine Eq.trans ?_ (piGroup_mul S n
        ⟨x.1.1, (subMooreCycleMem_of_mooreCycleMem S H n x.1).mp x.2⟩
        ⟨y.1.1, (subMooreCycleMem_of_mooreCycleMem S H n y.1).mp y.2⟩).symm
      rfl)

def relLesJMap (S : SimplicialGroup) (H : SimplicialSubgroup S) (n : Nat) :
    @GroupHom (OMA.S_mo_235470.PiType S (n + 1)) (PiRelType S H n)
      (piGroup S (n + 1)) (piRelGroup S H n) :=
  @GroupHom.mk (OMA.S_mo_235470.PiType S (n + 1)) (PiRelType S H n)
    (piGroup S (n + 1)) (piRelGroup S H n)
    (Quot.lift
      (fun x => piRelMk S H n ⟨x.1, ⟨x.2.1, by rw [x.2.2]; exact (H.sub n).one_mem⟩⟩)
      (fun x y hxy => Quot.sound (by
        change relBoundaryMem S H n (x.1⁻¹ * y.1)
        exact ⟨x.1⁻¹ * y.1, 1, hxy, mooreMem_one S (n + 1), (H.sub (n + 1)).one_mem, (mul_one _).symm⟩)))
    (fun u v => Quot.inductionOn u fun x => Quot.inductionOn v fun y => by
      refine Eq.trans (congrArg _ (piGroup_mul S (n + 1) x y)) ?_
      refine Eq.trans ?_ (piRelGroup_mul S H n
        ⟨x.1, ⟨x.2.1, by rw [x.2.2]; exact (H.sub n).one_mem⟩⟩
        ⟨y.1, ⟨y.2.1, by rw [y.2.2]; exact (H.sub n).one_mem⟩⟩).symm
      rfl)

lemma relCycle_d0_cycle (S : SimplicialGroup) (H : SimplicialSubgroup S) (n : Nat)
    (x : S.G (n + 1)) (hx : relCycleMem S H n x) :
    mooreCycleMem (subSimplicialGroup S H) n
      ⟨(S.d n 0 (Nat.zero_le (n + 1))).toFun x, hx.2⟩ := by
  rw [subMooreCycleMem_of_mooreCycleMem]
  cases n with
  | zero => trivial
  | succ k =>
    refine ⟨?_, ?_⟩
    · intro i hi
      have hdd := S.d_d k 0 (i + 2) (Nat.zero_le (k + 1)) (by omega) (by omega) x
      have hdx : (S.d (k + 1) (i + 2) (by omega)).toFun x = 1 := hx.1 (i + 1) (by omega)
      rw [hdx, groupHom_map_one] at hdd
      simpa using hdd.symm
    · have hdd := S.d_d k 0 1 (Nat.zero_le (k + 1)) (by omega) (by omega) x
      have hdx : (S.d (k + 1) 1 (by omega)).toFun x = 1 := hx.1 0 (Nat.zero_le (k + 1))
      rw [hdx, groupHom_map_one] at hdd
      simpa using hdd.symm

def relLesDMap (S : SimplicialGroup) (H : SimplicialSubgroup S) (n : Nat) :
    @GroupHom (PiRelType S H n) (OMA.S_mo_235470.PiType (subSimplicialGroup S H) n)
      (piRelGroup S H n) (piGroup (subSimplicialGroup S H) n) :=
  @GroupHom.mk (PiRelType S H n) (OMA.S_mo_235470.PiType (subSimplicialGroup S H) n)
    (piRelGroup S H n) (piGroup (subSimplicialGroup S H) n)
    (Quot.lift
      (fun x => piMk (subSimplicialGroup S H) n
        ⟨⟨(S.d n 0 (Nat.zero_le (n + 1))).toFun x.1, x.2.2⟩, relCycle_d0_cycle S H n x.1 x.2⟩)
      (fun x y hxy => Quot.sound (by
        rcases hxy with ⟨b, h, hb, hh, hH, hmul⟩
        change mooreBoundaryMem (subSimplicialGroup S H) n
          (⟨(S.d n 0 (Nat.zero_le (n + 1))).toFun x.1, x.2.2⟩⁻¹ *
           ⟨(S.d n 0 (Nat.zero_le (n + 1))).toFun y.1, y.2.2⟩)
        refine ⟨⟨h, hH⟩, (subMooreMem_of_mooreMem S H (n + 1) ⟨h, hH⟩).mpr hh, Subtype.ext ?_⟩
        change (S.d n 0 (Nat.zero_le (n + 1))).toFun h =
          ((S.d n 0 (Nat.zero_le (n + 1))).toFun x.1)⁻¹ * (S.d n 0 (Nat.zero_le (n + 1))).toFun y.1
        have hbc := mooreBoundary_subset_cycle S (n + 1) hb
        have hd0_xy : (S.d n 0 (Nat.zero_le (n + 1))).toFun (x.1⁻¹ * y.1) =
            (S.d n 0 (Nat.zero_le (n + 1))).toFun h := by
          rw [hmul, (S.d n 0 (Nat.zero_le (n + 1))).map_mul, hbc.2, one_mul]
        rw [← hd0_xy, (S.d n 0 (Nat.zero_le (n + 1))).map_mul, groupHom_map_inv])))
    (fun u v => Quot.inductionOn u fun x => Quot.inductionOn v fun y => by
      refine Eq.trans (congrArg _ (piRelGroup_mul S H n x y)) ?_
      refine Eq.trans ?_ (piGroup_mul (subSimplicialGroup S H) n
        ⟨⟨(S.d n 0 (Nat.zero_le (n + 1))).toFun x.1, x.2.2⟩, relCycle_d0_cycle S H n x.1 x.2⟩
        ⟨⟨(S.d n 0 (Nat.zero_le (n + 1))).toFun y.1, y.2.2⟩, relCycle_d0_cycle S H n y.1 y.2⟩).symm
      change piMk (subSimplicialGroup S H) n _ = piMk (subSimplicialGroup S H) n _
      apply congrArg (piMk (subSimplicialGroup S H) n)
      apply Subtype.ext
      apply Subtype.ext
      exact (S.d n 0 (Nat.zero_le (n + 1))).map_mul x.1 y.1)

lemma relLes_exact_S (S : SimplicialGroup) (H : SimplicialSubgroup S) (n : Nat) (x : OMA.S_mo_235470.PiType S (n + 1)) :
    (∃ y, @GroupHom.toFun _ _ (piGroup (subSimplicialGroup S H) (n + 1)) (piGroup S (n + 1))
        (relLesIMap S H (n + 1)) y = x) ↔
      @GroupHom.toFun _ _ (piGroup S (n + 1)) (piRelGroup S H n) (relLesJMap S H n) x =
        (piRelGroup S H n).one := by
  refine Quot.inductionOn x fun a => ?_
  have h1rel : (piRelGroup S H n).one = piRelMk S H n ⟨1, relCycleMem_one S H n⟩ :=
    @quotGroup_one_eq _ (subgroupGroup (relCycleSubgroup S H n)) (relBoundarySubgroupZ S H n) _
  constructor
  · rintro ⟨y, hy⟩
    refine Quot.inductionOn y (fun b hb => ?_) hy
    rw [← hb]
    dsimp [relLesJMap, relLesIMap, piMk]
    rw [h1rel, piRelMk_eq_iff]
    dsimp
    rw [mul_one]
    have hbc := (subMooreCycleMem_of_mooreCycleMem S H (n + 1) b.1).mp b.2
    have hmem : relBoundaryMem S H n b.1.1 :=
      ⟨1, b.1.1, mooreBoundary_one S (n + 1), hbc.1, b.1.2, (one_mul _).symm⟩
    exact relBoundary_inv S H n hmem
  · intro hj
    dsimp [relLesJMap, piMk] at hj
    rw [h1rel, piRelMk_eq_iff] at hj
    dsimp at hj
    rw [mul_one] at hj
    have hja := relBoundary_inv S H n hj
    rw [inv_inv] at hja
    rcases hja with ⟨b, h, hb, hh, hH, habh⟩
    have hbc := mooreBoundary_subset_cycle S (n + 1) hb
    have hdh0 : (S.d n 0 (Nat.zero_le (n + 1))).toFun h = 1 := by
      have ha0 := a.2.2
      rw [habh, (S.d n 0 (Nat.zero_le (n + 1))).map_mul, hbc.2, one_mul] at ha0
      exact ha0
    have hch : mooreCycleMem (subSimplicialGroup S H) (n + 1) ⟨h, hH⟩ :=
      (subMooreCycleMem_of_mooreCycleMem S H (n + 1) ⟨h, hH⟩).mpr ⟨hh, hdh0⟩
    refine ⟨piMk (subSimplicialGroup S H) (n + 1) ⟨⟨h, hH⟩, hch⟩, ?_⟩
    dsimp [relLesIMap, piMk]
    change piMk S (n + 1) ⟨h, ⟨hh, hdh0⟩⟩ = piMk S (n + 1) a
    rw [piMk_eq_iff]
    change mooreBoundaryMem S (n + 1) (h⁻¹ * a.1)
    rw [habh]
    have hinv : h⁻¹ * (b * h) = h⁻¹ * b * (h⁻¹)⁻¹ := by group
    rw [hinv]
    exact mooreBoundary_conj S (n + 1) h⁻¹ b (mooreMem_inv S (n + 1) hh) hb

lemma relLes_exact_rel (S : SimplicialGroup) (H : SimplicialSubgroup S) (n : Nat) (x : PiRelType S H n) :
    (∃ y, @GroupHom.toFun _ _ (piGroup S (n + 1)) (piRelGroup S H n) (relLesJMap S H n) y = x) ↔
      @GroupHom.toFun _ _ (piRelGroup S H n) (piGroup (subSimplicialGroup S H) n)
        (relLesDMap S H n) x = (piGroup (subSimplicialGroup S H) n).one := by
  refine Quot.inductionOn x fun a => ?_
  have h1H : (piGroup (subSimplicialGroup S H) n).one =
      piMk (subSimplicialGroup S H) n ⟨1, mooreCycleMem_one (subSimplicialGroup S H) n⟩ :=
    @quotGroup_one_eq _ (subgroupGroup (mooreCycleSubgroup (subSimplicialGroup S H) n))
      (mooreBoundarySubgroupZ (subSimplicialGroup S H) n) _
  constructor
  · rintro ⟨y, hy⟩
    refine Quot.inductionOn y (fun b hb => ?_) hy
    rw [← hb]
    dsimp [relLesDMap, relLesJMap, piRelMk]
    rw [h1H, piMk_eq_iff]
    dsimp
    rw [mul_one]
    refine ⟨⟨1, (H.sub (n + 1)).one_mem⟩, mooreMem_one (subSimplicialGroup S H) (n + 1), ?_⟩
    apply Subtype.ext
    change (S.d n 0 (Nat.zero_le (n + 1))).toFun 1 = ((S.d n 0 (Nat.zero_le (n + 1))).toFun b.1)⁻¹
    rw [groupHom_map_one, b.2.2, inv_one]
  · intro hd
    dsimp [relLesDMap, piRelMk] at hd
    rw [h1H, piMk_eq_iff] at hd
    dsimp at hd
    rw [mul_one] at hd
    rcases hd with ⟨h, hh, hdh⟩
    have hhS : mooreMem S (n + 1) h.1 := (subMooreMem_of_mooreMem S H (n + 1) h).mp hh
    have hdhS : (S.d n 0 (Nat.zero_le (n + 1))).toFun h.1 =
        ((S.d n 0 (Nat.zero_le (n + 1))).toFun a.1)⁻¹ := congrArg Subtype.val hdh
    have hz : mooreCycleMem S (n + 1) (a.1 * h.1) := by
      refine ⟨mooreMem_mul S (n + 1) a.2.1 hhS, ?_⟩
      rw [(S.d n 0 (Nat.zero_le (n + 1))).map_mul, hdhS, mul_inv_cancel]
    refine ⟨piMk S (n + 1) ⟨a.1 * h.1, hz⟩, ?_⟩
    dsimp [relLesJMap, piMk]
    change piRelMk S H n ⟨a.1 * h.1, _⟩ = piRelMk S H n a
    rw [piRelMk_eq_iff]
    change relBoundaryMem S H n ((a.1 * h.1)⁻¹ * a.1)
    have heq : (a.1 * h.1)⁻¹ * a.1 = 1 * h.1⁻¹ := by group
    rw [heq]
    exact ⟨1, h.1⁻¹, mooreBoundary_one S (n + 1), mooreMem_inv S (n + 1) hhS, (H.sub (n + 1)).inv_mem h.2, rfl⟩

lemma relLes_exact_H (S : SimplicialGroup) (H : SimplicialSubgroup S) (n : Nat)
    (x : OMA.S_mo_235470.PiType (subSimplicialGroup S H) n) :
    (∃ y, @GroupHom.toFun _ _ (piRelGroup S H n) (piGroup (subSimplicialGroup S H) n)
        (relLesDMap S H n) y = x) ↔
      @GroupHom.toFun _ _ (piGroup (subSimplicialGroup S H) n) (piGroup S n)
        (relLesIMap S H n) x = (piGroup S n).one := by
  refine Quot.inductionOn x fun a => ?_
  have h1S : (piGroup S n).one = piMk S n ⟨1, mooreCycleMem_one S n⟩ :=
    @quotGroup_one_eq _ (subgroupGroup (mooreCycleSubgroup S n))
      (mooreBoundarySubgroupZ S n) _
  constructor
  · rintro ⟨y, hy⟩
    refine Quot.inductionOn y (fun b hb => ?_) hy
    rw [← hb]
    dsimp [relLesIMap, relLesDMap]
    change piMk S n ⟨(S.d n 0 (Nat.zero_le (n + 1))).toFun b.1, _⟩ = (piGroup S n).one
    rw [h1S, piMk_eq_iff]
    dsimp
    rw [mul_one]
    exact mooreBoundary_inv S n ⟨b.1, b.2.1, rfl⟩
  · intro hi
    dsimp [relLesIMap] at hi
    rw [h1S] at hi
    change piMk S n ⟨a.1.1, _⟩ = piMk S n ⟨1, mooreCycleMem_one S n⟩ at hi
    rw [piMk_eq_iff] at hi
    dsimp at hi
    rw [mul_one] at hi
    have hia : mooreBoundaryMem S n a.1.1 := by simpa using mooreBoundary_inv S n hi
    rcases hia with ⟨y, hy, hdy⟩
    have hyc : relCycleMem S H n y := ⟨hy, by rw [hdy]; exact a.1.2⟩
    refine ⟨piRelMk S H n ⟨y, hyc⟩, ?_⟩
    dsimp [relLesDMap, piRelMk]
    change piMk (subSimplicialGroup S H) n ⟨⟨(S.d n 0 (Nat.zero_le (n + 1))).toFun y, hyc.2⟩, _⟩ =
      piMk (subSimplicialGroup S H) n a
    rw [piMk_eq_iff]
    have hsub : (⟨(S.d n 0 (Nat.zero_le (n + 1))).toFun y, hyc.2⟩ : (subSimplicialGroup S H).G n) = a.1 :=
      Subtype.ext hdy
    change mooreBoundaryMem (subSimplicialGroup S H) n
      (⟨(S.d n 0 (Nat.zero_le (n + 1))).toFun y, hyc.2⟩⁻¹ * a.1)
    rw [hsub, inv_mul_cancel]
    exact mooreBoundary_one (subSimplicialGroup S H) n

/-! ### Part 3: Abelianization, Relative Moore Homology, and Hurewicz Ladder -/

def simpAbelianization (S : SimplicialGroup) : SimplicialGroup where
  G := fun n => Abelianization (S.G n)
  grp := fun _ => inferInstance
  d := fun n i hi => groupHomOfMonoidHom (Abelianization.map (monoidHomOfGroupHom (S.d n i hi)))
  s := fun n i hi => groupHomOfMonoidHom (Abelianization.map (monoidHomOfGroupHom (S.s n i hi)))
  d_d := fun n i j hi hj hij x => QuotientGroup.induction_on x fun a =>
    congrArg Abelianization.of (S.d_d n i j hi hj hij a)
  s_s := fun n i j hi hj hij x => QuotientGroup.induction_on x fun a =>
    congrArg Abelianization.of (S.s_s n i j hi hj hij a)
  d_s_lt := fun m i j hi hj hij x => QuotientGroup.induction_on x fun a =>
    congrArg Abelianization.of (S.d_s_lt m i j hi hj hij a)
  d_s_eq := fun n j hj x => QuotientGroup.induction_on x fun a =>
    congrArg Abelianization.of (S.d_s_eq n j hj a)
  d_s_succ := fun n j hj x => QuotientGroup.induction_on x fun a =>
    congrArg Abelianization.of (S.d_s_succ n j hj a)
  d_s_gt := fun m i j hi hj hij x => QuotientGroup.induction_on x fun a =>
    congrArg Abelianization.of (S.d_s_gt m i j hi hj hij a)

def simpAbelianizationHom (S : SimplicialGroup) : SimplicialHom S (simpAbelianization S) where
  level := fun n => groupHomOfMonoidHom (Abelianization.of (G := S.G n))
  comm_d := fun _ _ _ _ => rfl
  comm_s := fun _ _ _ _ => rfl

def commGroupOfAbelian (C : SimplicialGroup) (hC : IsSimplicialAbelian C) (n : Nat) :
    CommGroup (C.G n) where
  __ := C.grp n
  mul_comm := hC n

lemma simpAbelianization_univ (S : SimplicialGroup) :
    IsAbelianization S (simpAbelianization S) (simpAbelianizationHom S) := by
  refine ⟨fun n x y => (@Abelianization.commGroup (S.G n) (S.grp n)).mul_comm x y, fun C hC f => ?_⟩
  constructor
  · let gLevel : ∀ n, GroupHom ((simpAbelianization S).G n) (C.G n) := fun n =>
      letI := commGroupOfAbelian C hC n
      groupHomOfMonoidHom (Abelianization.lift (monoidHomOfGroupHom (f.level n)))
    refine ⟨{
      level := gLevel
      comm_d := fun n i hi x => QuotientGroup.induction_on x fun a =>
        f.comm_d n i hi a
      comm_s := fun n i hi x => QuotientGroup.induction_on x fun a =>
        f.comm_s n i hi a
    }, fun n x => rfl⟩
  · intro g1 g2 h n y
    exact QuotientGroup.induction_on y fun a => h n a

def mooreSubgroupSub (A : SimplicialGroup) (B : SimplicialSubgroup A) (n : Nat) :
    @SubgroupP {a : A.G n // mooreMem A n a} (subgroupGroup (mooreSubgroup A n)) :=
  @SubgroupP.mk {a : A.G n // mooreMem A n a} (subgroupGroup (mooreSubgroup A n))
    (fun x => (B.sub n).mem x.1)
    ((B.sub n).one_mem)
    (fun hx hy => (B.sub n).mul_mem hx hy)
    (fun hx => (B.sub n).inv_mem hx)

def relMooreChainGroup (A : SimplicialGroup) (B : SimplicialSubgroup A) (hA : IsSimplicialAbelian A)
    (n : Nat) : Group (RelMooreChain A B n) :=
  @quotGroup _ (subgroupGroup (mooreSubgroup A n)) (mooreSubgroupSub A B n)
    (fun z x hx => by
      have hz : z.1 * x.1 * z.1⁻¹ = x.1 := by
        rw [hA n z.1 x.1, mul_assoc, mul_inv_cancel, mul_one]
      change (B.sub n).mem (z.1 * x.1 * z.1⁻¹)
      rw [hz]
      exact hx)

lemma relMooreChainGroup_mul (A : SimplicialGroup) (B : SimplicialSubgroup A)
    (hA : IsSimplicialAbelian A) (n : Nat) (x y : {a : A.G n // mooreMem A n a}) :
    (relMooreChainGroup A B hA n).mul (relChainMk A B n x) (relChainMk A B n y) =
      relChainMk A B n ⟨x.1 * y.1, mooreMem_mul A n x.2 y.2⟩ :=
  rfl

lemma moore_d0_mem (A : SimplicialGroup) (n : Nat) (x : A.G (n + 1)) (hx : mooreMem A (n + 1) x) :
    mooreMem A n ((A.d n 0 (Nat.zero_le (n + 1))).toFun x) := by
  cases n with
  | zero => trivial
  | succ k =>
    intro i hi
    have hdd := A.d_d k 0 (i + 2) (Nat.zero_le (k + 1)) (by omega) (by omega) x
    have hdx : (A.d (k + 1) (i + 2) (by omega)).toFun x = 1 := hx (i + 1) (by omega)
    rw [hdx, groupHom_map_one] at hdd
    simpa using hdd.symm

def relMooreChainBd (A : SimplicialGroup) (B : SimplicialSubgroup A) (hA : IsSimplicialAbelian A)
    (n : Nat) :
    @GroupHom (RelMooreChain A B (n + 1)) (RelMooreChain A B n)
      (relMooreChainGroup A B hA (n + 1)) (relMooreChainGroup A B hA n) :=
  @GroupHom.mk (RelMooreChain A B (n + 1)) (RelMooreChain A B n)
    (relMooreChainGroup A B hA (n + 1)) (relMooreChainGroup A B hA n)
    (Quot.lift
      (fun x => relChainMk A B n ⟨(A.d n 0 (Nat.zero_le (n + 1))).toFun x.1, moore_d0_mem A n x.1 x.2⟩)
      (fun x y hxy => Quot.sound (by
        change (B.sub n).mem
          (((A.d n 0 (Nat.zero_le (n + 1))).toFun x.1)⁻¹ * (A.d n 0 (Nat.zero_le (n + 1))).toFun y.1)
        rw [← groupHom_map_inv, ← (A.d n 0 (Nat.zero_le (n + 1))).map_mul]
        exact B.d_closed n 0 (Nat.zero_le (n + 1)) (x.1⁻¹ * y.1) hxy)))
    (fun u v => Quot.inductionOn u fun x => Quot.inductionOn v fun y => by
      refine Eq.trans (congrArg _ (relMooreChainGroup_mul A B hA (n + 1) x y)) ?_
      refine Eq.trans ?_ (relMooreChainGroup_mul A B hA n
        ⟨(A.d n 0 (Nat.zero_le (n + 1))).toFun x.1, moore_d0_mem A n x.1 x.2⟩
        ⟨(A.d n 0 (Nat.zero_le (n + 1))).toFun y.1, moore_d0_mem A n y.1 y.2⟩).symm
      change relChainMk A B n _ = relChainMk A B n _
      apply congrArg (relChainMk A B n)
      ext
      exact (A.d n 0 (Nat.zero_le (n + 1))).map_mul x.1 y.1)

lemma relMooreChainBd_sq (A : SimplicialGroup) (B : SimplicialSubgroup A) (hA : IsSimplicialAbelian A)
    (n : Nat) (x : RelMooreChain A B (n + 2)) :
    @GroupHom.toFun _ _ (relMooreChainGroup A B hA (n + 1)) (relMooreChainGroup A B hA n)
      (relMooreChainBd A B hA n)
      (@GroupHom.toFun _ _ (relMooreChainGroup A B hA (n + 2)) (relMooreChainGroup A B hA (n + 1))
        (relMooreChainBd A B hA (n + 1)) x) =
      (relMooreChainGroup A B hA n).one := by
  refine Quot.inductionOn x fun a => ?_
  dsimp [relMooreChainBd, relChainMk]
  have h1 : (relMooreChainGroup A B hA n).one = Quot.mk (relChainRel A B n) ⟨1, mooreMem_one A n⟩ := rfl
  rw [h1]
  apply congrArg (Quot.mk (relChainRel A B n))
  ext
  have hdd := A.d_d n 0 1 (Nat.zero_le (n + 1)) (by omega) (by omega) a.1
  have ha1 : (A.d (n + 1) 1 (by omega)).toFun a.1 = 1 := a.2 0 (Nat.zero_le (n + 1))
  rw [ha1, groupHom_map_one] at hdd
  exact hdd.symm

lemma relChainMk_eq_iff (A : SimplicialGroup) (B : SimplicialSubgroup A) (n : Nat)
    (x y : {a : A.G n // mooreMem A n a}) :
    relChainMk A B n x = relChainMk A B n y ↔ (B.sub n).mem (x.1⁻¹ * y.1) :=
  @quotMk_eq_iff _ (subgroupGroup (mooreSubgroup A n)) (mooreSubgroupSub A B n) x y

lemma relChainRel_eq (A : SimplicialGroup) (B : SimplicialSubgroup A) (n : Nat) :
    relChainRel A B n =
      @quotRel {a : A.G n // mooreMem A n a} (subgroupGroup (mooreSubgroup A n)) (mooreSubgroupSub A B n) :=
  rfl

lemma piRelPairRel_eq (S : SimplicialGroup) (H : SimplicialSubgroup S) (n : Nat) :
    piRelPairRel S H n =
      @quotRel {a : S.G (n + 1) // relCycleMem S H n a}
        (subgroupGroup (relCycleSubgroup S H n)) (relBoundarySubgroupZ S H n) :=
  rfl

lemma relMooreChain_isHomology (A : SimplicialGroup) (B : SimplicialSubgroup A)
    (hA : IsSimplicialAbelian A) (n : Nat) :
    IsRelMooreHomology A B n
      (relMooreChainGroup A B hA (n + 1))
      (relMooreChainGroup A B hA n)
      (relMooreChainGroup A B hA (n + 2))
      (relMooreChainBd A B hA n)
      (relMooreChainBd A B hA (n + 1))
      (PiRelType A B n)
      (piRelGroup A B n) := by
  let grpC1 := relMooreChainGroup A B hA (n + 1)
  let grpC0 := relMooreChainGroup A B hA n
  let grpC2 := relMooreChainGroup A B hA (n + 2)
  let bd1 := relMooreChainBd A B hA n
  let bd2 := relMooreChainBd A B hA (n + 1)
  let bd1Fun := @GroupHom.toFun _ _ grpC1 grpC0 bd1
  let bd2Fun := @GroupHom.toFun _ _ grpC2 grpC1 bd2
  classical
  have hker : ∀ (x : {a : A.G (n + 1) // mooreMem A (n + 1) a}),
      bd1Fun (relChainMk A B (n + 1) x) = (grpC0).one →
      (B.sub n).mem ((A.d n 0 (Nat.zero_le (n + 1))).toFun x.1) := by
    intro x hx
    have hbd : bd1Fun (relChainMk A B (n + 1) x) =
        relChainMk A B n ⟨(A.d n 0 (Nat.zero_le (n + 1))).toFun x.1, moore_d0_mem A n x.1 x.2⟩ := by
      dsimp [bd1Fun, bd1, relMooreChainBd]
      rfl
    have h0 : (grpC0).one = relChainMk A B n ⟨1, mooreMem_one A n⟩ := rfl
    have hx' : relChainMk A B n ⟨(A.d n 0 (Nat.zero_le (n + 1))).toFun x.1, moore_d0_mem A n x.1 x.2⟩ =
        relChainMk A B n ⟨1, mooreMem_one A n⟩ := hbd.symm.trans (hx.trans h0)
    rw [relChainMk_eq_iff] at hx'
    dsimp at hx'
    rw [mul_one] at hx'
    simpa using (B.sub n).inv_mem hx'
  let toPi : RelMooreChain A B (n + 1) → PiRelType A B n :=
    Quot.lift
      (fun x => if h : (B.sub n).mem ((A.d n 0 (Nat.zero_le (n + 1))).toFun x.1)
        then piRelMk A B n ⟨x.1, ⟨x.2, h⟩⟩ else (piRelGroup A B n).one)
      (fun x y hxy => by
        have hdxy : (B.sub n).mem (((A.d n 0 (Nat.zero_le (n + 1))).toFun x.1)⁻¹ *
            (A.d n 0 (Nat.zero_le (n + 1))).toFun y.1) := by
          rw [← groupHom_map_inv, ← (A.d n 0 (Nat.zero_le (n + 1))).map_mul]
          exact B.d_closed n 0 (Nat.zero_le (n + 1)) (x.1⁻¹ * y.1) hxy
        by_cases hx : (B.sub n).mem ((A.d n 0 (Nat.zero_le (n + 1))).toFun x.1)
        · have hy : (B.sub n).mem ((A.d n 0 (Nat.zero_le (n + 1))).toFun y.1) := by
            have hmul := (B.sub n).mul_mem hx hdxy
            simpa [mul_assoc] using hmul
          rw [dif_pos hx, dif_pos hy]
          exact Quot.sound ⟨1, x.1⁻¹ * y.1, mooreBoundary_one A (n + 1),
            mooreMem_mul A (n + 1) (mooreMem_inv A (n + 1) x.2) y.2, hxy, (one_mul _).symm⟩
        · have hy : ¬ (B.sub n).mem ((A.d n 0 (Nat.zero_le (n + 1))).toFun y.1) := by
            intro hy'
            have hmul := (B.sub n).mul_mem hy' ((B.sub n).inv_mem hdxy)
            apply hx
            simpa [mul_inv_rev, mul_assoc] using hmul
          rw [dif_neg hx, dif_neg hy])
  let proj : {c : RelMooreChain A B (n + 1) // bd1Fun c = (grpC0).one} → PiRelType A B n :=
    fun c => toPi c.1
  have htoPi_mk : ∀ (x : {a : A.G (n + 1) // mooreMem A (n + 1) a})
      (hx : (B.sub n).mem ((A.d n 0 (Nat.zero_le (n + 1))).toFun x.1)),
      toPi (relChainMk A B (n + 1) x) = piRelMk A B n ⟨x.1, ⟨x.2, hx⟩⟩ := by
    intro x hx
    exact dif_pos hx
  refine ⟨proj, ?_, ?_, ?_, ?_⟩
  · dsimp [proj]
    have h1 : (grpC1).one =
        relChainMk A B (n + 1) ⟨1, mooreMem_one A (n + 1)⟩ := rfl
    refine Eq.trans (congrArg toPi h1) ?_
    rw [htoPi_mk ⟨1, mooreMem_one A (n + 1)⟩
      (by rw [groupHom_map_one]; exact (B.sub n).one_mem)]
    rfl
  · rintro ⟨c1, hc1⟩ ⟨c2, hc2⟩
    refine Quot.inductionOn c1 (fun x hx => Quot.inductionOn c2 (fun y hy => ?_) hc2) hc1
    dsimp [proj]
    have hmul : (grpC1).mul (relChainMk A B (n + 1) x) (relChainMk A B (n + 1) y) =
        relChainMk A B (n + 1) ⟨x.1 * y.1, mooreMem_mul A (n + 1) x.2 y.2⟩ :=
      relMooreChainGroup_mul A B hA (n + 1) x y
    have hxB := hker x hx
    have hyB := hker y hy
    have hxyB : (B.sub n).mem ((A.d n 0 (Nat.zero_le (n + 1))).toFun (x.1 * y.1)) := by
      rw [(A.d n 0 (Nat.zero_le (n + 1))).map_mul]
      exact (B.sub n).mul_mem hxB hyB
    refine Eq.trans (congrArg toPi hmul) ?_
    change toPi (relChainMk A B (n + 1) ⟨x.1 * y.1, mooreMem_mul A (n + 1) x.2 y.2⟩) =
      (piRelGroup A B n).mul (toPi (relChainMk A B (n + 1) x)) (toPi (relChainMk A B (n + 1) y))
    rw [htoPi_mk ⟨x.1 * y.1, mooreMem_mul A (n + 1) x.2 y.2⟩ hxyB,
      htoPi_mk x hxB, htoPi_mk y hyB]
    exact (piRelGroup_mul A B n ⟨x.1, ⟨x.2, hxB⟩⟩ ⟨y.1, ⟨y.2, hyB⟩⟩).symm
  · intro m
    refine Quot.inductionOn m fun x => ?_
    have hbd : bd1Fun (relChainMk A B (n + 1) ⟨x.1, x.2.1⟩) = (grpC0).one := by
      have h0 : (grpC0).one = relChainMk A B n ⟨1, mooreMem_one A n⟩ := rfl
      rw [h0]
      change relChainMk A B n ⟨(A.d n 0 (Nat.zero_le (n + 1))).toFun x.1,
        moore_d0_mem A n x.1 x.2.1⟩ = relChainMk A B n ⟨1, mooreMem_one A n⟩
      rw [relChainMk_eq_iff]
      dsimp
      rw [mul_one]
      exact (B.sub n).inv_mem x.2.2
    refine ⟨⟨relChainMk A B (n + 1) ⟨x.1, x.2.1⟩, hbd⟩, ?_⟩
    exact htoPi_mk ⟨x.1, x.2.1⟩ x.2.2
  · rintro ⟨c, hc⟩
    refine Quot.inductionOn c (fun x hx => ?_) hc
    dsimp [proj]
    have hxB := hker x hx
    change toPi (relChainMk A B (n + 1) x) = _ ↔ _
    rw [htoPi_mk x hxB]
    have h1pi : (piRelGroup A B n).one = piRelMk A B n ⟨1, relCycleMem_one A B n⟩ := rfl
    change piRelMk A B n ⟨x.1, ⟨x.2, hxB⟩⟩ = (piRelGroup A B n).one ↔ _
    rw [h1pi, piRelMk_eq_iff]
    dsimp
    rw [mul_one]
    constructor
    · intro hinv
      have hxb := relBoundary_inv A B n hinv
      rw [inv_inv] at hxb
      rcases hxb with ⟨b, h, ⟨y, hy, rfl⟩, hh, hH, hbh⟩
      refine ⟨relChainMk A B (n + 2) ⟨y, hy⟩, ?_⟩
      change relChainMk A B (n + 1) ⟨(A.d (n + 1) 0 (Nat.zero_le (n + 2))).toFun y,
        moore_d0_mem A (n + 1) y hy⟩ = relChainMk A B (n + 1) x
      rw [relChainMk_eq_iff]
      dsimp
      have heq : ((A.d (n + 1) 0 (Nat.zero_le (n + 2))).toFun y)⁻¹ * x.1 = h := by
        rw [hbh]; group
      rw [heq]
      exact hH
    · rintro ⟨yc, hyc⟩
      refine Quot.inductionOn yc (fun y hy => ?_) hyc
      change relChainMk A B (n + 1) ⟨(A.d (n + 1) 0 (Nat.zero_le (n + 2))).toFun y.1,
        moore_d0_mem A (n + 1) y.1 y.2⟩ = relChainMk A B (n + 1) x at hy
      rw [relChainMk_eq_iff] at hy
      dsimp at hy
      have hxbd : relBoundaryMem A B n x.1 := by
        refine ⟨(A.d (n + 1) 0 (Nat.zero_le (n + 2))).toFun y.1,
          ((A.d (n + 1) 0 (Nat.zero_le (n + 2))).toFun y.1)⁻¹ * x.1,
          ⟨y.1, y.2, rfl⟩, ?_, hy, ?_⟩
        · exact mooreMem_mul A (n + 1)
            (mooreMem_inv A (n + 1) (moore_d0_mem A (n + 1) y.1 y.2)) x.2
        · group
      exact relBoundary_inv A B n hxbd

lemma simplicialHom_mooreMem {S A : SimplicialGroup} (q : SimplicialHom S A) (n : Nat)
    (x : S.G n) (hx : mooreMem S n x) : mooreMem A n ((q.level n).toFun x) := by
  cases n with
  | zero => trivial
  | succ k =>
    intro i hi
    rw [← q.comm_d k (i + 1) (by omega) x, hx i hi, groupHom_map_one]

lemma simplicialHom_mooreCycleMem {S A : SimplicialGroup} (q : SimplicialHom S A) (n : Nat)
    (x : S.G n) (hx : mooreCycleMem S n x) : mooreCycleMem A n ((q.level n).toFun x) := by
  cases n with
  | zero => trivial
  | succ k =>
    refine ⟨simplicialHom_mooreMem q (k + 1) x hx.1, ?_⟩
    rw [← q.comm_d k 0 (Nat.zero_le (k + 1)) x, hx.2, groupHom_map_one]

lemma simplicialHom_mooreBoundaryMem {S A : SimplicialGroup} (q : SimplicialHom S A) (n : Nat)
    (x : S.G n) (hx : mooreBoundaryMem S n x) : mooreBoundaryMem A n ((q.level n).toFun x) := by
  rcases hx with ⟨y, hy, rfl⟩
  exact ⟨(q.level (n + 1)).toFun y, simplicialHom_mooreMem q (n + 1) y hy, (q.comm_d n 0 (Nat.zero_le (n + 1)) y).symm⟩

def hAbsMap {S A : SimplicialGroup} (q : SimplicialHom S A) (n : Nat) :
    @GroupHom (OMA.S_mo_235470.PiType S n) (OMA.S_mo_235470.PiType A n) (piGroup S n) (piGroup A n) :=
  @GroupHom.mk (OMA.S_mo_235470.PiType S n) (OMA.S_mo_235470.PiType A n) (piGroup S n) (piGroup A n)
    (Quot.lift
      (fun x => piMk A n ⟨(q.level n).toFun x.1, simplicialHom_mooreCycleMem q n x.1 x.2⟩)
      (fun x y hxy => Quot.sound (by
        change mooreBoundaryMem A n (((q.level n).toFun x.1)⁻¹ * (q.level n).toFun y.1)
        rw [← groupHom_map_inv, ← (q.level n).map_mul]
        exact simplicialHom_mooreBoundaryMem q n (x.1⁻¹ * y.1) hxy)))
    (fun u v => Quot.inductionOn u fun x => Quot.inductionOn v fun y => by
      refine Eq.trans (congrArg _ (piGroup_mul S n x y)) ?_
      refine Eq.trans ?_ (piGroup_mul A n
        ⟨(q.level n).toFun x.1, simplicialHom_mooreCycleMem q n x.1 x.2⟩
        ⟨(q.level n).toFun y.1, simplicialHom_mooreCycleMem q n y.1 y.2⟩).symm
      change piMk A n _ = piMk A n _
      apply congrArg (piMk A n)
      ext
      exact (q.level n).map_mul x.1 y.1)

def hSubMap {S A : SimplicialGroup} (q : SimplicialHom S A) (H : SimplicialSubgroup S) (n : Nat) :
    @GroupHom (OMA.S_mo_235470.PiType (subSimplicialGroup S H) n)
      (OMA.S_mo_235470.PiType (subSimplicialGroup A (imageSubgroup q H)) n)
      (piGroup (subSimplicialGroup S H) n) (piGroup (subSimplicialGroup A (imageSubgroup q H)) n) :=
  hAbsMap {
    level := fun k =>
      @GroupHom.mk ((subSimplicialGroup S H).G k) ((subSimplicialGroup A (imageSubgroup q H)).G k)
        _ _
        (fun a => ⟨(q.level k).toFun a.1, ⟨a.1, a.2, rfl⟩⟩)
        (fun a b => Subtype.ext ((q.level k).map_mul a.1 b.1))
    comm_d := fun k i hi a => Subtype.ext (q.comm_d k i hi a.1)
    comm_s := fun k i hi a => Subtype.ext (q.comm_s k i hi a.1)
  } n

def hRelMap {S A : SimplicialGroup} (q : SimplicialHom S A) (H : SimplicialSubgroup S) (n : Nat) :
    @GroupHom (PiRelType S H n) (PiRelType A (imageSubgroup q H) n)
      (piRelGroup S H n) (piRelGroup A (imageSubgroup q H) n) :=
  @GroupHom.mk (PiRelType S H n) (PiRelType A (imageSubgroup q H) n)
    (piRelGroup S H n) (piRelGroup A (imageSubgroup q H) n)
    (Quot.lift
      (fun x => piRelMk A (imageSubgroup q H) n
        ⟨(q.level (n + 1)).toFun x.1,
          ⟨simplicialHom_mooreMem q (n + 1) x.1 x.2.1,
            ⟨(S.d n 0 (Nat.zero_le (n + 1))).toFun x.1, x.2.2, q.comm_d n 0 (Nat.zero_le (n + 1)) x.1⟩⟩⟩)
      (fun x y hxy => Quot.sound (by
        rcases hxy with ⟨b, h, hb, hh, hH, hxy⟩
        change relBoundaryMem A (imageSubgroup q H) n
          (((q.level (n + 1)).toFun x.1)⁻¹ * (q.level (n + 1)).toFun y.1)
        rw [← groupHom_map_inv, ← (q.level (n + 1)).map_mul, hxy, (q.level (n + 1)).map_mul]
        exact ⟨(q.level (n + 1)).toFun b, (q.level (n + 1)).toFun h,
          simplicialHom_mooreBoundaryMem q (n + 1) b hb,
          simplicialHom_mooreMem q (n + 1) h hh,
          ⟨h, hH, rfl⟩, rfl⟩)))
    (fun u v => Quot.inductionOn u fun x => Quot.inductionOn v fun y => by
      refine Eq.trans (congrArg _ (piRelGroup_mul S H n x y)) ?_
      refine Eq.trans ?_ (piRelGroup_mul A (imageSubgroup q H) n
        ⟨(q.level (n + 1)).toFun x.1,
          ⟨simplicialHom_mooreMem q (n + 1) x.1 x.2.1,
            ⟨(S.d n 0 (Nat.zero_le (n + 1))).toFun x.1, x.2.2, q.comm_d n 0 (Nat.zero_le (n + 1)) x.1⟩⟩⟩
        ⟨(q.level (n + 1)).toFun y.1,
          ⟨simplicialHom_mooreMem q (n + 1) y.1 y.2.1,
            ⟨(S.d n 0 (Nat.zero_le (n + 1))).toFun y.1, y.2.2, q.comm_d n 0 (Nat.zero_le (n + 1)) y.1⟩⟩⟩).symm
      change piRelMk A (imageSubgroup q H) n _ = piRelMk A (imageSubgroup q H) n _
      apply congrArg (piRelMk A (imageSubgroup q H) n)
      ext
      exact (q.level (n + 1)).map_mul x.1 y.1)

lemma iterS0_mem_H (S : SimplicialGroup) (H : SimplicialSubgroup S) (g : S.G 0) (hg : (H.sub 0).mem g) :
    ∀ k : Nat, (H.sub k).mem (iterS0 S k g)
  | 0 => hg
  | k + 1 => H.s_closed k 0 (Nat.zero_le k) (iterS0 S k g) (iterS0_mem_H S H g hg k)

lemma iterS0_d0 (S : SimplicialGroup) (g : S.G 0) (n : Nat) :
    (S.d n 0 (Nat.zero_le (n + 1))).toFun (iterS0 S (n + 1) g) = iterS0 S n g :=
  S.d_s_eq n 0 (Nat.zero_le n) (iterS0 S n g)

lemma h0_conj_relCycle (S : SimplicialGroup) (H : SimplicialSubgroup S) (n : Nat) (g : S.G 0)
    (hg : (H.sub 0).mem g) (x : {a : S.G (n + 1) // relCycleMem S H n a}) :
    relCycleMem S H n (iterS0 S (n + 1) g * x.1 * (iterS0 S (n + 1) g)⁻¹) := by
  refine ⟨mooreMem_conj S (n + 1) (iterS0 S (n + 1) g) x.2.1, ?_⟩
  rw [(S.d n 0 (Nat.zero_le (n + 1))).map_mul, (S.d n 0 (Nat.zero_le (n + 1))).map_mul,
    groupHom_map_inv, iterS0_d0 S g n]
  have hgH := iterS0_mem_H S H g hg n
  exact (H.sub n).mul_mem ((H.sub n).mul_mem hgH x.2.2) ((H.sub n).inv_mem hgH)

/-! ### Part 4: Kan's Simplicial Loop Group -/

def NonDegZero (X : SimplicialSet) (n : Nat) : Type :=
  { x : X.S (n + 1) // ¬ ∃ y : X.S n, X.s n 0 (Nat.zero_le n) y = x }

noncomputable def kanTau (X : SimplicialSet) (n : Nat) (x : X.S (n + 1)) :
    FreeGroup (NonDegZero X n) :=
  letI := Classical.propDecidable
  if h : ∃ y : X.S n, X.s n 0 (Nat.zero_le n) y = x then 1 else FreeGroup.of ⟨x, h⟩

lemma kanTau_s0 (X : SimplicialSet) (n : Nat) (y : X.S n) :
    kanTau X n (X.s n 0 (Nat.zero_le n) y) = 1 := by
  classical
  dsimp [kanTau]
  exact dif_pos ⟨y, rfl⟩

noncomputable def kanLift (X : SimplicialSet) (n : Nat) (H : Type) [Group H]
    (f : X.S (n + 1) → H) : GroupHom (FreeGroup (NonDegZero X n)) H :=
  groupHomOfMonoidHom (FreeGroup.lift fun a => f a.1)

lemma kanLift_tau (X : SimplicialSet) (n : Nat) (H : Type) [Group H]
    (f : X.S (n + 1) → H) (hf : ∀ y : X.S n, f (X.s n 0 (Nat.zero_le n) y) = 1)
    (x : X.S (n + 1)) :
    (kanLift X n H f).toFun (kanTau X n x) = f x := by
  classical
  dsimp [kanLift, kanTau, groupHomOfMonoidHom]
  by_cases h : ∃ y : X.S n, X.s n 0 (Nat.zero_le n) y = x
  · rw [dif_pos h, map_one]
    rcases h with ⟨y, rfl⟩
    exact (hf y).symm
  · rw [dif_neg h]
    exact FreeGroup.lift_apply_of

lemma kanHom_ext (X : SimplicialSet) (n : Nat) (H : Type) [Group H]
    (φ₁ φ₂ : GroupHom (FreeGroup (NonDegZero X n)) H)
    (h : ∀ x : X.S (n + 1), φ₁.toFun (kanTau X n x) = φ₂.toFun (kanTau X n x))
    (g : FreeGroup (NonDegZero X n)) :
    φ₁.toFun g = φ₂.toFun g := by
  classical
  have hgen : ∀ a : NonDegZero X n,
      (monoidHomOfGroupHom φ₁) (FreeGroup.of a) = (monoidHomOfGroupHom φ₂) (FreeGroup.of a) := by
    intro a
    have htau : kanTau X n a.1 = FreeGroup.of a := by
      dsimp [kanTau]
      exact dif_neg a.2
    simpa [monoidHomOfGroupHom, htau] using h a.1
  exact DFunLike.congr_fun (FreeGroup.ext_hom _ _ hgen) g

noncomputable def kanD (X : SimplicialSet) (n i : Nat) (_ : i ≤ n + 1) :
    GroupHom (FreeGroup (NonDegZero X (n + 1))) (FreeGroup (NonDegZero X n)) :=
  match i with
  | 0 => kanLift X (n + 1) _ fun x =>
      kanTau X n (X.d (n + 1) 1 (by omega) x) * (kanTau X n (X.d (n + 1) 0 (Nat.zero_le (n + 2)) x))⁻¹
  | i + 1 => kanLift X (n + 1) _ fun x => kanTau X n (X.d (n + 1) (i + 2) (by omega) x)

lemma kanD_congr (X : SimplicialSet) {m i j : Nat} (hi : i ≤ m + 1) (hj : j ≤ m + 1) (h : i = j) :
    kanD X m i hi = kanD X m j hj := by subst h; rfl

noncomputable def kanS (X : SimplicialSet) (n i : Nat) (_ : i ≤ n) :
    GroupHom (FreeGroup (NonDegZero X n)) (FreeGroup (NonDegZero X (n + 1))) :=
  kanLift X n _ fun x => kanTau X (n + 1) (X.s (n + 1) (i + 1) (by omega) x)

lemma kanS_congr (X : SimplicialSet) {m i j : Nat} (hi : i ≤ m) (hj : j ≤ m) (h : i = j) :
    kanS X m i hi = kanS X m j hj := by subst h; rfl

lemma kanD_zero_tau (X : SimplicialSet) (n : Nat) (x : X.S (n + 2)) :
    (kanD X n 0 (Nat.zero_le (n + 1))).toFun (kanTau X (n + 1) x) =
      kanTau X n (X.d (n + 1) 1 (by omega) x) * (kanTau X n (X.d (n + 1) 0 (Nat.zero_le (n + 2)) x))⁻¹ := by
  dsimp [kanD]
  apply kanLift_tau
  intro y
  rw [X.d_s_succ (n + 1) 0 (Nat.zero_le (n + 1)) y,
    X.d_s_eq (n + 1) 0 (Nat.zero_le (n + 1)) y, mul_inv_cancel]

lemma kanD_succ_tau (X : SimplicialSet) (n i : Nat) (hi : i ≤ n) (x : X.S (n + 2)) :
    (kanD X n (i + 1) (by omega)).toFun (kanTau X (n + 1) x) =
      kanTau X n (X.d (n + 1) (i + 2) (by omega) x) := by
  dsimp [kanD]
  apply kanLift_tau
  intro y
  rw [X.d_s_gt n (i + 2) 0 (by omega) (Nat.zero_le (n + 1)) (by omega) y]
  exact kanTau_s0 X n _

lemma kanS_tau (X : SimplicialSet) (n i : Nat) (hi : i ≤ n) (x : X.S (n + 1)) :
    (kanS X n i hi).toFun (kanTau X n x) =
      kanTau X (n + 1) (X.s (n + 1) (i + 1) (by omega) x) := by
  dsimp [kanS]
  apply kanLift_tau
  intro y
  rw [← X.s_s n 0 i (Nat.zero_le n) hi (Nat.zero_le i) y]
  exact kanTau_s0 X (n + 1) _

noncomputable def kanLoopGroup (X : SimplicialSet) : SimplicialGroup where
  G := fun n => FreeGroup (NonDegZero X n)
  grp := fun _ => inferInstance
  d := kanD X
  s := kanS X
  d_d := fun n i j hi hj hij g => by
    change (groupHomComp (kanD X n i (by omega)) (kanD X (n + 1) j hj)).toFun g =
      (groupHomComp (kanD X n (j - 1) (by omega)) (kanD X (n + 1) i (by omega))).toFun g
    apply kanHom_ext X (n + 2) _ _ _ _ g
    intro x
    dsimp [groupHomComp]
    rcases i with _ | i
    · rcases j with _ | _ | k
      · omega
      · rw [kanD_succ_tau X (n + 1) 0 (Nat.zero_le (n + 1)) x,
          kanD_zero_tau X n _,
          kanD_zero_tau X (n + 1) x,
          (kanD X n 0 (Nat.zero_le (n + 1))).map_mul,
          groupHom_map_inv,
          kanD_zero_tau X n _, kanD_zero_tau X n _]
        have h00 := X.d_d (n + 1) 0 1 (Nat.zero_le (n + 2)) (by omega) (by omega) x
        have h12 := X.d_d (n + 1) 1 2 (by omega) (by omega) (by omega) x
        have h02 := X.d_d (n + 1) 0 2 (Nat.zero_le (n + 2)) (by omega) (by omega) x
        simp only [Nat.reduceSub] at h00 h12 h02
        rw [h00, h12, h02]
        group
      · rw [kanD_succ_tau X (n + 1) (k + 1) (by omega) x,
          kanD_zero_tau X n _,
          kanD_zero_tau X (n + 1) x,
          kanD_congr X (by omega) (by omega) (show k + 1 + 1 - 1 = k + 1 by omega),
          (kanD X n (k + 1) (by omega)).map_mul,
          groupHom_map_inv,
          kanD_succ_tau X n k (by omega) _, kanD_succ_tau X n k (by omega) _]
        have h1k := X.d_d (n + 1) 1 (k + 3) (by omega) (by omega) (by omega) x
        have h0k := X.d_d (n + 1) 0 (k + 3) (Nat.zero_le (n + 2)) (by omega) (by omega) x
        exact congrArg₂ (fun u v => kanTau X n u * (kanTau X n v)⁻¹)
          (by simpa using h1k) (by simpa using h0k)
    · rcases j with _ | _ | j
      · omega
      · omega
      · rw [kanD_succ_tau X (n + 1) (j + 1) (by omega) x,
          kanD_succ_tau X n i (by omega) _,
          kanD_succ_tau X (n + 1) i (by omega) x,
          kanD_congr X (by omega) (by omega) (show j + 1 + 1 - 1 = j + 1 by omega),
          kanD_succ_tau X n j (by omega) _]
        have hdd := X.d_d (n + 1) (i + 2) (j + 3) (by omega) (by omega) (by omega) x
        exact congrArg (kanTau X n) (by simpa using hdd)
  s_s := fun n i j hi hj hij g => by
    change (groupHomComp (kanS X (n + 1) i (by omega)) (kanS X n j hj)).toFun g =
      (groupHomComp (kanS X (n + 1) (j + 1) (by omega)) (kanS X n i hi)).toFun g
    apply kanHom_ext X n _ _ _ _ g
    intro x
    dsimp [groupHomComp]
    rw [kanS_tau X n j hj x, kanS_tau X (n + 1) i (by omega) _,
      kanS_tau X n i hi x, kanS_tau X (n + 1) (j + 1) (by omega) _]
    rw [X.s_s (n + 1) (i + 1) (j + 1) (by omega) (by omega) (by omega) x]
  d_s_lt := fun m i j hi hj hij g => by
    change (groupHomComp (kanD X (m + 1) i (by omega)) (kanS X (m + 1) j hj)).toFun g =
      (groupHomComp (kanS X m (j - 1) (by omega)) (kanD X m i hi)).toFun g
    apply kanHom_ext X (m + 1) _ _ _ _ g
    intro x
    dsimp [groupHomComp]
    rcases i with _ | i
    · rcases j with _ | j
      · omega
      · rw [kanS_tau X (m + 1) (j + 1) (by omega) x,
          kanD_zero_tau X (m + 1) _,
          kanD_zero_tau X m x,
          kanS_congr X (by omega) (by omega) (show j + 1 - 1 = j by omega),
          (kanS X m j (by omega)).map_mul, groupHom_map_inv,
          kanS_tau X m j (by omega) _, kanS_tau X m j (by omega) _]
        have h1 := X.d_s_lt (m + 1) 1 (j + 2) (by omega) (by omega) (by omega) x
        have h0 := X.d_s_lt (m + 1) 0 (j + 2) (Nat.zero_le (m + 2)) (by omega) (by omega) x
        exact congrArg₂ (fun u v => kanTau X (m + 1) u * (kanTau X (m + 1) v)⁻¹)
          (by simpa using h1) (by simpa using h0)
    · rcases j with _ | _ | j
      · omega
      · omega
      · rw [kanS_tau X (m + 1) (j + 2) hj x,
          kanD_succ_tau X (m + 1) i (by omega) _,
          kanD_succ_tau X m i (by omega) x,
          kanS_congr X (by omega) (by omega) (show j + 1 + 1 - 1 = j + 1 by omega),
          kanS_tau X m (j + 1) (by omega) _]
        have hlt := X.d_s_lt (m + 1) (i + 2) (j + 3) (by omega) (by omega) (by omega) x
        exact congrArg (kanTau X (m + 1)) (by simpa using hlt)
  d_s_eq := fun n j hj g => by
    change (groupHomComp (kanD X n j (by omega)) (kanS X n j hj)).toFun g = (groupHomId _).toFun g
    apply kanHom_ext X n _ _ _ _ g
    intro x
    dsimp [groupHomComp, groupHomId]
    rcases j with _ | j
    · rw [kanS_tau X n 0 (Nat.zero_le n) x, kanD_zero_tau X n _,
        X.d_s_eq (n + 1) 1 (by omega) x,
        X.d_s_lt n 0 1 (Nat.zero_le (n + 1)) (by omega) (by omega) x,
        kanTau_s0 X n _, inv_one, mul_one]
    · rw [kanS_tau X n (j + 1) hj x, kanD_succ_tau X n j (by omega) _,
        X.d_s_eq (n + 1) (j + 2) (by omega) x]
  d_s_succ := fun n j hj g => by
    change (groupHomComp (kanD X n (j + 1) (by omega)) (kanS X n j hj)).toFun g = (groupHomId _).toFun g
    apply kanHom_ext X n _ _ _ _ g
    intro x
    dsimp [groupHomComp, groupHomId]
    rw [kanS_tau X n j hj x, kanD_succ_tau X n j (by omega) _,
      X.d_s_succ (n + 1) (j + 1) (by omega) x]
  d_s_gt := fun m i j hi hj hij g => by
    change (groupHomComp (kanD X (m + 1) i hi) (kanS X (m + 1) j hj)).toFun g =
      (groupHomComp (kanS X m j (by omega)) (kanD X m (i - 1) (by omega))).toFun g
    apply kanHom_ext X (m + 1) _ _ _ _ g
    intro x
    dsimp [groupHomComp]
    rcases i with _ | _ | i
    · omega
    · omega
    · rw [kanD_congr X (by omega) (by omega) (show i + 1 + 1 - 1 = i + 1 by omega),
        kanS_tau X (m + 1) j hj x,
        kanD_succ_tau X (m + 1) (i + 1) (by omega) _,
        kanD_succ_tau X m i (by omega) x,
        kanS_tau X m j (by omega) _]
      have hgt := X.d_s_gt (m + 1) (i + 3) (j + 1) (by omega) (by omega) (by omega) x
      exact congrArg (kanTau X (m + 1)) (by simpa using hgt)

lemma kanLoopGroup_spec (X : SimplicialSet) :
    IsKanLoopGroup X (kanLoopGroup X) (kanTau X) :=
  ⟨fun n y => kanTau_s0 X n y,
   fun n x => kanD_zero_tau X n x,
   fun n i hi x => kanD_succ_tau X n i hi x,
   fun n i hi x => kanS_tau X n i hi x,
   fun n H _ f hf =>
     ⟨⟨kanLift X n H f, kanLift_tau X n H f hf⟩,
      fun φ₁ φ₂ h g => kanHom_ext X n H φ₁ φ₂ h g⟩⟩

noncomputable def kanSubIncl (X : SimplicialSet) (K : SimplicialSubset X) :
    SimplicialHom (kanLoopGroup (subSimplicialSet X K)) (kanLoopGroup X) where
  level := fun n => kanLift (subSimplicialSet X K) n ((kanLoopGroup X).G n)
    (fun k => kanTau X n k.1)
  comm_d := fun n i hi g => by
    change (groupHomComp
      (kanLift (subSimplicialSet X K) n ((kanLoopGroup X).G n) (fun k => kanTau X n k.1))
      ((kanLoopGroup (subSimplicialSet X K)).d n i hi)).toFun g =
      (groupHomComp ((kanLoopGroup X).d n i hi)
      (kanLift (subSimplicialSet X K) (n + 1) ((kanLoopGroup X).G (n + 1)) (fun k => kanTau X (n + 1) k.1))).toFun g
    apply kanHom_ext (subSimplicialSet X K) (n + 1) _ _ _ _ g
    intro k
    dsimp [groupHomComp]
    have hlev : ∀ (m : Nat) (y : (subSimplicialSet X K).S (m + 1)),
        (kanLift (subSimplicialSet X K) m ((kanLoopGroup X).G m) (fun a => kanTau X m a.1)).toFun
          (kanTau (subSimplicialSet X K) m y) = kanTau X m y.1 := by
      intro m y
      apply kanLift_tau
      intro z
      exact kanTau_s0 X m z.1
    rcases i with _ | i
    · change ((kanLift (subSimplicialSet X K) n ((kanLoopGroup X).G n) (fun a => kanTau X n a.1))).toFun
          ((kanD (subSimplicialSet X K) n 0 (Nat.zero_le (n + 1))).toFun (kanTau (subSimplicialSet X K) (n + 1) k)) =
        (kanD X n 0 (Nat.zero_le (n + 1))).toFun
          ((kanLift (subSimplicialSet X K) (n + 1) ((kanLoopGroup X).G (n + 1)) (fun a => kanTau X (n + 1) a.1)).toFun
            (kanTau (subSimplicialSet X K) (n + 1) k))
      rw [kanD_zero_tau (subSimplicialSet X K) n k,
        (kanLift (subSimplicialSet X K) n ((kanLoopGroup X).G n) (fun a => kanTau X n a.1)).map_mul,
        groupHom_map_inv, hlev n _, hlev n _, hlev (n + 1) k,
        kanD_zero_tau X n k.1]
      rfl
    · change ((kanLift (subSimplicialSet X K) n ((kanLoopGroup X).G n) (fun a => kanTau X n a.1))).toFun
          ((kanD (subSimplicialSet X K) n (i + 1) (by omega)).toFun (kanTau (subSimplicialSet X K) (n + 1) k)) =
        (kanD X n (i + 1) (by omega)).toFun
          ((kanLift (subSimplicialSet X K) (n + 1) ((kanLoopGroup X).G (n + 1)) (fun a => kanTau X (n + 1) a.1)).toFun
            (kanTau (subSimplicialSet X K) (n + 1) k))
      rw [kanD_succ_tau (subSimplicialSet X K) n i (by omega) k,
        hlev n _, hlev (n + 1) k, kanD_succ_tau X n i (by omega) k.1]
      rfl
  comm_s := fun n i hi g => by
    change (groupHomComp
      (kanLift (subSimplicialSet X K) (n + 1) ((kanLoopGroup X).G (n + 1)) (fun k => kanTau X (n + 1) k.1))
      ((kanLoopGroup (subSimplicialSet X K)).s n i hi)).toFun g =
      (groupHomComp ((kanLoopGroup X).s n i hi)
      (kanLift (subSimplicialSet X K) n ((kanLoopGroup X).G n) (fun k => kanTau X n k.1))).toFun g
    apply kanHom_ext (subSimplicialSet X K) n _ _ _ _ g
    intro k
    dsimp [groupHomComp]
    have hlev : ∀ (m : Nat) (y : (subSimplicialSet X K).S (m + 1)),
        (kanLift (subSimplicialSet X K) m ((kanLoopGroup X).G m) (fun a => kanTau X m a.1)).toFun
          (kanTau (subSimplicialSet X K) m y) = kanTau X m y.1 := by
      intro m y
      apply kanLift_tau
      intro z
      exact kanTau_s0 X m z.1
    change ((kanLift (subSimplicialSet X K) (n + 1) ((kanLoopGroup X).G (n + 1)) (fun a => kanTau X (n + 1) a.1))).toFun
        ((kanS (subSimplicialSet X K) n i hi).toFun (kanTau (subSimplicialSet X K) n k)) =
      (kanS X n i hi).toFun
        ((kanLift (subSimplicialSet X K) n ((kanLoopGroup X).G n) (fun a => kanTau X n a.1)).toFun
          (kanTau (subSimplicialSet X K) n k))
    rw [kanS_tau (subSimplicialSet X K) n i hi k, hlev (n + 1) _, hlev n k, kanS_tau X n i hi k.1]
    rfl

end OMA.P_mo_235470

theorem OMA.solution : type_of% @OMA.S_mo_235470.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1
    intro S
    refine ⟨fun n z x hz hx => OMA.P_mo_235470.mooreBoundary_conj S n z x hz hx, fun n => ?_⟩
    refine ⟨subgroupGroup (OMA.P_mo_235470.mooreCycleSubgroup S n),
      OMA.P_mo_235470.piGroup S n,
      fun x y => rfl,
      @OMA.P_mo_235470.quotGroup_isInduced _ (subgroupGroup (OMA.P_mo_235470.mooreCycleSubgroup S n))
        (OMA.P_mo_235470.mooreBoundarySubgroupZ S n)
        (fun z x hx => OMA.P_mo_235470.mooreBoundarySubgroupZ_norm S n z x hx),
      fun hn u v => OMA.P_mo_235470.piGroup_comm S n hn u v⟩
  · -- Part 2
    intro S H
    refine ⟨fun n => OMA.P_mo_235470.piGroup S n,
      fun n => OMA.P_mo_235470.piGroup (subSimplicialGroup S H) n,
      fun n => OMA.P_mo_235470.piRelGroup S H n,
      fun n => OMA.P_mo_235470.relLesIMap S H n,
      fun n => OMA.P_mo_235470.relLesJMap S H n,
      fun n => OMA.P_mo_235470.relLesDMap S H n,
      fun n z x hz hx => OMA.P_mo_235470.relBoundary_conj S H n z x hz hx,
      fun n x y => ⟨OMA.P_mo_235470.relCycleMem_mul S H n x.2 y.2,
        OMA.P_mo_235470.piRelGroup_mul S H n x y⟩,
      fun n x => ⟨(OMA.P_mo_235470.subMooreCycleMem_of_mooreCycleMem S H n x.1).mp x.2, by
        dsimp [OMA.P_mo_235470.relLesIMap, piMk]⟩,
      fun n x => ⟨⟨x.2.1, by rw [x.2.2]; exact (H.sub n).one_mem⟩, by
        dsimp [OMA.P_mo_235470.relLesJMap, piMk, piRelMk]⟩,
      fun n x => ⟨OMA.P_mo_235470.relCycle_d0_cycle S H n x.1 x.2, by
        dsimp [OMA.P_mo_235470.relLesDMap, piRelMk]⟩,
      fun n hn u v => OMA.P_mo_235470.piRelGroup_comm S H n hn u v,
      fun n x => OMA.P_mo_235470.relLes_exact_S S H n x,
      fun n x => OMA.P_mo_235470.relLes_exact_rel S H n x,
      fun n x => OMA.P_mo_235470.relLes_exact_H S H n x⟩
  · -- Part 3
    refine ⟨?_, ?_, ?_⟩
    · intro S
      exact ⟨OMA.P_mo_235470.simpAbelianization S,
        OMA.P_mo_235470.simpAbelianizationHom S,
        OMA.P_mo_235470.simpAbelianization_univ S⟩
    · intro A B hA
      refine ⟨fun n => OMA.P_mo_235470.relMooreChainGroup A B hA n,
        fun n => OMA.P_mo_235470.relMooreChainBd A B hA n,
        fun n => OMA.P_mo_235470.piRelGroup A B n,
        fun n x => ⟨OMA.P_mo_235470.moore_d0_mem A n x.1 x.2, by
          dsimp [OMA.P_mo_235470.relMooreChainBd, relChainMk]⟩,
        fun n x => OMA.P_mo_235470.relMooreChainBd_sq A B hA n x,
        fun n => OMA.P_mo_235470.relMooreChain_isHomology A B hA n⟩
    · intro S A q H hA
      let Hb := imageSubgroup q H
      refine ⟨fun n => OMA.P_mo_235470.piGroup S n,
        fun n => OMA.P_mo_235470.piGroup (subSimplicialGroup S H) n,
        fun n => OMA.P_mo_235470.piRelGroup S H n,
        fun n => OMA.P_mo_235470.piGroup A n,
        fun n => OMA.P_mo_235470.piGroup (subSimplicialGroup A Hb) n,
        fun n => OMA.P_mo_235470.piRelGroup A Hb n,
        fun n => OMA.P_mo_235470.relLesIMap S H n,
        fun n => OMA.P_mo_235470.relLesJMap S H n,
        fun n => OMA.P_mo_235470.relLesDMap S H n,
        fun n => OMA.P_mo_235470.relLesIMap A Hb n,
        fun n => OMA.P_mo_235470.relLesJMap A Hb n,
        fun n => OMA.P_mo_235470.relLesDMap A Hb n,
        fun n => OMA.P_mo_235470.hAbsMap q n,
        fun n => OMA.P_mo_235470.hSubMap q H n,
        fun n => OMA.P_mo_235470.hRelMap q H n,
        ?_, ?_, ?_, ?_, ?_⟩
      · intro n x
        exact ⟨⟨OMA.P_mo_235470.simplicialHom_mooreMem q (n + 1) x.1 x.2.1,
          ⟨(S.d n 0 (Nat.zero_le (n + 1))).toFun x.1, x.2.2,
            q.comm_d n 0 (Nat.zero_le (n + 1)) x.1⟩⟩, by rfl⟩
      · intro n x
        refine Quot.inductionOn x fun a => ?_
        dsimp [OMA.P_mo_235470.hAbsMap, OMA.P_mo_235470.relLesIMap, piMk]
        rfl
      · intro n x
        refine Quot.inductionOn x fun a => ?_
        dsimp [OMA.P_mo_235470.hRelMap, OMA.P_mo_235470.relLesJMap, piMk, piRelMk]
        rfl
      · intro n x
        refine Quot.inductionOn x fun a => ?_
        dsimp [OMA.P_mo_235470.hSubMap, OMA.P_mo_235470.hAbsMap, OMA.P_mo_235470.relLesDMap, piRelMk]
        apply congrArg (piMk (subSimplicialGroup A Hb) n)
        apply Subtype.ext
        apply Subtype.ext
        exact q.comm_d n 0 (Nat.zero_le (n + 1)) a.1
      · intro n g hg x
        refine ⟨OMA.P_mo_235470.h0_conj_relCycle S H n g hg x, ?_⟩
        dsimp only [OMA.P_mo_235470.hRelMap, piRelMk]
        apply congrArg (Quot.mk (piRelPairRel A Hb n))
        apply Subtype.ext
        have hval : (q.level (n + 1)).toFun (iterS0 S (n + 1) g * x.1 * (iterS0 S (n + 1) g)⁻¹) =
            (q.level (n + 1)).toFun x.1 := by
          rw [(q.level (n + 1)).map_mul, (q.level (n + 1)).map_mul,
            OMA.P_mo_235470.groupHom_map_inv,
            hA (n + 1) ((q.level (n + 1)).toFun (iterS0 S (n + 1) g)) ((q.level (n + 1)).toFun x.1),
            mul_assoc, mul_inv_cancel, mul_one]
        exact hval
  · -- Part 4
    intro X K
    refine ⟨OMA.P_mo_235470.kanLoopGroup X,
      OMA.P_mo_235470.kanTau X,
      OMA.P_mo_235470.kanLoopGroup (subSimplicialSet X K),
      OMA.P_mo_235470.kanTau (subSimplicialSet X K),
      OMA.P_mo_235470.kanSubIncl X K,
      OMA.P_mo_235470.kanLoopGroup_spec X,
      OMA.P_mo_235470.kanLoopGroup_spec (subSimplicialSet X K),
      fun n k => by
        dsimp [OMA.P_mo_235470.kanSubIncl]
        apply OMA.P_mo_235470.kanLift_tau
        intro y
        exact OMA.P_mo_235470.kanTau_s0 X n y.1⟩
