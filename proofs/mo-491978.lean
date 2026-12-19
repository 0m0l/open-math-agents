import OMAStatements.S_mo_491978

/-!
# A finite presentation with no residually solvable subgroup of finite index

Credit: @bdilouya

This answers Ashot Minasyan's original existence question at
https://mathoverflow.net/questions/491978. The additional embedding question
from the July 2026 edit is separate. For the finite-power obstruction see
Yves Cornulier's comments there and the conditional reduction in PR 250321.
For related constructions see Cornulier and Mann, "Some residually finite
groups satisfying laws", Cornulier and Tessera, arXiv:1003.0148 (Baumslag's
group), and Salo, arXiv:1709.00858 (group-valued functions on a shift).
For related finite tables, central covers and simultaneous refinement see
OpenAI, An infinite finitely presented simple amenable group (2026), Section 6.
Here the triple relations give exact homomorphisms, and the three shifts
preserve enough periodic configurations to separate all words.

Take a finite nontrivial perfect group S whose central extensions split.
Use the field of three elements and a lattice of three commuting shifts.
The labels in the three positive coordinate directions are related by
successive addition of the label at the starting point.

* Functions of single slots generate every finite cube of S-valued functions.
  Relations on triples suffice. The central extension condition removes the
  possible central error when splitting a cube along a new coordinate.
* A largest-term argument propagates bounded triples to all triples.
  A homomorphism out of a free cube may have a kernel, so dependence of
  coordinates causes no problem.
* A finite table and the shifts give an actual finite presentation.
  To separate words, reduce their function parts to one line. Arbitrary
  finite line samples extend to periodic configurations, giving finite tests.
* In any finite quotient two line slots have the same image subgroup.
  A perfect group supported where the two digits differ then survives
  inside the kernel, obstructing residual solvability.
-/

namespace TriLamp
abbrev D := ZMod 3
abbrev L := ℤ × ℤ × ℤ
abbrev X := L → D
def u : L := (1,0,0)
def v : L := (0,1,0)
def w : L := (0,0,1)
def line (i : ℤ) : L := (i,0,0)

def Cfg (x : X) : Prop :=
  (∀ p, x (p + v) = x p + x (p + u)) ∧
  (∀ p, x (p + w) = x p + x (p + v))

def shift (p : L) (x : X) : X := fun i => x (p + i)
def Per (x : X) : Prop := Cfg x ∧ (Set.range fun p : L => shift p x).Finite

variable {S G : Type} [Group S] [Group G]

def AtSlot (a : L → (D → S) → G) (m : (X → S) →* G) (i : L) : Prop :=
  ∀ f : D → S, m (fun x => f (x i)) = a i f

def Good (a : L → (D → S) → G) (J : Finset L) : Prop :=
  ∃ m : (X → S) →* G, ∀ i ∈ J, AtSlot a m i

def Cube (S : Type) [Group S] : Prop :=
  ∀ {G : Type} [Group G] (a : L → (D → S) → G) (J : Finset L),
    (∀ I ⊆ J, I.card ≤ 3 → Good a I) → Good a J

def Determines (a : L → (D → S) → G) (i j k : L) (r : D → D → D) : Prop :=
  ∀ m : (X → S) →* G, AtSlot a m j → AtSlot a m k →
    ∀ f : D → S, m (fun x => f (r (x j) (x k))) = a i f

def AddRule (a : L → (D → S) → G) (i j k : L) : Prop :=
  Determines a k i j (· + ·) ∧ Determines a j k i (· - ·) ∧ Determines a i k j (· - ·)

def Rules (a : L → (D → S) → G) : Prop :=
  ∀ p : L, AddRule a p (p + u) (p + v) ∧ AddRule a p (p + v) (p + w) ∧
    AddRule a p (p + w) (p + u)
end TriLamp

namespace TriLamp
variable {G : Type} [Group G]

def trip (a b c : G) (p : L) := a ^ p.1 * b ^ p.2.1 * c ^ p.2.2

theorem trip_add {a b c : G} (ab : Commute a b) (ac : Commute a c) (bc : Commute b c)
    (p q : L) : trip a b c (p + q) = trip a b c p * trip a b c q := by
  simp only [trip, Prod.fst_add, Prod.snd_add, zpow_add]
  rw [(ab.zpow_zpow q.1 p.2.1).mul_mul_mul_comm]
  rw [(Commute.mul_left (ac.zpow_zpow q.1 p.2.2) (bc.zpow_zpow q.2.1 p.2.2)).mul_mul_mul_comm]

@[simp] theorem trip_zero (a b c : G) : trip a b c 0 = 1 := by simp [trip]
@[simp] theorem trip_u (a b c : G) : trip a b c u = a := by simp [trip,u]
@[simp] theorem trip_v (a b c : G) : trip a b c v = b := by simp [trip,v]
@[simp] theorem trip_w (a b c : G) : trip a b c w = c := by simp [trip,w]
end TriLamp

namespace TriLamp

/-- Every central extension of `S` admits a group section. -/
def Split (S : Type) [Group S] : Prop :=
  ∀ {H : Type} [Group H] (p : H →* S), Function.Surjective p →
    p.ker ≤ Subgroup.center H → ∃ s : S →* H, ∀ x, p (s x) = x

open scoped commutatorElement

variable {S G H : Type} [Group S] [Group G] [Group H]

namespace CubeProof

def reindex {A B : Type} (k : B → A) : (A → S) →* (B → S) where
  toFun f x := f (k x)
  map_one' := rfl
  map_mul' _ _ := rfl

lemma perfect_mem [Group.IsPerfect S] (K : Subgroup S)
    (h : ∀ x y : S, ⁅x, y⁆ ∈ K) (s : S) : s ∈ K := by
  have hl : commutator S ≤ K := Subgroup.commutator_le.mpr fun x _ y _ => h x y
  exact hl Group.IsPerfect.mem_commutator

variable {Y I : Type}

def cell (P : Y → Prop) [DecidablePred P] : S →* (Y → S) where
  toFun s y := if P y then s else 1
  map_one' := by ext; simp
  map_mul' x y := by
    funext a
    by_cases h : P a <;> simp [h]

lemma intersect_mem [Group.IsPerfect S] (K : Subgroup (Y → S))
    (P Q : Y → Prop) [DecidablePred P] [DecidablePred Q]
    (hp : ∀ s : S, cell P s ∈ K) (hq : ∀ s : S, cell Q s ∈ K) (s : S) :
    cell (fun y => P y ∧ Q y) s ∈ K := by
  apply perfect_mem (K.comap (cell (fun y => P y ∧ Q y))) _ s
  intro a b
  rw [Subgroup.mem_comap]
  have h : cell (fun y => P y ∧ Q y) ⁅a, b⁆ = ⁅cell P a, cell Q b⁆ := by
    funext y
    change (if P y ∧ Q y then ⁅a, b⁆ else 1) =
      ⁅(if P y then a else (1 : S)), (if Q y then b else (1 : S))⁆
    by_cases hP : P y <;> by_cases hQ : Q y <;> simp [hP, hQ]
  rw [h, commutatorElement_def]
  exact K.mul_mem (K.mul_mem (K.mul_mem (hp a) (hq b)) (K.inv_mem (hp a))) (K.inv_mem (hq b))

/-- Single-slot functions generate the whole finite cube. Commutators cut down
the support to intersections of cylinders, giving all point masses. -/
lemma slots_generate [Group.IsPerfect S] [Fintype I] [Nonempty I]
    (K : Subgroup ((I → D) → S))
    (h : ∀ (i : I) (f : D → S), (fun x : I → D => f (x i)) ∈ K)
    (f : (I → D) → S) : f ∈ K := by
  classical
  rw [← Finset.noncommProd_mulSingle f]
  apply Subgroup.noncommProd_mem
  intro y _
  have hm (J : Finset I) (s : S) :
      cell (fun x : I → D => ∀ i ∈ J, x i = y i) s ∈ K := by
    induction J using Finset.induction_on generalizing s with
    | empty =>
      obtain ⟨i⟩ := ‹Nonempty I›
      simpa [cell] using h i (fun _ => s)
    | @insert i J _ ih =>
      have hi (t : S) : cell (fun x : I → D => x i = y i) t ∈ K :=
        h i (fun d => if d = y i then t else 1)
      simpa [cell] using intersect_mem K _ _ hi ih s
  have he : cell (fun x : I → D => ∀ i ∈ Finset.univ, x i = y i) (f y) =
      Pi.mulSingle y (f y) := by
    funext x
    simp [cell, Pi.mulSingle_apply, funext_iff]
  exact he ▸ hm Finset.univ (f y)

end CubeProof

open CubeProof

theorem two_slot_ext [Group.IsPerfect S] {m n : (X → S) →* G} {i j : L}
    (hi : ∀ f : D → S, m (fun x => f (x i)) = n (fun x => f (x i)))
    (hj : ∀ f : D → S, m (fun x => f (x j)) = n (fun x => f (x j)))
    (f : D → D → S) : m (fun x => f (x i) (x j)) = n (fun x => f (x i) (x j)) := by
  let e : X → (Bool → D) := fun x b => if b then x i else x j
  let K := (m.comp (reindex e)).eqLocus (n.comp (reindex e))
  have h (b : Bool) (g : D → S) : (fun x : Bool → D => g (x b)) ∈ K := by
    cases b
    · exact hj g
    · exact hi g
  exact slots_generate K h (fun y => f (y true) (y false))

namespace CubeProof

/-- Two lifts from a perfect group through a central kernel agree.
Their respective values differ by central factors, which cancel on commutators. -/
lemma lift_unique [Group.IsPerfect S] (p : H →* G) (hc : p.ker ≤ Subgroup.center H)
    (f g : S →* H) (h : ∀ x, p (f x) = p (g x)) : f = g := by
  let z : S → H := fun x => (g x)⁻¹ * f x
  have hz (x : S) (y : H) : Commute y (z x) := by
    apply Subgroup.mem_center_iff.mp (hc (show z x ∈ p.ker from ?_)) y
    simp [MonoidHom.mem_ker, z, h]
  have he (x : S) : f x = g x * z x := by simp [z]
  apply MonoidHom.ext
  intro s
  apply perfect_mem (f.eqLocus g) _ s
  intro x y
  change f ⁅x, y⁆ = g ⁅x, y⁆
  rw [map_commutatorElement, map_commutatorElement, he x, he y,
    commutatorElement_mul_left_eq_conj_mul, (hz x _).symm.commutator_eq,
    mul_one, mul_inv_cancel, one_mul, commutatorElement_mul_right_eq_mul_conj,
    (hz y _).commutator_eq, mul_one, mul_inv_cancel_right]

lemma lift_commute [Group.IsPerfect S] (p : H →* G) (hc : p.ker ≤ Subgroup.center H)
    (f : S →* H) (y : H) (h : ∀ x, Commute (p (f x)) (p y)) (s : S) :
    Commute (f s) y := by
  have he : (MulAut.conj y).toMonoidHom.comp f = f := by
    apply lift_unique p hc
    intro x
    change p (y * f x * y⁻¹) = _
    rw [map_mul, map_mul, map_inv, (h x).symm.eq, mul_inv_cancel_right]
  have hx : y * f s * y⁻¹ = f s := DFunLike.congr_fun he s
  exact (mul_inv_eq_iff_eq_mul.mp hx).symm

/-- Pull back a central kernel to an extension of `S`, and split it there. -/
lemma lift_factor (hs : Split S) (p : H →* G) (hc : p.ker ≤ Subgroup.center H)
    (f : S →* G) (hr : ∀ x, f x ∈ p.range) :
    ∃ l : S →* H, ∀ x, p (l x) = f x := by
  let K := (f.comp (MonoidHom.fst S H)).eqLocus (p.comp (MonoidHom.snd S H))
  let q := (MonoidHom.fst S H).comp K.subtype
  have hsur : Function.Surjective q := by
    intro x
    obtain ⟨y, hy⟩ := hr x
    exact ⟨⟨(x, y), hy.symm⟩, rfl⟩
  have hcen : q.ker ≤ Subgroup.center K := by
    intro z hz
    change z.val.1 = 1 at hz
    have he : f z.val.1 = p z.val.2 := z.property
    have hz' : z.val.2 ∈ p.ker := by rw [MonoidHom.mem_ker, ← he, hz, map_one]
    rw [Subgroup.mem_center_iff]
    intro y
    apply Subtype.ext
    apply Prod.ext
    · change y.val.1 * z.val.1 = z.val.1 * y.val.1
      simp [hz]
    · exact Subgroup.mem_center_iff.mp (hc hz') y.val.2
  obtain ⟨s, h⟩ := hs q hsur hcen
  refine ⟨((MonoidHom.snd S H).comp K.subtype).comp s, fun x => ?_⟩
  have he : f (q (s x)) = p (s x).val.2 := (s x).property
  rw [h] at he
  exact he.symm

/-- Lift all point masses separately. Their lifts commute by perfectness. -/
lemma lift_pi [Group.IsPerfect S] {B : Type} [Fintype B]
    (hs : Split S) (p : H →* G) (hc : p.ker ≤ Subgroup.center H)
    (f : (B → S) →* G) (hr : ∀ x, f x ∈ p.range) :
    ∃ l : (B → S) →* H, ∀ x, p (l x) = f x := by
  classical
  have h (b : B) := lift_factor hs p hc (f.comp (MonoidHom.mulSingle (fun _ => S) b))
    (fun x => hr _)
  choose l hl using h
  have hcomm : Pairwise fun i j => ∀ x y, Commute (l i x) (l j y) := by
    intro i j hij x y
    apply lift_commute p hc (l i) (l j y) _ x
    intro s
    rw [hl, hl]
    exact (Pi.mulSingle_commute (f := fun _ => S) hij s y).map f
  let t := MonoidHom.noncommPiCoprod (N := fun _ => S) l hcomm
  have ht : p.comp t = f := by
    apply MonoidHom.pi_ext
    intro i x
    rw [MonoidHom.comp_apply, show t (Pi.mulSingle i x) = l i x from
      MonoidHom.noncommPiCoprod_mulSingle _ _ _]
    exact hl i x
  exact ⟨t, fun x => DFunLike.congr_fun ht x⟩

/-- The product map from commuting subgroups has central kernel. Commuting
a kernel element with one supported in a single factor detects each component. -/
lemma product_ker_central (K : D → Subgroup G)
    (p : (∀ b, K b) →* G) (hs : ∀ b (x : K b), p (Pi.mulSingle b x) = x.val) :
    p.ker ≤ Subgroup.center (∀ b, K b) := by
  intro z hz
  rw [MonoidHom.mem_ker] at hz
  apply Subgroup.mem_center_iff.mpr
  intro y
  funext b
  change y b * z b = z b * y b
  have he : ⁅Pi.mulSingle (M := fun d => ↥(K d)) b (y b), z⁆ =
      Pi.mulSingle b ⁅y b, z b⁆ := by
    funext c
    change ⁅Pi.mulSingle (M := fun d => ↥(K d)) b (y b) c, z c⁆ = _
    by_cases h : c = b
    · subst c
      rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_same]
    · rw [Pi.mulSingle_eq_of_ne h, Pi.mulSingle_eq_of_ne h, commutatorElement_one_left]
  have hp := congrArg p he
  rw [map_commutatorElement, hz, commutatorElement_one_right, hs] at hp
  exact commutatorElement_eq_one_iff_mul_comm.mp (Subtype.ext hp.symm)

lemma closure_commute {A B : Set G} (h : ∀ x ∈ A, ∀ y ∈ B, Commute x y)
    (x : Subgroup.closure A) (y : Subgroup.closure B) : Commute x.val y.val := by
  have hle : Subgroup.closure B ≤ Subgroup.centralizer (Subgroup.closure A : Set G) := by
    rw [Subgroup.centralizer_closure, Subgroup.closure_le]
    intro b hb
    exact Subgroup.mem_centralizer_iff.mpr fun a ha => h a ha b hb
  exact Subgroup.mem_centralizer_iff.mp (hle y.property) x.val x.property

/-- Uniqueness of a lift extends from each perfect factor to a finite product. -/
lemma lift_pi_unique [Group.IsPerfect S] {B : Type} [Finite B] (p : H →* G)
    (hc : p.ker ≤ Subgroup.center H) (f g : (B → S) →* H)
    (h : ∀ x, p (f x) = p (g x)) : f = g := by
  classical
  apply MonoidHom.pi_ext
  intro b x
  let e := MonoidHom.mulSingle (fun _ : B => S) b
  exact DFunLike.congr_fun
    (lift_unique p hc (f.comp e) (g.comp e) (fun t => h (e t))) x

variable {I : Type}

def diagonal {A : Type} [Group A] {K : D → Subgroup G}
    (r : ∀ b, A →* K b) : (D → A) →* (∀ b, K b) where
  toFun f b := r b (f b)
  map_one' := by funext b; exact map_one _
  map_mul' f g := by funext b; exact map_mul _ _ _

lemma diagonal_single {A : Type} [Group A] {K : D → Subgroup G}
    (r : ∀ b, A →* K b) (b : D) (x : A) :
    diagonal r (Pi.mulSingle b x) = Pi.mulSingle b (r b x) := by
  funext c
  change r c (Pi.mulSingle (M := fun _ => A) b x c) = _
  by_cases h : c = b
  · subst c
    rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_same]
  · rw [Pi.mulSingle_eq_of_ne h, Pi.mulSingle_eq_of_ne h, map_one]

/-- Collect the restrictions of all old slots to each value of a new slot.
The two-slot maps then factor through the product of these commuting subgroups. -/
lemma row_product (pair : I → (D → D → S) →* G)
    (hc : ∀ i j b c f g, b ≠ c →
      Commute (pair i (Pi.mulSingle b f)) (pair j (Pi.mulSingle c g))) :
    ∃ (K : D → Subgroup G) (p : (∀ b, K b) →* G) (r : I → ∀ b, (D → S) →* K b),
      p.ker ≤ Subgroup.center (∀ b, K b) ∧
      ∀ i f, p (diagonal (r i) f) = pair i f := by
  let A (b : D) : Set G := {x | ∃ i f, pair i (Pi.mulSingle b f) = x}
  let K (b : D) := Subgroup.closure (A b)
  have hcomm : Pairwise fun b c => ∀ (x : K b) (y : K c), Commute x.val y.val := by
    intro b c hbc x y
    apply closure_commute _ x y
    rintro _ ⟨i, f, rfl⟩ _ ⟨j, g, rfl⟩
    exact hc i j b c f g hbc
  let p := MonoidHom.noncommPiCoprod (N := fun b => ↥(K b)) (fun b => (K b).subtype) hcomm
  have hp (b : D) (x : K b) : p (Pi.mulSingle b x) = x.val :=
    MonoidHom.noncommPiCoprod_mulSingle _ _ _
  let r (i : I) (b : D) : (D → S) →* K b :=
    ((pair i).comp (MonoidHom.mulSingle (fun _ => D → S) b)).codRestrict (K b)
      (fun f => Subgroup.subset_closure (show _ ∈ A b from ⟨i, f, rfl⟩))
  refine ⟨K, p, r, product_ker_central K p hp, ?_⟩
  intro i f
  have he : p.comp (diagonal (r i)) = pair i := by
    apply MonoidHom.pi_ext
    intro b g
    rw [MonoidHom.comp_apply, diagonal_single, hp]
    rfl
  exact DFunLike.congr_fun he f


/-- Glue the two-slot maps along the given old cube. The old cube is generated
by its slots, so its image lies in the range of the row product. Its lift is
forced on every slot by uniqueness, and can be applied one row at a time. -/
lemma extend_slots [Group.IsPerfect S] [Fintype I] [Nonempty I] (hs : Split S)
    (old : ((I → D) → S) →* G) (pair : I → (D → D → S) →* G)
    (hold : ∀ i f, old (fun x => f (x i)) = pair i (fun _ => f))
    (hc : ∀ i j b c f g, b ≠ c →
      Commute (pair i (Pi.mulSingle b f)) (pair j (Pi.mulSingle c g))) :
    ∃ h : (D → (I → D) → S) →* G, ∀ i f, h (fun b x => f b (x i)) = pair i f := by
  classical
  obtain ⟨K, p, r, hker, hp⟩ := row_product pair hc
  have hr (x) : old x ∈ p.range := by
    apply slots_generate (p.range.comap old) _ x
    intro i f
    rw [Subgroup.mem_comap, hold]
    exact ⟨_, hp i (fun _ => f)⟩
  obtain ⟨l, hl⟩ := lift_pi hs p hker old hr
  have hslot (i : I) (f : D → S) (b : D) : l (fun x => f (x i)) b = r i b f := by
    let e : (D → S) →* ((I → D) → S) := reindex (fun x => x i)
    have he : l.comp e = MonoidHom.pi (r i) := by
      apply lift_pi_unique p hker
      intro g
      change p (l (fun x => g (x i))) = p (diagonal (r i) (fun _ => g))
      rw [hl, hp, hold]
    exact congrFun (DFunLike.congr_fun he f) b
  let q (b : D) := (Pi.evalMonoidHom (fun c => ↥(K c)) b).comp l
  refine ⟨p.comp (diagonal q), fun i f => ?_⟩
  rw [MonoidHom.comp_apply, ← hp]
  apply congrArg p
  funext b
  exact hslot i (f b) b
def eval_pair (n i : L) : (D → D → S) →* (X → S) where
  toFun f x := f (x n) (x i)
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Extend a finite assignment by the new value at every unused slot. -/
def sample (J : Finset L) : (X → S) →* (D → (J → D) → S) where
  toFun f b x := f (fun i => if h : i ∈ J then x ⟨i, h⟩ else b)
  map_one' := rfl
  map_mul' _ _ := rfl

lemma insert_good [Group.IsPerfect S] (hs : Split S)
    {a : L → (D → S) → G} {J : Finset L} {n : L}
    (hn : n ∉ J) (hne : J.Nonempty) (hold : Good a J)
    (hthree : ∀ i j : J, ∃ t : (X → S) →* G, AtSlot a t n ∧ AtSlot a t i ∧ AtSlot a t j) :
    Good a (insert n J) := by
  let _ := hne.coe_sort
  obtain ⟨m, hm⟩ := hold
  choose t ht using hthree
  let old : ((J → D) → S) →* G := m.comp (reindex (fun x : X => fun i : J => x i))
  let pair (i : J) := (t i i).comp (eval_pair n i)
  have he (i : J) (z : (X → S) →* G) (hz : AtSlot a z n) (hi : AtSlot a z i)
      (f : D → D → S) : pair i f = z (fun x => f (x n) (x i)) := by
    exact two_slot_ext (m := t i i) (i := n) (j := i)
      (fun g => ((ht i i).1 g).trans (hz g).symm)
      (fun g => ((ht i i).2.1 g).trans (hi g).symm) f
  have hcompat (i : J) (f : D → S) : old (fun x => f (x i)) = pair i (fun _ => f) :=
    (hm i i.property f).trans ((ht i i).2.1 f).symm
  have hc (i j : J) (b c : D) (f g : D → S) (hbc : b ≠ c) :
      Commute (pair i (Pi.mulSingle b f)) (pair j (Pi.mulSingle c g)) := by
    rw [he i (t i j) (ht i j).1 (ht i j).2.1,
      he j (t i j) (ht i j).1 (ht i j).2.2]
    apply Commute.map
    apply funext
    intro x
    by_cases hx : x n = b
    · simp [hx, Pi.mulSingle_apply, hbc]
    · simp [Pi.mulSingle_apply, hx]
  obtain ⟨h, hh⟩ := extend_slots hs old pair hcompat hc
  refine ⟨h.comp (sample J), fun i hi f => ?_⟩
  rw [MonoidHom.comp_apply]
  rcases Finset.mem_insert.mp hi with rfl | hi
  · obtain ⟨j⟩ := hne.coe_sort
    have e : sample J (fun x => f (x i)) = (fun b (_ : J → D) => f b) := by
      funext b x
      simp [sample, hn]
    rw [e]
    exact (hh j (fun b _ => f b)).trans ((ht j j).1 f)
  · let j : J := ⟨i, hi⟩
    have e : sample J (fun x => f (x i)) = (fun _ x => f (x j)) := by
      funext b x
      simp [sample, hi, j]
    rw [e]
    exact (hh j (fun _ => f)).trans ((ht j j).2.1 f)

end CubeProof

/-- All compatible three-slot realizations glue on any finite set of slots. -/
theorem cube_of_split [Group.IsPerfect S] (hs : Split S) : Cube S := by
  intro G inst a J
  induction J using Finset.induction_on with
  | empty => exact fun h => h ∅ (by simp) (by simp)
  | @insert n J hn ih =>
    intro h
    by_cases hne : J.Nonempty
    · have hold := ih fun I hI => h I (hI.trans (Finset.subset_insert n J))
      apply insert_good hs hn hne hold
      intro i j
      have hsub : ({n, i.val, j.val} : Finset L) ⊆ insert n J := by
        apply Finset.insert_subset (Finset.mem_insert_self _ _)
        apply Finset.insert_subset (Finset.mem_insert_of_mem i.property)
        exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem j.property)
      have hcard : ({n, i.val, j.val} : Finset L).card ≤ 3 := by
        have h1 := Finset.card_insert_le n {i.val, j.val}
        have h2 := Finset.card_insert_le i.val {j.val}
        rw [Finset.card_singleton] at h2
        omega
      obtain ⟨t, ht⟩ := h _ hsub hcard
      exact ⟨t, ht n (by simp), ht i (by simp), ht j (by simp)⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      exact h _ (by simp) (by simp [hne])

end TriLamp

namespace TriLamp

open Subgroup hiding commutator
open scoped commutatorElement

variable {G E H : Type} [Group G] [Group E] [Group H]

/-- In a central extension, the commutator depends only on the two images. -/
private lemma comm_lift (p : E →* G) (hz : p.ker ≤ center E)
    {a b c d : E} (ha : p a = p c) (hb : p b = p d) : ⁅a, b⁆ = ⁅c, d⁆ := by
  have hc : c⁻¹ * a ∈ center E := hz (by simp [MonoidHom.mem_ker, ha])
  have hd : d⁻¹ * b ∈ center E := hz (by simp [MonoidHom.mem_ker, hb])
  have hc' := commutatorElement_eq_one_iff_mul_comm.mpr ((mem_center_iff.mp hc b).symm)
  have hd' := commutatorElement_eq_one_iff_mul_comm.mpr (mem_center_iff.mp hd c)
  calc
    ⁅a, b⁆ = ⁅c * (c⁻¹ * a), b⁆ := by rw [mul_inv_cancel_left]
    _ = ⁅c, b⁆ := by
      rw [commutatorElement_mul_left_eq_conj_mul, hc', mul_one, mul_inv_cancel, one_mul]
    _ = ⁅c, d * (d⁻¹ * b)⁆ := by rw [mul_inv_cancel_left]
    _ = ⁅c, d⁆ := by
      rw [commutatorElement_mul_right_eq_mul_conj, hd', mul_one, mul_inv_cancel_right]

private lemma derived_surj [Group.IsPerfect G] (p : E →* G) (hp : Function.Surjective p) :
    Function.Surjective (p.domRestrict (commutator E)) := by
  have hm : (commutator E).map p = ⊤ := by
    rw [map_commutator_eq, MonoidHom.range_eq_top.mpr hp, ← _root_.commutator_def,
      Group.IsPerfect.commutator_eq_top]
  intro x
  obtain ⟨y, hy, he⟩ := mem_map.mp (show x ∈ (commutator E).map p by rw [hm]; trivial)
  exact ⟨⟨y, hy⟩, he⟩

private lemma derived_perfect [Group.IsPerfect G] (p : E →* G) (hp : Function.Surjective p)
    (hz : p.ker ≤ center E) : Group.IsPerfect (commutator E) := by
  apply Subgroup.isPerfect_iff.mpr
  refine le_antisymm (commutator_le_self _) (commutator_le.mpr ?_)
  intro x _ y _
  obtain ⟨a, ha⟩ := derived_surj p hp (p x)
  obtain ⟨b, hb⟩ := derived_surj p hp (p y)
  rw [← comm_lift p hz (a := a.val) (b := b.val) ha hb]
  exact commutator_mem_commutator a.property b.property

private lemma derived_finite [Finite G] (p : E →* G) (hp : Function.Surjective p)
    (hz : p.ker ≤ center E) : Finite (commutator E) := by
  obtain ⟨s, hs⟩ := hp.hasRightInverse
  have : Finite (commutatorSet E) := by
    refine Finite.of_surjective (fun x : G × G =>
      (⟨⁅s x.1, s x.2⁆, commutator_mem_commutatorSet _ _⟩ : commutatorSet E)) ?_
    rintro ⟨_, a, b, rfl⟩
    exact ⟨(p a, p b), Subtype.ext (comm_lift p hz (hs _) (hs _))⟩
  infer_instance

/-- Quotient a free presentation by the commutators of the relations with the
free group. This makes the kernel central and still allows lifts to every
central extension of the base. -/
private theorem exists_cover (G : Type) [Group G] :
    ∃ (E : Type) (_ : Group E) (p : E →* G), Function.Surjective p ∧ p.ker ≤ center E ∧
    ∀ {H : Type} [Group H] (q : H →* G), Function.Surjective q → q.ker ≤ center H →
      ∃ f : E →* H, ∀ x, q (f x) = p x := by
  let r : FreeGroup G →* G := FreeGroup.lift id
  let N := ⁅(⊤ : Subgroup (FreeGroup G)), r.ker⁆
  let p := QuotientGroup.lift N r (commutator_le_right _ _)
  have hp (x : FreeGroup G) : p (QuotientGroup.mk' N x) = r x := rfl
  refine ⟨FreeGroup G ⧸ N, inferInstance, p, ?_, ?_, ?_⟩
  · intro x
    exact ⟨QuotientGroup.mk' N (FreeGroup.of x), FreeGroup.lift_apply_of⟩
  · intro x hx
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective N x
    have ha : a ∈ r.ker := hx
    apply mem_center_iff.mpr
    intro y
    obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective N y
    rw [← commutatorElement_eq_one_iff_mul_comm, ← map_commutatorElement,
      ← MonoidHom.mem_ker, QuotientGroup.ker_mk']
    exact commutator_mem_commutator (mem_top b) ha
  · intro H _ q hq hz
    obtain ⟨s, hs⟩ := hq.hasRightInverse
    let t := FreeGroup.lift s
    have ht : q.comp t = r := by
      apply FreeGroup.ext_hom
      intro x
      simpa only [MonoidHom.comp_apply, t, r, FreeGroup.lift_apply_of, id_eq] using hs x
    have hn : N ≤ t.ker := by
      apply commutator_le.mpr
      intro a _ b hb
      have hz' : t b ∈ center H := by
        apply hz
        change (q.comp t) b = 1
        rw [ht]
        exact hb
      rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
      exact mem_center_iff.mp hz' _
    refine ⟨QuotientGroup.lift N t hn, ?_⟩
    intro x
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective N x
    rw [hp]
    exact DFunLike.congr_fun ht a

private lemma central_restrict (p : E →* G) (hz : p.ker ≤ center E) (K : Subgroup E) :
    (p.domRestrict K).ker ≤ center K := by
  intro x hx
  have h : x.val ∈ center E := hz hx
  exact mem_center_iff.mpr fun y => Subtype.ext (mem_center_iff.mp h y.val)

/-- A composite of central extensions is central if the source is perfect. -/
private lemma central_comp [Group.IsPerfect H] (p : E →* G) (hz : p.ker ≤ center E)
    (q : H →* E) (hw : q.ker ≤ center H) : (p.comp q).ker ≤ center H := by
  intro x hx
  have h : q x ∈ center E := hz hx
  rw [← Group.IsPerfect.upperCentralSeries_eq_center H (n := 2) (by decide),
    Subgroup.mem_upperCentralSeries_succ_iff]
  intro y
  rw [Subgroup.upperCentralSeries_one]
  apply hw
  rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
  exact (mem_center_iff.mp h _).symm

/-- The derived group of the free central extension is a finite perfect group
whose central extensions all split. -/
theorem exists_split : ∃ (S : Type) (_ : Group S),
    Finite S ∧ Nontrivial S ∧ Group.IsPerfect S ∧ Split S := by
  let G := alternatingGroup (Fin 5)
  have : Group.IsPerfect G := ⟨commutator_alternatingGroup_eq_top (by simp)⟩
  obtain ⟨E, _, p, hp, hz, lift⟩ := exists_cover G
  have := derived_perfect p hp hz
  refine ⟨commutator E, inferInstance, derived_finite p hp hz, (derived_surj p hp).nontrivial,
    inferInstance, ?_⟩
  intro H _ q hq hw
  have := derived_perfect q hq hw
  let p' := p.domRestrict (commutator E)
  let q' := q.domRestrict (commutator H)
  have hsurj : Function.Surjective (p'.comp q') :=
    (derived_surj p hp).comp (derived_surj q hq)
  obtain ⟨f, hf⟩ := lift (p'.comp q') hsurj
    (central_comp p' (central_restrict p hz _) q' (central_restrict q hw _))
  let s := (commutator H).subtype.comp (f.domRestrict (commutator E))
  have hs : q.comp s = MonoidHom.id (commutator E) :=
    CubeProof.lift_unique p' (central_restrict p hz _) _ _ (fun x => hf x.val)
  exact ⟨s, fun x => DFunLike.congr_fun hs x⟩

end TriLamp

namespace TriLamp

section Geometry

private def sqLen (p : L) : ℤ := p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2

private theorem sqLen_nonneg (p : L) : 0 ≤ sqLen p := by
  unfold sqLen
  positivity

variable {S G : Type} [Group S] [Group G]

private def CanReduce (a : L → (D → S) → G) (p : L) : Prop :=
  ∃ j k : L, ∃ r : D → D → D,
    sqLen j < sqLen p ∧ sqLen k < sqLen p ∧ Determines a p j k r

private def Locked (x y : ℤ) : Prop :=
  ¬ (x ≤ -2 ∧ y ≤ -2) ∧ (2 ≤ x → x ≤ y + 1) ∧ (2 ≤ y → y ≤ x + 1)

private theorem locked_of_rule {a : L → (D → S) → G} {p e f : L} {x y : ℤ}
    (hr : ∀ q, AddRule a q (q + e) (q + f))
    (he : sqLen (p + e) = sqLen p + 2 * x + 1)
    (hf : sqLen (p + f) = sqLen p + 2 * y + 1)
    (he' : sqLen (p - e) = sqLen p - 2 * x + 1)
    (hf' : sqLen (p - f) = sqLen p - 2 * y + 1)
    (hef : sqLen (p - e + f) = sqLen p - 2 * x + 2 * y + 2)
    (hfe : sqLen (p - f + e) = sqLen p - 2 * y + 2 * x + 2)
    (h : ¬ CanReduce a p) : Locked x y := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨hx, hy⟩
    exact h ⟨p + f, p + e, (· - ·), by omega, by omega, (hr p).2.2⟩
  · intro hx
    by_contra hxy
    have hd := (hr (p - e)).2.1
    rw [sub_add_cancel] at hd
    exact h ⟨p - e + f, p - e, (· - ·), by omega, by omega, hd⟩
  · intro hy
    by_contra hyx
    have hd := (hr (p - f)).1
    rw [sub_add_cancel] at hd
    exact h ⟨p - f, p - f + e, (· + ·), by omega, by omega, hd⟩

private theorem locked_of_rules {a : L → (D → S) → G} {p : L} (hr : Rules a)
    (h : ¬ CanReduce a p) :
    Locked p.1 p.2.1 ∧ Locked p.2.1 p.2.2 ∧ Locked p.2.2 p.1 := by
  refine ⟨locked_of_rule (fun q => (hr q).1) ?_ ?_ ?_ ?_ ?_ ?_ h,
    locked_of_rule (fun q => (hr q).2.1) ?_ ?_ ?_ ?_ ?_ ?_ h,
    locked_of_rule (fun q => (hr q).2.2) ?_ ?_ ?_ ?_ ?_ ?_ h⟩
  all_goals simp only [sqLen, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, u, v, w]
  all_goals ring

/- The only unbounded directions without a reducing relation are the positive
   diagonal and the three negative axes. Each of the four translations works
   away from one of those directions. -/
private def offset (d : Fin 4) : L :=
  ![(-1, -1, -1), (4, -1, -1), (-1, 4, -1), (-1, -1, 4)] d

private theorem sqLen_sub_small {p : L} (hp : sqLen p ≤ 768) (d : Fin 4) :
    sqLen (p - offset d) ≤ 1572 := by
  have hd : sqLen (offset d) ≤ 18 := by fin_cases d <;> decide
  have h := sqLen_nonneg (p + offset d)
  simp only [sqLen, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at hp hd h ⊢
  linarith

private theorem some_large {x y z : ℤ} (hp : 768 < sqLen (x,y,z)) :
    (16 < x ∨ 16 < y ∨ 16 < z) ∨ x < -16 ∨ y < -16 ∨ z < -16 := by
  by_contra! h
  have hx : x ^ 2 ≤ 256 := by nlinarith [h.1.1, h.2.1]
  have hy : y ^ 2 ≤ 256 := by nlinarith [h.1.2.1, h.2.2.1]
  have hz : z ^ 2 ≤ 256 := by nlinarith [h.1.2.2, h.2.2.2]
  change 768 < x ^ 2 + y ^ 2 + z ^ 2 at hp
  omega

private theorem improves {x y z : ℤ} {d : Fin 4}
    (h₀ : 0 ≠ d → 10 ≤ -x - y - z)
    (h₁ : 1 ≠ d → 10 ≤ 4*x - y - z)
    (h₂ : 2 ≠ d → 10 ≤ 4*y - z - x)
    (h₃ : 3 ≠ d → 10 ≤ 4*z - x - y)
    (t : Fin 4) (ht : t ≠ d) :
    sqLen ((x,y,z) - offset t) < sqLen (x,y,z) := by
  fin_cases t
  · have hh := h₀ ht
    norm_num [sqLen, offset]
    linarith
  · have hh := h₁ ht
    norm_num [sqLen, offset]
    linarith
  · have hh := h₂ ht
    norm_num [sqLen, offset]
    linarith
  · have hh := h₃ ht
    norm_num [sqLen, offset]
    linarith

private theorem choose_offset {a : L → (D → S) → G} (hr : Rules a)
    (p : L) (h : ¬ CanReduce a p) :
    ∃ d : Fin 4, ∀ t ≠ d, sqLen (p - offset t) < sqLen p ∨ sqLen (p - offset t) ≤ 1572 := by
  by_cases hp : sqLen p ≤ 768
  · exact ⟨0, fun t _ => Or.inr (sqLen_sub_small hp t)⟩
  obtain ⟨x,y,z⟩ := p
  have hL := locked_of_rules hr h
  change Locked x y ∧ Locked y z ∧ Locked z x at hL
  unfold Locked at hL
  rcases some_large (lt_of_not_ge hp) with hpos | hx | hy | hz
  · refine ⟨0, fun t ht => Or.inl (improves ?_ ?_ ?_ ?_ t ht)⟩ <;> omega
  · refine ⟨1, fun t ht => Or.inl (improves ?_ ?_ ?_ ?_ t ht)⟩ <;> omega
  · refine ⟨2, fun t ht => Or.inl (improves ?_ ?_ ?_ ?_ t ht)⟩ <;> omega
  · refine ⟨3, fun t ht => Or.inl (improves ?_ ?_ ?_ ?_ t ht)⟩ <;> omega

private def mass (p : L) : ℕ := 4 ^ (sqLen p).toNat

private def weight (J : Finset L) : ℕ := ∑ p ∈ J, mass p

private theorem mass_pos (p : L) : 0 < mass p := by
  unfold mass
  positivity

private theorem mass_le_weight {J : Finset L} {p : L} (hp : p ∈ J) : mass p ≤ weight J :=
  Finset.single_le_sum (f := mass) (fun q _ => Nat.zero_le (mass q)) hp

private theorem mass_drop {p q : L} (h : sqLen p < sqLen q) : 4 * mass p ≤ mass q := by
  have hp := sqLen_nonneg p
  unfold mass
  rw [Nat.mul_comm, ← pow_succ]
  exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem weight_insert (p : L) (J : Finset L) :
    weight (insert p J) ≤ mass p + weight J := by
  by_cases hp : p ∈ J
  · rw [Finset.insert_eq_of_mem hp]
    exact Nat.le_add_left _ _
  · unfold weight
    exact (Finset.sum_insert hp).le

private theorem weight_replace {J : Finset L} {p j k : L} (hp : p ∈ J)
    (hj : sqLen j < sqLen p) (hk : sqLen k < sqLen p) :
    weight (insert j (insert k (J.erase p))) < weight J := by
  have hsum : weight (J.erase p) + mass p = weight J := J.sum_erase_add mass hp
  have hj' := weight_insert j (insert k (J.erase p))
  have hk' := weight_insert k (J.erase p)
  have := mass_pos p
  have := mass_drop hj
  have := mass_drop hk
  omega

private theorem weight_shift {a : L → (D → S) → G} (hr : Rules a)
    {J : Finset L} (hJ : J.card ≤ 3)
    (h : ∀ p ∈ J, ¬ CanReduce a p) {q : L} (hq : q ∈ J) (hq' : 1572 < sqLen q) :
    ∃ b : L, weight (J.image (· - b)) < weight J := by
  choose! dir hdir using fun p hp => choose_offset hr p (h p hp)
  have hc : (J.image dir).card < (Finset.univ : Finset (Fin 4)).card := by
    exact lt_of_le_of_lt (Finset.card_image_le.trans hJ) (by decide)
  obtain ⟨t, -, ht⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  refine ⟨offset t, Nat.lt_of_mul_lt_mul_left (a := 4) ?_⟩
  have hh : ∀ p ∈ J.image (· - offset t), 4 * mass p ≤ weight J := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    have ht' : t ≠ dir i := fun hti => ht (Finset.mem_image.mpr ⟨i, hi, hti.symm⟩)
    rcases hdir i hi t ht' with hlt | hsmall
    · exact (mass_drop hlt).trans (mass_le_weight hi)
    · exact (mass_drop (lt_of_le_of_lt hsmall hq')).trans (mass_le_weight hq)
  have hpos := (mass_pos q).trans_le (mass_le_weight hq)
  calc
    4 * weight (J.image (· - offset t)) =
        ∑ p ∈ J.image (· - offset t), 4 * mass p := Finset.mul_sum _ _ _
    _ ≤ (J.image (· - offset t)).card • weight J := Finset.sum_le_card_nsmul _ _ _ hh
    _ ≤ 3 * weight J := by
      rw [smul_eq_mul]
      exact Nat.mul_le_mul_right _ (Finset.card_image_le.trans hJ)
    _ < 4 * weight J := by omega

/- Precomposition changes the coordinates used by a witness to Good. -/
private def precoord (T : X → X) (m : (X → S) →* G) : (X → S) →* G where
  toFun f := m (fun x => f (T x))
  map_one' := m.map_one
  map_mul' f g := m.map_mul (fun x => f (T x)) (fun x => g (T x))

private theorem good_restore {a : L → (D → S) → G} {J : Finset L} {p j k : L}
    {r : D → D → D} (hd : Determines a p j k r)
    (hg : Good a (insert j (insert k (J.erase p)))) : Good a J := by
  obtain ⟨m, hm⟩ := hg
  have hj := hm j (Finset.mem_insert_self _ _)
  have hk := hm k (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  refine ⟨precoord (fun x => Function.update x p (r (x j) (x k))) m, ?_⟩
  intro i hi f
  by_cases hip : i = p
  · subst i
    simpa only [precoord, MonoidHom.coe_mk, OneHom.coe_mk, Function.update_self] using
      hd m hj hk f
  · have hi' := hm i (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_erase.mpr ⟨hip, hi⟩)))
    simpa only [precoord, MonoidHom.coe_mk, OneHom.coe_mk, Function.update_of_ne hip] using
      hi' f

private theorem det_translate {a : L → (D → S) → G} {b i j k : L} {r : D → D → D}
    (hd : Determines a (b+i) (b+j) (b+k) r) : Determines (fun t => a (b+t)) i j k r := by
  intro m hj hk f
  let m' := precoord (fun x q => x (q - b)) m
  have he (t : L) (ht : AtSlot (fun u => a (b+u)) m t) : AtSlot a m' (b+t) := by
    intro g
    change m (fun x => g (x (b + t - b))) = a (b + t) g
    rw [add_sub_cancel_left]
    exact ht g
  have h := hd m' (he j hj) (he k hk) f
  change m (fun x => f (r (x (b+j-b)) (x (b+k-b)))) = a (b+i) f at h
  simpa only [add_sub_cancel_left] using h

private theorem rule_translate {a : L → (D → S) → G} {b i j k : L}
    (hd : AddRule a (b+i) (b+j) (b+k)) : AddRule (fun t => a (b+t)) i j k :=
  ⟨det_translate hd.1, det_translate hd.2.1, det_translate hd.2.2⟩

private theorem rules_translate {a : L → (D → S) → G} (b : L) (hr : Rules a) :
    Rules (fun t => a (b+t)) := by
  intro p
  have h := hr (b+p)
  simp only [add_assoc] at h
  exact ⟨rule_translate h.1, rule_translate h.2.1, rule_translate h.2.2⟩

private theorem good_translate {a : L → (D → S) → G} {J : Finset L} {b : L}
    (hg : Good a (J.image (fun t => b + t))) : Good (fun t => a (b+t)) J := by
  obtain ⟨m, hm⟩ := hg
  refine ⟨precoord (fun x t => x (b+t)) m, ?_⟩
  intro i hi f
  exact hm (b+i) (Finset.mem_image_of_mem _ hi) f

private theorem good_untranslate {a : L → (D → S) → G} {J : Finset L} {b : L}
    (hg : Good (fun t => a (b+t)) (J.image (· - b))) : Good a J := by
  obtain ⟨m, hm⟩ := hg
  refine ⟨precoord (fun x t => x (t-b)) m, ?_⟩
  intro i hi f
  have h := hm (i-b) (Finset.mem_image_of_mem _ hi) f
  change m (fun x => f (x (i-b))) = a i f
  simpa only [add_sub_cancel] using h

private theorem exists_coreBox : ∃ K : Finset L, ∀ p, sqLen p ≤ 1572 → p ∈ K := by
  refine ⟨Finset.Icc (-1572,-1572,-1572) (1572,1572,1572), ?_⟩
  intro p hp
  obtain ⟨x,y,z⟩ := p
  change x ^ 2 + y ^ 2 + z ^ 2 ≤ 1572 at hp
  rw [Finset.mem_Icc]
  change (-1572 ≤ x ∧ -1572 ≤ y ∧ -1572 ≤ z) ∧ (x ≤ 1572 ∧ y ≤ 1572 ∧ z ≤ 1572)
  have hx : x ^ 2 ≤ 1572 := by linarith [sq_nonneg y, sq_nonneg z]
  have hy : y ^ 2 ≤ 1572 := by linarith [sq_nonneg x, sq_nonneg z]
  have hz : z ^ 2 ≤ 1572 := by linarith [sq_nonneg x, sq_nonneg y]
  have bound (t : ℤ) (h : t ^ 2 ≤ 1572) : -1572 ≤ t ∧ t ≤ 1572 := by
    constructor <;> linarith [sq_nonneg (t + 1), sq_nonneg (t - 1)]
  exact ⟨⟨(bound x hx).1, (bound y hy).1, (bound z hz).1⟩,
    (bound x hx).2, (bound y hy).2, (bound z hz).2⟩

private theorem propagate_weight {K : Finset L} (hk : ∀ p, sqLen p ≤ 1572 → p ∈ K)
    (hS : Cube S) (n : ℕ) :
    ∀ J : Finset L, weight J = n →
      ∀ a : L → (D → S) → G, Rules a →
        (∀ p : L, Good a (K.image (fun i => p + i))) → Good a J := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro J hn a hr hlocal
    apply hS
    intro I hIJ hI
    have hw : weight I ≤ n := hn ▸ (Finset.sum_le_sum_of_subset (f := mass) hIJ)
    by_cases hred : ∃ p ∈ I, CanReduce a p
    · obtain ⟨p, hp, j, k, r, hj, hk, hd⟩ := hred
      apply good_restore hd
      exact ih _ ((weight_replace hp hj hk).trans_le hw) _ rfl a hr hlocal
    push Not at hred
    by_cases hlarge : ∃ q ∈ I, 1572 < sqLen q
    · obtain ⟨q, hq, hq'⟩ := hlarge
      obtain ⟨b, hb⟩ := weight_shift hr hI hred hq hq'
      apply good_untranslate (b := b)
      apply ih _ (hb.trans_le hw) _ rfl _ (rules_translate b hr)
      intro p
      apply good_translate
      simpa only [Finset.image_image, Function.comp_def, add_assoc] using hlocal (b+p)
    push Not at hlarge
    obtain ⟨m, hm⟩ := hlocal 0
    refine ⟨m, fun i hi => hm i ?_⟩
    exact Finset.mem_image.mpr ⟨i, hk i (hlarge i hi), zero_add _⟩

theorem propagate : ∃ K : Finset L, ∀ {S G : Type} [Group S] [Group G], Cube S →
    ∀ a : L → (D → S) → G, Rules a →
      (∀ p : L, Good a (K.image (fun i => p + i))) → ∀ J, Good a J := by
  obtain ⟨K, hk⟩ := exists_coreBox
  refine ⟨K, ?_⟩
  intro S G _ _ hS a hr hlocal J
  exact propagate_weight hk hS (weight J) J rfl a hr hlocal

end Geometry
end TriLamp

namespace TriLamp

/-- Antiperiodicity at an even displacement will rule out both the constant
and the alternating sequences in the kernels of the two update maps. -/
private abbrev Sample (n : ℤ) := {a : ℤ → D // Function.Antiperiodic a (n * 2)}

variable {n : ℤ}

private lemma sample_finite (hn : 0 < n) : Finite (Sample n) := by
  let m := 2 * (n * 2)
  have hm : 0 < m := by unfold m; omega
  have hmod (a : Sample n) (i : ℤ) : a.val (i % m) = a.val i := by
    rw [Int.emod_def, mul_comm m (i / m)]
    simpa only [Int.cast_id] using a.property.periodic_two_mul.sub_int_mul_eq (x := i) (i / m)
  refine Finite.of_injective
    (fun a : Sample n => fun i : Set.Ico (0 : ℤ) m => a.val i.val) ?_
  intro a b h
  apply Subtype.ext
  funext i
  rw [← hmod a i, ← hmod b i]
  exact congrFun h ⟨i % m, Int.emod_nonneg i hm.ne', Int.emod_lt_of_pos i hm⟩

private def step (n : ℤ) : Equiv.Perm (Sample n) where
  toFun a := ⟨_, a.property.add_const 1⟩
  invFun a := ⟨_, a.property.add_const (-1)⟩
  left_inv a := by apply Subtype.ext; funext i; simp
  right_inv a := by apply Subtype.ext; funext i; simp

private lemma step_zpow (i : ℤ) (a : Sample n) (j : ℤ) :
    ((step n ^ i) a).val j = a.val (j + i) := by
  induction i using Int.induction_on generalizing a with
  | zero => simp
  | succ i ih =>
    rw [zpow_add_one, Equiv.Perm.mul_apply, ih]
    change a.val (j + i + 1) = _
    rw [add_assoc]
  | pred i ih =>
    rw [zpow_sub_one, Equiv.Perm.mul_apply, ih]
    change a.val (j + -↑i + -1) = _
    rw [add_assoc, sub_eq_add_neg]

private def update (c : D) (a : Sample n) : Sample n :=
  ⟨fun i => c * a.val i + a.val (i + 1), by
    intro i
    dsimp only
    rw [a.property, add_right_comm, a.property, mul_neg, neg_add]⟩

private lemma update_inj {c : D} (hc : c * c = 1) :
    Function.Injective (update (n := n) c) := by
  intro a b hab
  let d := fun i => a.val i - b.val i
  have h (i : ℤ) : d (i + 1) = -c * d i := by
    have e : c * a.val i + a.val (i + 1) = c * b.val i + b.val (i + 1) :=
      congrArg (fun s : Sample n => s.val i) hab
    unfold d
    linear_combination e
  have h2 : Function.Periodic d 2 := by
    intro i
    rw [show i + 2 = i + 1 + 1 by omega, h, h, ← mul_assoc, neg_mul_neg, hc, one_mul]
  apply Subtype.ext
  funext i
  have he : d (i + n * 2) = d i := by simpa only [Int.cast_id] using h2.int_mul n i
  have hneg : -d i = d i := by
    unfold d at *
    rw [a.property, b.property] at he
    simpa only [neg_sub, neg_sub_neg] using he
  exact sub_eq_zero.mp ((show ∀ z : D, -z = z → z = 0 by decide) _ hneg)

private noncomputable def updatePerm (n : ℤ) [Finite (Sample n)] (c : D) (hc : c * c = 1) :
    Equiv.Perm (Sample n) :=
  Equiv.ofBijective (update c) (Finite.injective_iff_bijective.mp (update_inj hc))

private lemma sample_realize (hn : 0 < n) (a : Sample n) :
    ∃ y : X, Per y ∧ ∀ i, y (line i) = a.val i := by
  have := sample_finite hn
  let T := step n
  let V := updatePerm n 1 (by simp)
  let W := updatePerm n (-1) (by simp)
  have ht (s : Sample n) (i : ℤ) : (T s).val i = s.val (i + 1) := rfl
  have hv (s : Sample n) (i : ℤ) : (V s).val i = s.val i + s.val (i + 1) := by
    change 1 * s.val i + s.val (i + 1) = _
    rw [one_mul]
  have hw (s : Sample n) (i : ℤ) : (W s).val i = s.val i + (V s).val i := by
    rw [hv]
    change (-1) * s.val i + s.val (i + 1) = _
    rw [neg_one_mul, ← add_assoc, show ∀ z : D, -z = z + z by decide]
  have tv : Commute T V := by
    apply Equiv.ext
    intro s
    apply Subtype.ext
    funext i
    simp only [Equiv.Perm.mul_apply, ht, hv]
  have tw : Commute T W := by
    apply Equiv.ext
    intro s
    apply Subtype.ext
    funext i
    simp only [Equiv.Perm.mul_apply, ht, hv, hw]
  have vw : Commute V W := by
    apply Equiv.ext
    intro s
    apply Subtype.ext
    funext i
    simp only [Equiv.Perm.mul_apply, hv, hw]
    abel
  let F : Sample n → X := fun s p => (trip T V W p s).val 0
  have hp (p q : L) : F a (p + q) = F (trip T V W p a) q := by
    simp only [F, add_comm p q, trip_add tv tw vw, Equiv.Perm.mul_apply]
  refine ⟨F a, ⟨?_, ?_⟩, ?_⟩
  · constructor <;> intro p <;>
      simp only [hp, F, trip_u, trip_v, trip_w, ht, hv, hw]
  · refine (Set.finite_range F).subset ?_
    rintro _ ⟨p, rfl⟩
    exact ⟨trip T V W p a, funext fun q => (hp p q).symm⟩
  · intro i
    simpa [F, line, trip, T] using step_zpow i a 0

/-- Every prescription on finitely many points of the first coordinate axis
extends to a configuration with a finite shift orbit. -/
theorem realize (x : X) (I : Finset ℤ) :
    ∃ y : X, Per y ∧ ∀ i ∈ I, y (line i) = x (line i) := by
  let n : ℤ := ↑(I.sup Int.natAbs) + 1
  have hn : 0 < n := by unfold n; omega
  let N := n * 2
  have hN : N ≠ 0 := by unfold N; omega
  let a (i : ℤ) := (-1 : D) ^ ((i + n) / N) * x (line ((i + n) % N - n))
  have ha : Function.Antiperiodic a N := by
    intro i
    unfold a
    rw [add_right_comm, Int.add_emod_right, Int.add_ediv_of_dvd_right (dvd_refl N),
      Int.ediv_self hN, zpow_add_one₀ (by simp : (-1 : D) ≠ 0)]
    simp
  obtain ⟨y, hy, h⟩ := sample_realize hn ⟨a, ha⟩
  refine ⟨y, hy, ?_⟩
  intro i hi
  have hb : i.natAbs ≤ I.sup Int.natAbs := Finset.le_sup hi
  have lo : 0 ≤ i + n := by unfold n; omega
  have high : i + n < N := by unfold N n; omega
  rw [h]
  change a i = _
  simp [a, Int.ediv_eq_zero_of_lt lo high, Int.emod_eq_of_lt lo high]

end TriLamp

namespace TriLamp

section Detector

variable {S G H : Type} [Group S] [Group G] [Group H]

def Lamps (a : L → (D → S) → G) : Subgroup G :=
  Subgroup.closure {g | ∃ i f, a i f = g}

/-- A word represented by a finite portion of the line with transverse
coordinates j and k. The same function realizes the word both on periodic
configurations and under every compatible witness to Good. -/
private def OnLine (a : L → (D → S) → G) (ev : G →* H) (em : ({x : X // Per x} → S) →* H)
    (j k : ℤ) (g : G) : Prop :=
  ∃ (I : Finset ℤ) (F : X → S),
    (∀ x y : X, (∀ i ∈ I, x (i,j,k) = y (i,j,k)) → F x = F y) ∧
    ev g = em (fun x => F x.val) ∧
    ∀ m : (X → S) →* G, (∀ i ∈ I, AtSlot a m (i,j,k)) → m F = g

variable {a : L → (D → S) → G} {ev : G →* H} {em : ({x : X // Per x} → S) →* H}
  {j k r s : ℤ} {g h : G}

private theorem onLine_move (op : D → D → D)
    (hcfg : ∀ x : X, Cfg x → ∀ i, x (i,j,k) = op (x (i,r,s)) (x (i+1,r,s)))
    (hd : ∀ i, Determines a (i,j,k) (i,r,s) (i+1,r,s) op)
    (hg : OnLine a ev em j k g) : OnLine a ev em r s g := by
  obtain ⟨I, F, hf, he, hm⟩ := hg
  let T : X → X := fun x p => op (x (p.1,r,s)) (x (p.1+1,r,s))
  let J := I ∪ I.image (· + 1)
  have h₁ (i : ℤ) (hi : i ∈ I) : i ∈ J := Finset.mem_union_left _ hi
  have h₂ (i : ℤ) (hi : i ∈ I) : i+1 ∈ J :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem (· + 1) hi)
  refine ⟨J, fun x => F (T x), ?_, ?_, ?_⟩
  · intro x y hxy
    apply hf
    intro i hi
    exact congrArg₂ op (hxy i (h₁ i hi)) (hxy (i+1) (h₂ i hi))
  · rw [he]
    apply congrArg em
    funext x
    exact hf _ _ (fun i _ => hcfg x.val x.property.1 i)
  · intro m hslot
    let m' : (X → S) →* G :=
      { toFun := fun f => m (fun x => f (T x))
        map_one' := m.map_one
        map_mul' := fun f g => m.map_mul (fun x => f (T x)) (fun x => g (T x)) }
    have hs (i : ℤ) (hi : i ∈ I) : AtSlot a m' (i,j,k) :=
      fun f => hd i m (hslot i (h₁ i hi)) (hslot (i+1) (h₂ i hi)) f
    exact hm m' hs

private theorem onLine_v (ha : Rules a) (hg : OnLine a ev em (j+1) k g) :
    OnLine a ev em j k g := by
  apply onLine_move (· + ·) _ _ hg
  · intro x hx i
    simpa only [u, v, Prod.mk_add_mk, add_zero] using hx.1 (i,j,k)
  · intro i
    simpa only [u, v, Prod.mk_add_mk, add_zero] using (ha (i,j,k)).1.1

private theorem onLine_w (ha : Rules a) (hg : OnLine a ev em j (k+1) g) :
    OnLine a ev em j k g := by
  apply onLine_move (fun d e => e - d) _ _ hg
  · intro x hx i
    have hcfg := hx.2 (i,j,k)
    rw [hx.1, show ∀ d e : D, d + (d + e) = e - d by decide] at hcfg
    simpa only [u, w, Prod.mk_add_mk, add_zero] using hcfg
  · intro i m h₁ h₂ f
    have hd := (ha (i,j,k)).2.2.2.1
    simp only [u, w, Prod.mk_add_mk, add_zero] at hd
    exact hd m h₂ h₁ f

private theorem onLine_lower (ha : Rules a) (hr : r ≤ j) (hs : s ≤ k)
    (hg : OnLine a ev em j k g) : OnLine a ev em r s g := by
  have hfirst : OnLine a ev em r k g := by
    induction r, hr using Int.leInductionDown with
    | base => exact hg
    | pred i _ ih =>
      apply onLine_v ha
      simpa only [sub_add_cancel] using ih
  induction s, hs using Int.leInductionDown with
  | base => exact hfirst
  | pred i _ ih =>
    apply onLine_w ha
    simpa only [sub_add_cancel] using ih

private theorem onLine_mul (hg : OnLine a ev em j k g) (hh : OnLine a ev em j k h) :
    OnLine a ev em j k (g*h) := by
  obtain ⟨I, F, hf, he, hm⟩ := hg
  obtain ⟨I', F', hf', he', hm'⟩ := hh
  refine ⟨I ∪ I', F * F', ?_, ?_, ?_⟩
  · intro x y hxy
    exact congrArg₂ (· * ·)
      (hf x y (fun i hi => hxy i (Finset.mem_union_left _ hi)))
      (hf' x y (fun i hi => hxy i (Finset.mem_union_right _ hi)))
  · rw [map_mul, he, he']
    exact (em.map_mul _ _).symm
  · intro m hslot
    rw [map_mul, hm m (fun i hi => hslot i (Finset.mem_union_left _ hi)),
      hm' m (fun i hi => hslot i (Finset.mem_union_right _ hi))]

private theorem onLine_inv (hg : OnLine a ev em j k g) : OnLine a ev em j k g⁻¹ := by
  obtain ⟨I, F, hf, he, hm⟩ := hg
  refine ⟨I, F⁻¹, fun x y hxy => congrArg Inv.inv (hf x y hxy), ?_, ?_⟩
  · rw [map_inv, he]
    exact (map_inv em _).symm
  · intro m hslot
    rw [map_inv, hm m hslot]

private theorem lamps_onLine (ha : Rules a)
    (test : ∀ i f, ev (a i f) = em (fun x => f (x.val i))) (hg : g ∈ Lamps a) :
    ∃ j k : ℤ, OnLine a ev em j k g := by
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨⟨i,j,k⟩, f, rfl⟩ := hg
    refine ⟨j, k, {i}, fun x => f (x (i,j,k)), ?_, test _ _, ?_⟩
    · exact fun x y hxy => congrArg f (hxy i (Finset.mem_singleton_self i))
    · exact fun m hslot => hslot i (Finset.mem_singleton_self i) f
  | one =>
    refine ⟨0, 0, ∅, 1, fun _ _ _ => rfl, ?_, fun m _ => m.map_one⟩
    exact ev.map_one.trans em.map_one.symm
  | mul g h _ _ hg hh =>
    obtain ⟨j,k,hg⟩ := hg
    obtain ⟨r,s,hh⟩ := hh
    exact ⟨min j r, min k s, onLine_mul
      (onLine_lower ha (min_le_left _ _) (min_le_left _ _) hg)
      (onLine_lower ha (min_le_right _ _) (min_le_right _ _) hh)⟩
  | inv g _ hg =>
    obtain ⟨j,k,hg⟩ := hg
    exact ⟨j, k, onLine_inv hg⟩

private theorem samples_onLine
    (samples : ∀ (x : X) (I : Finset ℤ), ∃ y : X, Per y ∧ ∀ i ∈ I, y (line i) = x (line i))
    (x : X) (I : Finset ℤ) (j k : ℤ) :
    ∃ y : X, Per y ∧ ∀ i ∈ I, y (i,j,k) = x (i,j,k) := by
  let p : L := (0,j,k)
  obtain ⟨y, hy, hxy⟩ := samples (shift p x) I
  refine ⟨shift (-p) y, ?_, ?_⟩
  · refine ⟨⟨fun i => ?_, fun i => ?_⟩, hy.2.subset ?_⟩
    · simpa only [shift, add_assoc] using hy.1.1 (-p+i)
    · simpa only [shift, add_assoc] using hy.1.2 (-p+i)
    · rintro _ ⟨q, rfl⟩
      exact ⟨-p+q, by funext i; simp only [shift, add_assoc]⟩
  · intro i hi
    have e : p + line i = (i,j,k) := by simp [p, line]
    change y (-p + (i,j,k)) = x (i,j,k)
    rw [← e, neg_add_cancel_left]
    exact hxy i hi

theorem detect (a : L → (D → S) → G) (ha : Rules a) (good : ∀ J, Good a J)
    (samples : ∀ (x : X) (I : Finset ℤ), ∃ y : X, Per y ∧ ∀ i ∈ I, y (line i) = x (line i))
    (ev : G →* H) (em : ({x : X // Per x} → S) →* H) (inj : Function.Injective em)
    (test : ∀ i f, ev (a i f) = em (fun x => f (x.val i)))
    (g : G) (hg : g ∈ Lamps a) (he : ev g = 1) : g = 1 := by
  obtain ⟨j, k, I, F, hf, heq, hm⟩ := lamps_onLine ha test hg
  have hp : (fun x : {x : X // Per x} => F x.val) = 1 :=
    inj (heq.symm.trans (he.trans em.map_one.symm))
  have hone : F = 1 := by
    funext x
    obtain ⟨y, hy, hxy⟩ := samples_onLine samples x I j k
    exact (hf y x hxy).symm.trans (congrFun hp ⟨y, hy⟩)
  obtain ⟨m, hslot⟩ := good (I.image (fun i => (i,j,k)))
  rw [← hm m (fun i hi => hslot _ (Finset.mem_image_of_mem (fun i => (i,j,k)) hi)), hone, map_one]

end Detector
end TriLamp

namespace TriLamp
open CubeProof
open scoped commutatorElement

variable {S G H : Type} [Group S] [Group G] [Group H]

namespace SurvivesProof

def lamp (i : L) : S →* (X → S) := cell (fun x : X => x i = 1)

def joint (i j : L) : S →* (X → S) := cell (fun x : X => x i = 1 ∧ x j = 0)

lemma joint_bracket (i j : L) (s t : S) :
    ⁅lamp i s, joint i j t⁆ = joint i j ⁅s, t⁆ := by
  funext x
  change ⁅lamp i s x, joint i j t x⁆ = joint i j ⁅s, t⁆ x
  by_cases hi : x i = 1 <;> by_cases hj : x j = 0 <;> simp [lamp, joint, cell, hi, hj, -map_commutatorElement]

lemma joint_disjoint (i j : L) (s t : S) : Commute (lamp j s) (joint i j t) := by
  apply funext
  intro x
  by_cases hj : x j = 0 <;> simp [lamp, joint, cell, hj]

/-- If the two slot images coincide as sets, the image of the cylinder
`i = 1, j = 0` is trivial. Elements there commute with the second copy
and hence also with the first, so every commutator vanishes. -/
lemma joint_killed [Group.IsPerfect S] (q : (X → S) →* G) (i j : L)
    (he : Set.range (fun s => q (lamp i s)) = Set.range (fun s => q (lamp j s)))
    (s : S) : q (joint i j s) = 1 := by
  apply perfect_mem (q.comp (joint i j)).ker _ s
  intro t u
  have hm : q (lamp i t) ∈ Set.range (fun s => q (lamp j s)) := by
    rw [← he]
    exact ⟨t, rfl⟩
  obtain ⟨v, hv⟩ := hm
  change q (lamp j v) = q (lamp i t) at hv
  change q (joint i j ⁅t, u⁆) = 1
  rw [← joint_bracket, map_commutatorElement, ← hv]
  exact ((joint_disjoint i j v u).map q).commutator_eq

lemma has_sample
    (samples : ∀ (x : X) (I : Finset ℤ), ∃ y : X, Per y ∧ ∀ i ∈ I, y (line i) = x (line i))
    (i j : ℤ) (hij : i ≠ j) :
    ∃ y : {x : X // Per x}, y.val (line i) = 1 ∧ y.val (line j) = 0 := by
  let x : X := fun k => if k = line i then 1 else 0
  obtain ⟨y, hy, he⟩ := samples x {i, j}
  refine ⟨⟨y, hy⟩, ?_, ?_⟩
  · simpa [x] using he i (by simp)
  · simpa [x, line, hij.symm] using he j (by simp)

lemma detects_joint [Group.IsPerfect S] (a : L → (D → S) → G)
    (ev : G →* H) (em : ({x : X // Per x} → S) →* H)
    (inj : Function.Injective em) (test : ∀ i f, ev (a i f) = em (fun x => f (x.val i)))
    (m : (X → S) →* G) (i j : L) (hi : AtSlot a m i) (hj : AtSlot a m j)
    (y : {x : X // Per x}) (hyi : y.val i = 1) (hyj : y.val j = 0)
    (s : S) (hs : s ≠ 1) : m (joint i j s) ≠ 1 := by
  let z := em.comp (reindex (fun x : {x : X // Per x} => x.val))
  have h (k : L) (hk : AtSlot a m k) (f : D → S) :
      (ev.comp m) (fun x => f (x k)) = z (fun x => f (x k)) := by
    rw [MonoidHom.comp_apply, hk]
    exact test k f
  have he : ev (m (joint i j s)) = em (fun x => joint i j s x.val) :=
    two_slot_ext (m := ev.comp m) (n := z) (i := i) (j := j) (h i hi) (h j hj)
      (fun b c => if b = 1 ∧ c = 0 then s else 1)
  intro h1
  rw [h1, map_one] at he
  have he' : (fun x : {x : X // Per x} => joint i j s x.val) = 1 :=
    inj (he.symm.trans (map_one em).symm)
  apply hs
  simpa [joint, cell, hyi, hyj] using congrFun he' y

end SurvivesProof

open SurvivesProof

/-- A nontrivial element of every finite-index subgroup survives in its whole
derived series. We only use finiteness of the quotient by the normal core. -/
theorem survives [Nontrivial S] [Group.IsPerfect S] (a : L → (D → S) → G)
    (good : ∀ J, Good a J)
    (samples : ∀ (x : X) (I : Finset ℤ), ∃ y : X, Per y ∧ ∀ i ∈ I, y (line i) = x (line i))
    (ev : G →* H) (em : ({x : X // Per x} → S) →* H) (inj : Function.Injective em)
    (test : ∀ i f, ev (a i f) = em (fun x => f (x.val i)))
    (B : Subgroup G) (hB : B.FiniteIndex) :
    ¬ (∀ g : B, g ≠ 1 → ∃ n : ℕ, g ∉ derivedSeries B n) := by
  let q := QuotientGroup.mk' B.normalCore
  let images (i : ℤ) := Set.range (fun s : S => q (a (line i) (fun d => if d = 1 then s else 1)))
  obtain ⟨i, j, hij, he⟩ := Finite.exists_ne_map_eq_of_infinite images
  obtain ⟨m, hm⟩ := good {line i, line j}
  have hi := hm (line i) (by simp)
  have hj := hm (line j) (by simp)
  have him (k : ℤ) (hk : AtSlot a m (line k)) :
      Set.range (fun s => (q.comp m) (lamp (line k) s)) = images k := by
    apply congrArg Set.range
    funext s
    exact congrArg q (hk (fun d => if d = 1 then s else 1))
  let f := m.comp (joint (line i) (line j))
  have hf (s : S) : f s ∈ B := by
    apply B.normalCore_le
    apply (QuotientGroup.eq_one_iff _).mp
    exact joint_killed (q.comp m) (line i) (line j)
      ((him i hi).trans (he.trans (him j hj).symm)) s
  let r := f.codRestrict B hf
  obtain ⟨y, hyi, hyj⟩ := has_sample samples i j hij
  obtain ⟨s, hs⟩ := exists_ne (1 : S)
  have hr : r s ≠ 1 := by
    intro h
    exact detects_joint a ev em inj test m _ _ hi hj y hyi hyj s hs (congrArg B.subtype h)
  intro h
  obtain ⟨n, hn⟩ := h (r s) hr
  apply hn
  apply map_derivedSeries_le_derivedSeries r n
  exact Subgroup.mem_map_of_mem r (by rw [Group.IsPerfect.derivedSeries_eq_top]; exact Subgroup.mem_top _)

end TriLamp

namespace TriLamp
abbrev Pnt := {x : X // Per x}

lemma shift_add (p q : L) (x : X) : shift p (shift q x) = shift (q+p) x := by
  funext i
  simp [shift, add_assoc]

@[simp] lemma shift_zero (x : X) : shift 0 x = x := by funext i; simp [shift]

lemma shift_per {x : X} (hx : Per x) (p : L) : Per (shift p x) := by
  refine ⟨⟨fun i => ?_, fun i => ?_⟩, hx.2.subset ?_⟩
  · simpa [shift, add_assoc] using hx.1.1 (p+i)
  · simpa [shift, add_assoc] using hx.1.2 (p+i)
  · rintro _ ⟨q,rfl⟩
    exact ⟨p+q, (shift_add q p x).symm⟩

abbrev Orb (x : Pnt) := ↥(Set.range fun p => shift p x.val)
instance (x : Pnt) : Finite (Orb x) := x.property.2

def pt {x : Pnt} (y : Orb x) : Pnt :=
  ⟨y.val, by obtain ⟨y, p, rfl⟩ := y; exact shift_per x.property p⟩

def turn {x : Pnt} (p : L) (y : Orb x) : Orb x :=
  ⟨shift p y.val, by
    obtain ⟨y,q,rfl⟩ := y
    exact ⟨q+p, (shift_add p q _).symm⟩⟩

lemma turn_add {x : Pnt} (p q : L) (y : Orb x) :
    turn p (turn q y) = turn (q+p) y := Subtype.ext (shift_add p q _)

@[simp] lemma turn_zero {x : Pnt} (y : Orb x) : turn 0 y = y :=
  Subtype.ext (shift_zero _)

variable {S : Type} [Group S]

abbrev Tests (S : Type) := ∀ x : Pnt, Equiv.Perm (Orb x × S)

def move (p : L) : Tests S := fun _ =>
  { toFun := fun z => (turn (-p) z.1,z.2)
    invFun := fun z => (turn p z.1,z.2)
    left_inv := by rintro ⟨y,s⟩; simp [turn_add]
    right_inv := by rintro ⟨y,s⟩; simp [turn_add] }

def paint : (Pnt → S) →* Tests S where
  toFun f _ :=
    { toFun := fun z => (z.1, f (pt z.1) * z.2)
      invFun := fun z => (z.1, (f (pt z.1))⁻¹ * z.2)
      left_inv := by rintro ⟨y,s⟩; simp
      right_inv := by rintro ⟨y,s⟩; simp }
  map_one' := by
    funext x
    apply Equiv.Perm.ext
    intro z
    exact Prod.ext rfl (one_mul z.2)
  map_mul' f g := by
    funext x
    apply Equiv.Perm.ext
    intro z
    exact Prod.ext rfl (mul_assoc _ _ _)

theorem paint_inj : Function.Injective (paint (S := S)) := by
  intro f g h
  funext x
  let y : Orb x := ⟨x.val,0,shift_zero _⟩
  have hh := congrArg (fun q : Tests S => (q x (y,1)).2) h
  change f x * 1 = g x * 1 at hh
  simpa using hh

omit [Group S] in
theorem move_add (p q : L) :
    move (S := S) (p + q) = move p * move q := by
  funext x
  apply Equiv.Perm.ext
  rintro ⟨y,s⟩
  change (turn (-(p+q)) y,s) = (turn (-p) (turn (-q) y),s)
  rw [turn_add,neg_add_rev]

theorem move_paint (p : L) (f : Pnt → S) :
    move p * paint f * (move p)⁻¹ =
    paint (fun x => f ⟨shift p x.val, shift_per x.property p⟩) := by
  funext x
  apply Equiv.Perm.ext
  rintro ⟨y,s⟩
  exact Prod.ext (by change turn (-p) (turn p y) = y; simp [turn_add]) rfl

end TriLamp

namespace TriLamp

abbrev Table (K : Finset L) (S : Type) := (K → D) → S
abbrev Gen (K : Finset L) (S : Type) := Fin 3 ⊕ Table K S

variable {K : Finset L} {S G H : Type} [Group S] [Group G] [Group H]
def coord (i : K) (f : D → S) : Table K S := fun x => f (x i)
def view (K : Finset L) (x : Pnt) : K → D := fun i => x.val i.val

structure Board (o : K) (S G : Type) [Group S] [Group G] where
  t : L → G
  add : ∀ p q, t (p+q) = t p * t q
  b : Table K S →* G
  same : ∀ f g, (∀ x, f (view K x) = g (view K x)) → b f = b g
  act : ∀ (i : K) (f : D → S), t i.val * b (coord o f) * (t i.val)⁻¹ = b (coord i f)

variable {o : K}

namespace Board
variable (A : Board o S G)
@[simp] lemma zero : A.t 0 = 1 := by
  simpa using (mul_left_cancel (a := A.t 0) (b := A.t 0) (c := 1)
    (by rw [← A.add,add_zero,mul_one]))

lemma neg (p : L) : A.t (-p) = (A.t p)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← A.add,neg_add_cancel,A.zero])

lemma zsmul (p : L) (n : ℤ) : A.t (n • p) = A.t p ^ n := by
  let h : Multiplicative L →* G :=
    { toFun z := A.t z.toAdd
      map_one' := A.zero
      map_mul' x y := A.add x.toAdd y.toAdd }
  exact map_zpow h (Multiplicative.ofAdd p) n

lemma comm (p q : L) : Commute (A.t p) (A.t q) := by
  show A.t p * A.t q = A.t q * A.t p
  rw [← A.add,← A.add,add_comm]

def a (i : L) (f : D → S) : G := A.t i * A.b (coord o f) * (A.t i)⁻¹

def letters : Gen K S → G := Sum.elim ![A.t u,A.t v,A.t w] A.b

end Board

def walk (g : Gen K S → G) := trip (g (.inl 0)) (g (.inl 1)) (g (.inl 2))

omit [Group S] in
lemma walk_map (h : G →* H) (g : Gen K S → G) (p : L) :
    h (walk g p) = walk (h ∘ g) p := by simp only [walk,trip,map_mul,map_zpow,Function.comp_apply]

lemma Board.walk_letters (A : Board o S G) (p : L) :
    walk A.letters p = A.t p := by
  change A.t u ^ p.1 * A.t v ^ p.2.1 * A.t w ^ p.2.2 = _
  rw [← A.zsmul, ← A.zsmul, ← A.zsmul, ← A.add, ← A.add]
  congr 1
  ext <;> simp [u,v,w]

def Laws (o : K) (g : Gen K S → G) : Prop :=
  (∀ i j : Fin 3, g (.inl i) * g (.inl j) = g (.inl j) * g (.inl i)) ∧
  (∀ f h, g (.inr (f*h)) = g (.inr f) * g (.inr h)) ∧
  (∀ f h, (∀ x, f (view K x) = h (view K x)) → g (.inr f) = g (.inr h)) ∧
  (∀ (i : K) f, walk g i.val * g (.inr (coord o f)) * (walk g i.val)⁻¹ = g (.inr (coord i f)))

lemma Board.laws (A : Board o S G) : Laws o A.letters := by
  refine ⟨?_,fun f g => map_mul A.b f g,A.same,?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact (A.comm u v).eq
      | exact (A.comm v u).eq
      | exact (A.comm u w).eq
      | exact (A.comm w u).eq
      | exact (A.comm v w).eq
      | exact (A.comm w v).eq
  · intro i f
    rw [A.walk_letters]
    exact A.act i f

def ofLaws (g : Gen K S → G) (h : Laws o g) : Board o S G where
  t := walk g
  add := trip_add (h.1 0 1) (h.1 0 2) (h.1 1 2)
  b :=
    { toFun f := g (.inr f)
      map_mul' := h.2.1
      map_one' := by
        have q := h.2.1 1 1
        rw [one_mul] at q
        exact mul_left_cancel ((mul_one _).trans q) |>.symm }
  same := h.2.2.1
  act := h.2.2.2

def rels (o : K) (g : Gen K S → G) : Set G :=
  Set.range (fun ij : Fin 3 × Fin 3 =>
    g (.inl ij.1) * g (.inl ij.2) * (g (.inl ij.2) * g (.inl ij.1))⁻¹) ∪
  Set.range (fun fh : Table K S × Table K S =>
    g (.inr (fh.1 * fh.2)) * (g (.inr fh.1) * g (.inr fh.2))⁻¹) ∪
  Set.range (fun fh : {z : Table K S × Table K S // ∀ x, z.1 (view K x) = z.2 (view K x)} =>
    g (.inr fh.val.1) * (g (.inr fh.val.2))⁻¹) ∪
  Set.range (fun d : K × (D → S) =>
    walk g d.1.val * g (.inr (coord o d.2)) * (walk g d.1.val)⁻¹ *
      (g (.inr (coord d.1 d.2)))⁻¹)

theorem rels_finite [Finite S] (o : K) (g : Gen K S → G) : (rels o g).Finite :=
  (((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _)).union
    (Set.finite_range _)

theorem rels_iff (o : K) (g : Gen K S → G) (h : G →* H) :
    (∀ r ∈ rels o g, h r = 1) ↔ Laws o (h ∘ g) := by
  simp only [rels,Laws, Set.mem_union,or_imp,forall_and,Set.forall_mem_range, Prod.forall,Subtype.forall,
    map_mul,map_inv,walk_map,mul_inv_eq_one,Function.comp_apply,and_assoc]

def Universal (A : Board o S G) : Prop :=
  (∀ M : Subgroup G, (∀ i, A.letters i ∈ M) → ∀ g, g ∈ M) ∧
   ∀ {Y : Type} [Group Y] (B : Board o S Y), ∃ h : G →* Y,
      (∀ p, h (A.t p) = B.t p) ∧ ∀ f, h (A.b f) = B.b f

theorem present (o : K) (S : Type) [Group S] [Finite S] :
    ∃ (n : ℕ) (R : Set (FreeGroup (Fin n))), R.Finite ∧
      ∃ A : Board o S (PresentedGroup R), Universal A := by
  classical
  let := Fintype.ofFinite (Gen K S)
  let n := Fintype.card (Gen K S)
  let e : Gen K S ≃ Fin n := Fintype.equivFin _
  let g : Gen K S → FreeGroup (Fin n) := FreeGroup.of ∘ e
  let R := rels o g
  let q := PresentedGroup.mk R
  have hq := (rels_iff o g q).mp (fun _ h => PresentedGroup.one_of_mem h)
  let A := ofLaws (q ∘ g) hq
  have letEq : ∀ i, A.letters i = PresentedGroup.of (e i) := by
    rintro (j|f)
    · fin_cases j <;> simp [A, Board.letters, ofLaws, walk,g,q,PresentedGroup.of]
    · rfl
  refine ⟨n,R,rels_finite _ _,A,?_,?_⟩
  · intro M hm
    apply PresentedGroup.generated_by
    intro i
    obtain ⟨j,rfl⟩ := e.surjective i
    rw [← letEq]
    exact hm j
  · intro Y _ B
    let l := B.letters ∘ e.symm
    have h1 : (FreeGroup.lift l) ∘ g = B.letters := by
      funext j
      simp [g,l]
    have hl := (rels_iff o g (FreeGroup.lift l)).mpr (h1.symm ▸ B.laws)
    let h : PresentedGroup R →* Y := PresentedGroup.toGroup hl
    have h2 : h ∘ A.letters = B.letters := by
      funext j
      simp [letEq,h, l]
    refine ⟨h,fun p => ?_,fun f => congrFun h2 (.inr f)⟩
    rw [← A.walk_letters, walk_map, h2, B.walk_letters]

end TriLamp

namespace TriLamp
namespace Board

variable {K : Finset L} {o : K} {S G : Type} [Group S] [Group G]
variable (A : Board o S G)

def fill (K : Finset L) (z : K → D) : X :=
  fun i => if h : i ∈ K then z ⟨i,h⟩ else 0

def readAt (p : L) : (X → S) →* G :=
  (MulAut.conj (A.t p)).toMonoidHom.comp (A.b.comp
    (CubeProof.reindex fun z : K → D => shift (-p) (fill K z)))

lemma at_read (p : L) (i : K) : AtSlot A.a (A.readAt p) (p+i.val) := by
  intro f
  change A.t p * A.b (fun z => f (fill K z (-p + (p + i.val)))) * (A.t p)⁻¹ = _
  rw [neg_add_cancel_left]
  have hf : (fun z => f (fill K z i.val)) = coord i f := by
    funext z
    simp [fill,coord]
  rw [hf,← A.act,a,A.add,mul_inv_rev]
  group

theorem local_good (J : Finset L) (h : J ⊆ K) (p : L) :
    Good A.a (J.image (fun i => p+i)) := by
  refine ⟨A.readAt p,?_⟩
  intro x hx
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
  exact A.at_read p ⟨i,h hi⟩

theorem sub_rule [Group.IsPerfect S] (p : L) (i j k : K) (r : D → D → D)
    (eq : ∀ x : Pnt, r (x.val j.val) (x.val k.val) = x.val i.val) :
    Determines A.a (p+i.val) (p+j.val) (p+k.val) r := by
  intro m hj hk f
  rw [two_slot_ext (n := A.readAt p)
    (fun t => (hj t).trans ((A.at_read p j t).symm))
    (fun t => (hk t).trans ((A.at_read p k t).symm)) (fun s t => f (r s t))]
  rw [← A.at_read p i f]
  unfold readAt
  simp only [MonoidHom.comp_apply]
  congr 1
  apply A.same
  intro x
  change f (r (fill K (view K x) (-p + (p+j.val))) (fill K (view K x) (-p + (p+k.val)))) =
    f (fill K (view K x) (-p + (p+i.val)))
  simp [fill, view,eq]

theorem sum_rule [Group.IsPerfect S] (p : L) (i j k : K)
    (h : ∀ x : Pnt, x.val k.val = x.val i.val + x.val j.val) :
    AddRule A.a (p+i.val) (p+j.val) (p+k.val) := by
  refine ⟨A.sub_rule p k i j _ (fun x => (h x).symm), A.sub_rule p j k i _ ?_,
    A.sub_rule p i k j _ ?_⟩
  · intro x; rw [h, add_sub_cancel_left]
  · intro x; rw [h, add_sub_cancel_right]

theorem rules [Group.IsPerfect S] (hz : (0 : L) ∈ K)
    (hu : u ∈ K) (hv : v ∈ K) (hw : w ∈ K) : Rules A.a := by
  have h1 (x : Pnt) : x.val v = x.val 0 + x.val u := by simpa using x.property.1.1 0
  have h2 (x : Pnt) : x.val w = x.val 0 + x.val v := by simpa using x.property.1.2 0
  have h3 (x : Pnt) : x.val u = x.val 0 + x.val w := by
    rw [h2,h1]
    have z (y : D) : y + (y + y) = 0 := by revert y; decide
    rw [← add_assoc (x.val 0) (x.val 0) (x.val u),
      ← add_assoc,← add_assoc (x.val 0) (x.val 0) (x.val 0)]
    rw [add_assoc (x.val 0) (x.val 0) (x.val 0),z,zero_add]
  intro p
  refine ⟨?_,?_,?_⟩
  · simpa using A.sum_rule p ⟨0,hz⟩ ⟨u,hu⟩ ⟨v,hv⟩ h1
  · simpa using A.sum_rule p ⟨0,hz⟩ ⟨v,hv⟩ ⟨w,hw⟩ h2
  · simpa using A.sum_rule p ⟨0,hz⟩ ⟨w,hw⟩ ⟨u,hu⟩ h3

end Board
end TriLamp

namespace TriLamp

/-- Every word consists of a lamp element followed by a translation. -/
theorem normalForm {K : Finset L} {o : K} {S G : Type} [Group S] [Group G] [Group.IsPerfect S]
    (A : Board o S G) (hA : Universal A) (g : G) :
    ∃ p : L, ∃ l ∈ Subgroup.closure {z : G | ∃ i f, A.a i f = z}, g = l * A.t p := by
  let U := Subgroup.closure {z : G | ∃ i f, A.a i f = z}
  have ha (i f) : A.a i f ∈ U := Subgroup.subset_closure ⟨i, f, rfl⟩
  have ht (p : L) : U ≤ U.comap (MulAut.conj (A.t p)).toMonoidHom := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i, f, rfl⟩
    change A.t p * A.a i f * (A.t p)⁻¹ ∈ U
    simpa only [Board.a, A.add, mul_inv_rev, mul_assoc] using ha (p + i) f
  have hc (p : L) (l : G) (hl : l ∈ U) : A.t p * l * (A.t p)⁻¹ ∈ U := ht p hl
  let M : Subgroup G :=
    { carrier := {z | ∃ p : L, ∃ l ∈ U, z = l * A.t p}
      one_mem' := ⟨0, 1, U.one_mem, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨p, l, hl, rfl⟩ ⟨q, k, hk, rfl⟩
        refine ⟨p + q, _, U.mul_mem hl (hc p k hk), ?_⟩
        rw [A.add]
        group
      inv_mem' := by
        rintro _ ⟨p, l, hl, rfl⟩
        refine ⟨-p, _, hc (-p) _ (U.inv_mem hl), ?_⟩
        rw [A.neg]
        group }
  have htr (p : L) : A.t p ∈ M := ⟨p, 1, U.one_mem, (one_mul _).symm⟩
  have : Nonempty K := ⟨o⟩
  refine hA.1 M ?_ g
  rintro (j | f)
  · fin_cases j
    · exact htr u
    · exact htr v
    · exact htr w
  · have hb : A.b f ∈ U := by
      apply CubeProof.slots_generate (U.comap A.b) _ f
      intro i k
      change A.b (coord i k) ∈ U
      rw [← A.act]
      exact ha i.val k
    exact ⟨0, A.b f, hb, by rw [A.zero, mul_one]; rfl⟩

/-- Project to a nonzero coordinate and reduce modulo one more than its magnitude. -/
theorem separate_degree {p : L} (hp : p ≠ 0) :
    ∃ (Y : Type) (_ : Group Y) (_ : Finite Y) (d : L → Y),
      (∀ x y, d (x + y) = d x * d y) ∧ d p ≠ 1 := by
  have h : ∃ f : L → ℤ, (∀ x y, f (x + y) = f x + f y) ∧ f p ≠ 0 := by
    by_cases h1 : p.1 = 0
    · by_cases h2 : p.2.1 = 0
      · exact ⟨fun x => x.2.2, fun _ _ => rfl,
          fun h3 => hp (Prod.ext h1 (Prod.ext h2 h3))⟩
      · exact ⟨fun x => x.2.1, fun _ _ => rfl, h2⟩
    · exact ⟨fun x => x.1, fun _ _ => rfl, h1⟩
  obtain ⟨f, hadd, hne⟩ := h
  let N := (f p).natAbs + 1
  refine ⟨Multiplicative (ZMod N), inferInstance, inferInstance,
    fun x => Multiplicative.ofAdd (f x : ZMod N), ?_, ?_⟩
  · intro x y
    dsimp only
    rw [hadd, Int.cast_add]
    rfl
  · rw [Ne, ofAdd_eq_one, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd]
    exact fun hdiv => Nat.not_succ_le_self _ (Nat.le_of_dvd (Int.natAbs_pos.mpr hne) hdiv)

end TriLamp

open OMA.S_mo_491978

namespace TriLamp

variable {K : Finset L} {o : K} {S G : Type} [Group S] [Group G]

def testing (ho : o.val = 0) (S : Type) [Group S] : Board o S (Tests S) where
  t := move
  add := move_add
  b := paint.comp (CubeProof.reindex (view K))
  same := by
    intro f g h
    exact congrArg paint (show (fun x => f (view K x)) = fun x => g (view K x) from funext h)
  act := by
    intro i f
    simp only [MonoidHom.comp_apply, move_paint]
    congr 1
    funext x
    change f (x.val (i.val + o.val)) = f (x.val i.val)
    rw [ho,add_zero]

lemma eval_test (A : Board o S G) (hA : Universal A) (ho : o.val = 0) :
    ∃ ev : G →* Tests S, ∀ i f, ev (A.a i f) = paint (fun x => f (x.val i)) := by
  obtain ⟨ev,he,hb⟩ := hA.2 (testing ho S)
  refine ⟨ev,fun i f => ?_⟩
  rw [Board.a,map_mul,map_mul,map_inv,he,hb]
  change move i * paint (fun x : Pnt => f (x.val o.val)) * (move i)⁻¹ = _
  rw [move_paint,ho]
  simp [shift]

lemma translate_test (A : Board o S G) (hA : Universal A)
    {p : L} (hp : p ≠ 0) (l : G) (hl : l ∈ Lamps A.a) :
    ∃ N : Subgroup G, N.Normal ∧ N.FiniteIndex ∧ l * A.t p ∉ N := by
  obtain ⟨Y,_,_,d,hd,hp'⟩ := separate_degree hp
  let B : Board o S Y :=
    { t := d
      add := hd
      b := 1
      same := by intros; rfl
      act := by simp }
  obtain ⟨e,et,eb⟩ := hA.2 B
  have inc : Lamps A.a ≤ e.ker := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i,f,rfl⟩
    change e (A.a i f) = 1
    rw [Board.a,map_mul,map_mul,map_inv,eb]
    simp [B]
  refine ⟨e.ker,inferInstance,inferInstance,?_⟩
  rw [MonoidHom.mem_ker,map_mul,MonoidHom.mem_ker.mp (inc hl),one_mul,et]
  exact hp'

theorem residual [Group.IsPerfect S] [Finite S] (A : Board o S G) (hA : Universal A)
    (ha : Rules A.a) (good : ∀ J, Good A.a J)
    (ev : G →* Tests S) (test : ∀ i f, ev (A.a i f) = paint (fun x => f (x.val i))) :
    ResiduallyFinite G := by
  intro g hg
  obtain ⟨p,l,hl,rfl⟩ := normalForm A hA g
  by_cases hp : p = 0
  · subst p
    rw [A.zero, mul_one] at hg ⊢
    have hn : ev l ≠ 1 := fun he => hg (detect A.a ha good realize ev paint paint_inj test l hl he)
    obtain ⟨x,hx⟩ := Function.ne_iff.mp hn
    let e : G →* Equiv.Perm (Orb x × S) := (Pi.evalMonoidHom _ x).comp ev
    exact ⟨e.ker,inferInstance,inferInstance,fun h => hx (MonoidHom.mem_ker.mp h)⟩
  · exact translate_test A hA hp l hl

end TriLamp

open TriLamp

theorem OMA.solution : type_of% @OMA.S_mo_491978.main := by
  obtain ⟨S,_,_,_,_,hs⟩ := exists_split
  obtain ⟨J,hJ⟩ := propagate
  let K : Finset L := insert 0 (insert u (insert v (insert w J)))
  let o : K := ⟨0, by simp [K]⟩
  obtain ⟨n,R,hfin,A,hA⟩ := present o S
  have ha := A.rules o.property (by simp [K]) (by simp [K]) (by simp [K])
  have inc : J ⊆ K := fun i hi => by simp [K,hi]
  have good := hJ (cube_of_split hs) A.a ha (A.local_good J inc)
  obtain ⟨ev,test⟩ := eval_test A hA rfl
  exact ⟨n,R,hfin,residual A hA ha good ev test,
    fun B hB => survives A.a good realize ev paint paint_inj test B hB⟩
