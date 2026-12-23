import OMAStatements.S_mo_485778
-- Upstream: lefttosolve statements/mo-485778.lean (declaration OMA.S_mo_485778.main)
-- Credit: @TataSatyaPratheek
-- Idea: the fields of G2FiniteData do not force the first conjunct. Countermodel: G = PSU(3,3) x PSL(2,7) x Z with the
-- discrete topology, sl3 = 1 x PSL(2,7) x Z, g22 = the PSU(3,3) image, dim = 0 / 8 / 14 on finite / infinite proper /
-- whole subgroups; then K = PSU(3,3) x 1 x Z is a closed proper overgroup of the PSU(3,3) image of dimension 8.
-- The two groups are built as permutation groups (on the 28 isotropic points of the Hermitian unital over F9, and on the
-- projective line over F7); their orders come from an explicit stabiliser chain (Schreier-Sims style certificate) and
-- their simplicity from Iwasawa's criterion (K. Iwasawa 1941; Mathlib's MulAction.IwasawaStructure) with the 2-transitive
-- action and the conjugates of a root subgroup normal in a point stabiliser.

namespace OMA.G2Prim

open Equiv Subgroup
open scoped Pointwise

/-! ### Permutations of `Fin n` as lists -/

def nthD {α : Type} (d : α) : List α → ℕ → α
  | [], _ => d
  | a :: _, 0 => a
  | _ :: l, k + 1 => nthD d l k

def nth (l : List ℕ) (i : ℕ) : ℕ := nthD 0 l i

def comp (n : ℕ) (l1 l2 : List ℕ) : List ℕ := (List.range n).map (fun i => nth l1 (nth l2 i))

def leq : List ℕ → List ℕ → Bool
  | [], [] => true
  | a :: l, b :: m => Nat.beq a b && leq l m
  | _, _ => false

theorem leq_eq : ∀ {l m : List ℕ}, leq l m = true → l = m
  | [], [], _ => rfl
  | a :: l, b :: m, h => by
    simp only [leq, Bool.and_eq_true, Nat.beq_eq] at h
    rw [h.1, leq_eq h.2]
  | [], _ :: _, h => by simp [leq] at h
  | _ :: _, [], h => by simp [leq] at h

theorem nth_eq (l : List ℕ) (i : ℕ) : nth l i = l.getD i 0 := by
  unfold nth
  induction l generalizing i with
  | nil => simp [nthD]
  | cons a l ih => cases i <;> simp [nthD, ih]

theorem nth_map_range (f : ℕ → ℕ) {n i : ℕ} (h : i < n) : nth ((List.range n).map f) i = f i := by
  rw [nth_eq]; simp [h]

theorem nth_range {n i : ℕ} (h : i < n) : nth (List.range n) i = i := by
  rw [nth_eq]; simp [h]

theorem ne_of_beq {a b : ℕ} (h : Nat.beq a b = false) : a ≠ b := fun e => by
  subst e; simp at h

theorem of_all {n : ℕ} {f : ℕ → Bool} (h : (List.range n).all f = true) {i : ℕ} (hi : i < n) :
    f i = true := by
  rw [List.all_eq_true] at h; exact h i (List.mem_range.2 hi)

variable {n : ℕ}

/-- `σ` is represented by the list `l`. -/
def Rep (σ : Perm (Fin n)) (l : List ℕ) : Prop := ∀ i : Fin n, (σ i : ℕ) = nth l i

theorem rep_one : Rep (1 : Perm (Fin n)) (List.range n) := fun i => by
  rw [nth_range i.2]; rfl

theorem rep_mul {σ τ : Perm (Fin n)} {l1 l2 : List ℕ} (h1 : Rep σ l1) (h2 : Rep τ l2) :
    Rep (σ * τ) (comp n l1 l2) := fun i => by
  rw [Perm.mul_apply, h1, h2, comp, nth_map_range _ i.2]

theorem rep_ext {σ τ : Perm (Fin n)} {l : List ℕ} (h1 : Rep σ l) (h2 : Rep τ l) : σ = τ :=
  Equiv.ext fun i => Fin.ext ((h1 i).trans (h2 i).symm)

theorem rep_of_leq {σ : Perm (Fin n)} {l m : List ℕ} (h1 : Rep σ l) (h : leq l m = true) : Rep σ m := by
  rw [← leq_eq h]; exact h1

theorem rep_of_leq' {σ : Perm (Fin n)} {l m : List ℕ} (h1 : Rep σ l) (h : leq m l = true) : Rep σ m := by
  rw [leq_eq h]; exact h1

theorem rep_ext' {σ τ : Perm (Fin n)} {l m : List ℕ} (h1 : Rep σ l) (h2 : Rep τ m)
    (h : leq l m = true) : σ = τ :=
  rep_ext (rep_of_leq h1 h) h2

theorem rep_inv {σ : Perm (Fin n)} {l li : List ℕ} (h : Rep σ l)
    (hb : ∀ i < n, nth li i < n) (hc : ∀ i < n, nth l (nth li i) = i) : Rep σ⁻¹ li := fun i => by
  have hj : σ ⟨nth li i, hb i i.2⟩ = i := Fin.ext (by rw [h]; exact hc i i.2)
  rw [Perm.inv_eq_iff_eq.mpr hj.symm]

def chkP (n : ℕ) (l li : List ℕ) : Bool := (List.range n).all fun i =>
  Nat.blt (nth l i) n && Nat.blt (nth li i) n && Nat.beq (nth l (nth li i)) i &&
    Nat.beq (nth li (nth l i)) i

theorem chkP_spec {l li : List ℕ} (h : chkP n l li = true) {i : ℕ} (hi : i < n) :
    ((nth l i < n ∧ nth li i < n) ∧ nth l (nth li i) = i) ∧ nth li (nth l i) = i := by
  have := of_all h hi
  simpa only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] using this

def mkPerm (l li : List ℕ) (h : chkP n l li = true) : Perm (Fin n) where
  toFun i := ⟨nth l i, (chkP_spec h i.2).1.1.1⟩
  invFun i := ⟨nth li i, (chkP_spec h i.2).1.1.2⟩
  left_inv i := Fin.ext (chkP_spec h i.2).2
  right_inv i := Fin.ext (chkP_spec h i.2).1.2

theorem rep_mk {l li : List ℕ} (h : chkP n l li = true) : Rep (mkPerm l li h) l := fun _ => rfl

def gen (a b : Perm (Fin n)) : Bool → Perm (Fin n)
  | true => a
  | false => b

def wP (a b : Perm (Fin n)) (w : List Bool) : Perm (Fin n) := w.foldr (fun x acc => gen a b x * acc) 1

def gL (la lb : List ℕ) : Bool → List ℕ
  | true => la
  | false => lb

def wL (n : ℕ) (la lb : List ℕ) (w : List Bool) : List ℕ :=
  w.foldr (fun x acc => comp n (gL la lb x) acc) (List.range n)

theorem rep_w {a b : Perm (Fin n)} {la lb : List ℕ} (ha : Rep a la) (hb : Rep b lb) :
    ∀ w : List Bool, Rep (wP a b w) (wL n la lb w)
  | [] => rep_one
  | true :: w => rep_mul ha (rep_w ha hb w)
  | false :: w => rep_mul hb (rep_w ha hb w)

abbrev Gp (a b : Perm (Fin n)) : Subgroup (Perm (Fin n)) := closure {a, b}

theorem wP_mem (a b : Perm (Fin n)) : ∀ w : List Bool, wP a b w ∈ Gp a b
  | [] => one_mem _
  | true :: w => mul_mem (subset_closure (Set.mem_insert a {b})) (wP_mem a b w)
  | false :: w => mul_mem (subset_closure (Set.mem_insert_of_mem a (Set.mem_singleton b))) (wP_mem a b w)

def lp (n : ℕ) (l : List ℕ) : ℕ → List ℕ
  | 0 => List.range n
  | k + 1 => comp n l (lp n l k)

theorem rep_pow {c : Perm (Fin n)} {l : List ℕ} (h : Rep c l) : ∀ k : ℕ, Rep (c ^ k) (lp n l k)
  | 0 => by rw [pow_zero]; exact rep_one
  | k + 1 => by rw [pow_succ']; exact rep_mul h (rep_pow h k)

/-! ### Abstract certificate: stabiliser chain and Iwasawa data -/

structure Cert (n m : ℕ) (a b c z : Perm (Fin n)) (U V : Fin n → Perm (Fin n)) (o e p : Fin n) :
    Prop where
  hoe : o ≠ e
  hm : 0 < m
  hU : ∀ x, U x ∈ Gp a b
  hUo : ∀ x, U x o = x
  hU1 : U o = 1
  hV : ∀ y, V y ∈ Gp a b
  hVo : ∀ y, V y o = o
  hVe : ∀ y, y ≠ o → V y e = y
  hV1 : V e = 1
  hc : c ∈ Gp a b
  hco : c o = o
  hce : c e = e
  hcm : c ^ m = 1
  hcp : ∀ k < m, ∀ k' < m, (c ^ k) p = (c ^ k') p → k = k'
  hcl : ∀ s ∈ ({a, b} : Set (Perm (Fin n))), ∀ x y, y ≠ o →
    ∃ x' y', ∃ k : ℕ, y' ≠ o ∧ s * U x * V y = U x' * V y' * c ^ k
  hz : z ∈ Gp a b
  hcz : c * z * c⁻¹ = z ^ 2
  hVz : ∀ y, y ≠ o → V y * z * (V y)⁻¹ ∈ zpowers z
  hgen : ∀ N : Subgroup (Perm (Fin n)), (∀ x (k : ℕ), U x * z ^ k * (U x)⁻¹ ∈ N) → a ∈ N ∧ b ∈ N

section Abs

variable {m : ℕ} {a b c z : Perm (Fin n)} {U V : Fin n → Perm (Fin n)} {o e p : Fin n}

theorem pow_fix {g : Perm (Fin n)} {x : Fin n} (h : g x = x) : ∀ k : ℕ, (g ^ k) x = x
  | 0 => by rw [pow_zero]; rfl
  | k + 1 => by rw [pow_succ', Perm.mul_apply, pow_fix h k, h]

def PX (U V : Fin n → Perm (Fin n)) (c : Perm (Fin n)) (o : Fin n) (g : Perm (Fin n)) : Prop :=
  ∃ x y, ∃ k : ℕ, y ≠ o ∧ g = U x * V y * c ^ k

theorem px_mul (C : Cert n m a b c z U V o e p) {s g : Perm (Fin n)}
    (hs : s ∈ ({a, b} : Set (Perm (Fin n)))) (hg : PX U V c o g) : PX U V c o (s * g) := by
  obtain ⟨x, y, k, hy, rfl⟩ := hg
  obtain ⟨x', y', j, hy', h⟩ := C.hcl s hs x y hy
  refine ⟨x', y', j + k, hy', ?_⟩
  calc s * (U x * V y * c ^ k) = s * U x * V y * c ^ k := by simp only [mul_assoc]
    _ = U x' * V y' * c ^ j * c ^ k := by rw [h]
    _ = U x' * V y' * c ^ (j + k) := by rw [pow_add]; simp only [mul_assoc]

theorem px_pow (C : Cert n m a b c z U V o e p) {s : Perm (Fin n)}
    (hs : s ∈ ({a, b} : Set (Perm (Fin n)))) :
    ∀ (j : ℕ) {g : Perm (Fin n)}, PX U V c o g → PX U V c o (s ^ j * g)
  | 0, g, hg => by rwa [pow_zero, one_mul]
  | j + 1, g, hg => by rw [pow_succ', mul_assoc]; exact px_mul C hs (px_pow C hs j hg)

theorem px_inv (C : Cert n m a b c z U V o e p) {s g : Perm (Fin n)}
    (hs : s ∈ ({a, b} : Set (Perm (Fin n)))) (hg : PX U V c o g) : PX U V c o (s⁻¹ * g) := by
  have h1 : s⁻¹ = s ^ (orderOf s - 1) := inv_eq_of_mul_eq_one_right (by
    rw [← pow_succ', Nat.sub_add_cancel (orderOf_pos s), pow_orderOf_eq_one])
  rw [h1]; exact px_pow C hs _ hg

theorem px_of_mem (C : Cert n m a b c z U V o e p) {g : Perm (Fin n)} (hg : g ∈ Gp a b) :
    PX U V c o g := by
  induction hg using Subgroup.closure_induction_left with
  | one => exact ⟨o, e, 0, C.hoe.symm, by rw [C.hU1, C.hV1, pow_zero, one_mul, one_mul]⟩
  | mul_left s hs y _ ih => exact px_mul C hs ih
  | inv_mul_cancel s hs y _ ih => exact px_inv C hs ih

theorem stab (C : Cert n m a b c z U V o e p) {g : Perm (Fin n)} (hg : g ∈ Gp a b) (ho : g o = o) :
    ∃ y, ∃ k : ℕ, y ≠ o ∧ g = V y * c ^ k := by
  obtain ⟨x, y, k, hy, rfl⟩ := px_of_mem C hg
  have hx : x = o := by
    have h2 := ho
    rwa [Perm.mul_apply, Perm.mul_apply, pow_fix C.hco, C.hVo, C.hUo] at h2
  subst hx
  exact ⟨y, k, hy, by rw [C.hU1, one_mul]⟩

theorem nz_mul {h1 h2 : Perm (Fin n)} (H1 : h1 * z * h1⁻¹ ∈ zpowers z)
    (H2 : h2 * z * h2⁻¹ ∈ zpowers z) : h1 * h2 * z * (h1 * h2)⁻¹ ∈ zpowers z := by
  obtain ⟨i, hi⟩ := mem_zpowers_iff.1 H2
  have e1 : h1 * h2 * z * (h1 * h2)⁻¹ = h1 * (h2 * z * h2⁻¹) * h1⁻¹ := by group
  rw [e1, ← hi, ← conj_zpow]
  exact zpow_mem H1 i

theorem nz_pow (C : Cert n m a b c z U V o e p) : ∀ k : ℕ, c ^ k * z * (c ^ k)⁻¹ ∈ zpowers z
  | 0 => by rw [pow_zero, one_mul, inv_one, mul_one]; exact mem_zpowers z
  | k + 1 => by
    rw [pow_succ']
    exact nz_mul (by rw [C.hcz]; exact pow_mem (mem_zpowers z) 2) (nz_pow C k)

theorem nz_stab (C : Cert n m a b c z U V o e p) {g : Perm (Fin n)} (hg : g ∈ Gp a b)
    (ho : g o = o) : g * z * g⁻¹ ∈ zpowers z := by
  obtain ⟨y, k, hy, rfl⟩ := stab C hg ho
  exact nz_mul (C.hVz y hy) (nz_pow C k)

def zM (C : Cert n m a b c z U V o e p) : Gp a b := ⟨z, C.hz⟩
def cM (C : Cert n m a b c z U V o e p) : Gp a b := ⟨c, C.hc⟩
def UM (C : Cert n m a b c z U V o e p) (x : Fin n) : Gp a b := ⟨U x, C.hU x⟩
def VM (C : Cert n m a b c z U V o e p) (x : Fin n) : Gp a b := ⟨V x, C.hV x⟩

theorem smul_eq' (g : Gp a b) (x : Fin n) : g • x = (g : Perm (Fin n)) x := rfl

theorem conjA (C : Cert n m a b c z U V o e p) (q r : Gp a b)
    (hqr : ((q⁻¹ * r : Gp a b) : Perm (Fin n)) o = o) :
    r * zM C * r⁻¹ ∈ zpowers (q * zM C * q⁻¹) := by
  obtain ⟨i, hi⟩ := mem_zpowers_iff.1 (nz_stab C (q⁻¹ * r).2 hqr)
  have hi' : zM C ^ i = (q⁻¹ * r) * zM C * (q⁻¹ * r)⁻¹ := Subtype.ext (by simpa [zM] using hi)
  have e1 : r * zM C * r⁻¹ = q * ((q⁻¹ * r) * zM C * (q⁻¹ * r)⁻¹) * q⁻¹ := by group
  rw [e1, ← hi', ← conj_zpow]
  exact zpow_mem (mem_zpowers _) i

def T (C : Cert n m a b c z U V o e p) (x : Fin n) : Subgroup (Gp a b) :=
  zpowers (UM C x * zM C * (UM C x)⁻¹)

theorem top_of (C : Cert n m a b c z U V o e p) (K : Subgroup (Gp a b))
    (hK : ∀ x (k : ℕ), UM C x * zM C ^ k * (UM C x)⁻¹ ∈ K) : K = ⊤ := by
  have h2 := C.hgen (K.map (Gp a b).subtype) (fun x k => ⟨_, hK x k, rfl⟩)
  have hle : Gp a b ≤ K.map (Gp a b).subtype := (closure_le _).2 (by
    intro s hs
    rcases hs with rfl | rfl
    exacts [h2.1, h2.2])
  refine eq_top_iff.2 fun g _ => ?_
  obtain ⟨g', hg', he⟩ := hle g.2
  rwa [show g' = g from Subtype.ext he] at hg'

theorem perfect (C : Cert n m a b c z U V o e p) : commutator (Gp a b) = ⊤ := by
  apply top_of C
  intro x k
  have hz : zM C ∈ commutator (Gp a b) := by
    have h1 := Subgroup.commutator_mem_commutator (mem_top (cM C)) (mem_top (zM C))
    have h3 : cM C * zM C * (cM C)⁻¹ = zM C ^ 2 := Subtype.ext (by simpa [cM, zM] using C.hcz)
    rw [commutatorElement_def, h3, pow_two, mul_inv_cancel_right] at h1
    exact h1
  exact (inferInstance : (commutator (Gp a b)).Normal).conj_mem _ (pow_mem hz k) _

theorem is_conj (C : Cert n m a b c z U V o e p) (g : Gp a b) (x : Fin n) :
    T C (g • x) = MulAut.conj g • T C x := by
  rw [pointwise_smul_def, T, T]
  change _ = (zpowers (UM C x * zM C * (UM C x)⁻¹)).map (MulAut.conj g).toMonoidHom
  rw [MonoidHom.map_zpowers]
  have e1 : (MulAut.conj g).toMonoidHom (UM C x * zM C * (UM C x)⁻¹) =
      (g * UM C x) * zM C * (g * UM C x)⁻¹ := by
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    group
  rw [e1]
  have hgx : U (g • x) o = (g : Perm (Fin n)) (U x o) := by rw [C.hUo, C.hUo, smul_eq']
  apply le_antisymm
  · rw [zpowers_le]
    apply conjA C
    change ((g * UM C x)⁻¹ : Perm (Fin n)) (U (g • x) o) = o
    rw [hgx, Perm.inv_eq_iff_eq]; rfl
  · rw [zpowers_le]
    apply conjA C
    change ((UM C (g • x))⁻¹ : Perm (Fin n)) ((g : Perm (Fin n)) (U x o)) = o
    rw [← hgx, Perm.inv_eq_iff_eq]; rfl

def iwa (C : Cert n m a b c z U V o e p) : MulAction.IwasawaStructure (Gp a b) (Fin n) where
  T := T C
  is_comm := fun x => zpowers_isMulCommutative (UM C x * zM C * (UM C x)⁻¹)
  is_conj := is_conj C
  is_generator := top_of C _ (fun x k => by
    rw [← conj_pow]
    exact Subgroup.mem_iSup_of_mem x (pow_mem (mem_zpowers _) k))

theorem pairs (C : Cert n m a b c z U V o e p) (x y : Fin n) (hxy : x ≠ y) :
    ∃ g : Gp a b, g • o = x ∧ g • e = y := by
  have hy' : (U x)⁻¹ y ≠ o := by
    intro h; apply hxy; rw [← C.hUo x, ← h]; exact Equiv.apply_symm_apply (U x) y
  refine ⟨UM C x * VM C ((U x)⁻¹ y), ?_, ?_⟩
  · change (U x * V ((U x)⁻¹ y)) o = x
    rw [Perm.mul_apply, C.hVo, C.hUo]
  · change (U x * V ((U x)⁻¹ y)) e = y
    rw [Perm.mul_apply, C.hVe _ hy']; exact Equiv.apply_symm_apply (U x) y

theorem simple (C : Cert n m a b c z U V o e p) : IsSimpleGroup (Gp a b) := by
  haveI : Nontrivial (Gp a b) := ⟨⟨1, UM C e, fun h => C.hoe (by
    have h2 := congrArg (fun g : Gp a b => (g : Perm (Fin n)) o) h
    simpa [UM, C.hUo] using h2)⟩⟩
  haveI : MulAction.IsPreprimitive (Gp a b) (Fin n) :=
    MulAction.isPreprimitive_of_is_two_pretransitive (MulAction.is_two_pretransitive_iff.2
      fun {x y x' y'} hxy hxy' => by
        obtain ⟨g1, h1, h1'⟩ := pairs C x y hxy
        obtain ⟨g2, h2, h2'⟩ := pairs C x' y' hxy'
        refine ⟨g2 * g1⁻¹, ?_, ?_⟩
        · rw [mul_smul, ← h1, inv_smul_smul, h2]
        · rw [mul_smul, ← h1', inv_smul_smul, h2'])
  exact MulAction.IwasawaStructure.isSimpleGroup (perfect C) (iwa C)
    ⟨fun h => Subtype.ext (Equiv.ext h)⟩

theorem card (C : Cert n m a b c z U V o e p) : Nat.card (Gp a b) = n * (n - 1) * m := by
  let f : Fin n × {y : Fin n // y ≠ o} × Fin m → Gp a b := fun t =>
    ⟨U t.1 * V t.2.1 * c ^ (t.2.2 : ℕ), mul_mem (mul_mem (C.hU _) (C.hV _)) (pow_mem C.hc _)⟩
  have hinj : Function.Injective f := by
    rintro ⟨x, ⟨y, hy⟩, k⟩ ⟨x', ⟨y', hy'⟩, k'⟩ h
    have h0 : U x * V y * c ^ (k : ℕ) = U x' * V y' * c ^ (k' : ℕ) := congrArg Subtype.val h
    have hx : x = x' := by
      have h2 := congrArg (fun g : Perm (Fin n) => g o) h0
      simpa [Perm.mul_apply, pow_fix C.hco, C.hVo, C.hUo] using h2
    subst hx
    have h1 : V y * c ^ (k : ℕ) = V y' * c ^ (k' : ℕ) := by
      rw [mul_assoc, mul_assoc] at h0; exact mul_left_cancel h0
    have hy2 : y = y' := by
      have h2 := congrArg (fun g : Perm (Fin n) => g e) h1
      simpa [Perm.mul_apply, pow_fix C.hce, C.hVe _ hy, C.hVe _ hy'] using h2
    subst hy2
    have h2 : c ^ (k : ℕ) = c ^ (k' : ℕ) := mul_left_cancel h1
    have hk : k = k' := Fin.ext (C.hcp k k.2 k' k'.2 (congrArg (fun g : Perm (Fin n) => g p) h2))
    subst hk; rfl
  have hsurj : Function.Surjective f := by
    intro g
    obtain ⟨x, y, k, hy, hg⟩ := px_of_mem C g.2
    refine ⟨(x, ⟨y, hy⟩, ⟨k % m, Nat.mod_lt _ C.hm⟩), Subtype.ext ?_⟩
    have hc : c ^ k = c ^ (k % m) := by
      conv_lhs => rw [← Nat.mod_add_div k m]
      rw [pow_add, pow_mul, C.hcm, one_pow, mul_one]
    change U x * V y * c ^ (k % m) = g
    rw [hg, hc]
  rw [← Nat.card_eq_of_bijective f ⟨hinj, hsurj⟩, Nat.card_prod, Nat.card_prod,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_fin, Fintype.card_fin, mul_assoc]
  congr 2
  rw [show Fintype.card {y : Fin n // y ≠ o} = Fintype.card {y : Fin n // ¬ (y = o)} from rfl,
    Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]

end Abs

/-! ### Concrete data and its kernel-checked certificate -/

structure Dat where
  n : ℕ
  m : ℕ
  oz : ℕ
  o : ℕ
  e : ℕ
  p : ℕ
  la : List ℕ
  lai : List ℕ
  lb : List ℕ
  lbi : List ℕ
  uw : List (List Bool)
  ut : List (List ℕ)
  uit : List (List ℕ)
  vw : List (List Bool)
  vt : List (List ℕ)
  cw : List Bool
  cl : List ℕ
  ct : List (List ℕ)
  zw : List Bool
  zl : List ℕ
  zt : List (List ℕ)
  cert : List (List (List (ℕ × ℕ × ℕ)))
  vz : List ℕ
  ga : List (ℕ × ℕ)
  gb : List (ℕ × ℕ)

namespace Dat

variable (D : Dat)

def tU (x : ℕ) : List ℕ := nthD [] D.ut x
def tUi (x : ℕ) : List ℕ := nthD [] D.uit x
def tV (x : ℕ) : List ℕ := nthD [] D.vt x
def tC (x : ℕ) : List ℕ := nthD [] D.ct x
def tZ (x : ℕ) : List ℕ := nthD [] D.zt x
def W (w : List Bool) : List ℕ := wL D.n D.la D.lb w

def chkU : Bool :=
  leq (D.tU D.o) (List.range D.n) &&
  (List.range D.n).all fun x =>
    leq (D.W (nthD [] D.uw x)) (D.tU x) && Nat.beq (nth (D.tU x) D.o) x &&
    (List.range D.n).all fun i =>
      Nat.blt (nth (D.tUi x) i) D.n && Nat.beq (nth (D.tU x) (nth (D.tUi x) i)) i

def chkV : Bool :=
  leq (D.tV D.e) (List.range D.n) &&
  (List.range D.n).all fun y =>
    leq (D.W (nthD [] D.vw y)) (D.tV y) && Nat.beq (nth (D.tV y) D.o) D.o &&
    (Nat.beq y D.o || Nat.beq (nth (D.tV y) D.e) y)

def chkC : Bool :=
  leq (D.W D.cw) D.cl && Nat.beq (nth D.cl D.o) D.o && Nat.beq (nth D.cl D.e) D.e &&
  leq (lp D.n D.cl D.m) (List.range D.n) &&
  (List.range D.m).all (fun k => leq (lp D.n D.cl k) (D.tC k)) &&
  (List.range D.m).all (fun k => (List.range D.m).all fun k' =>
    !(Nat.beq (nth (D.tC k) D.p) (nth (D.tC k') D.p)) || Nat.beq k k')

def chkZ : Bool :=
  leq (D.W D.zw) D.zl &&
  (List.range D.oz).all (fun k => leq (lp D.n D.zl k) (D.tZ k)) && Nat.blt 2 D.oz &&
  leq (comp D.n D.cl D.zl) (comp D.n (D.tZ 2) D.cl) &&
  (List.range D.n).all fun y => Nat.beq y D.o ||
    (Nat.blt (nth D.vz y) D.oz &&
      leq (comp D.n (D.tV y) D.zl) (comp D.n (D.tZ (nth D.vz y)) (D.tV y)))

def clE (ls : List ℕ) (x y : ℕ) (t : ℕ × ℕ × ℕ) : Bool :=
  Nat.blt t.1 D.n && Nat.blt t.2.1 D.n && !(Nat.beq t.2.1 D.o) && Nat.blt t.2.2 D.m &&
  leq (comp D.n (comp D.n ls (D.tU x)) (D.tV y))
    (comp D.n (comp D.n (D.tU t.1) (D.tV t.2.1)) (D.tC t.2.2))

def chkLx (ls : List ℕ) (cs : List (List (ℕ × ℕ × ℕ))) (x : ℕ) : Bool :=
  (List.range D.n).all fun y => Nat.beq y D.o || D.clE ls x y (nthD (0, 0, 0) (nthD [] cs x) y)

def prodL (g : List (ℕ × ℕ)) : List ℕ :=
  g.foldr (fun t acc => comp D.n (comp D.n (comp D.n (D.tU t.1) (D.tZ t.2)) (D.tUi t.1)) acc)
    (List.range D.n)

def chkG (ls : List ℕ) (g : List (ℕ × ℕ)) : Bool :=
  g.all (fun t => Nat.blt t.1 D.n && Nat.blt t.2 D.oz) && leq ls (D.prodL g)

structure Ok : Prop where
  ho : D.o < D.n
  he : D.e < D.n
  hp : D.p < D.n
  hoe : D.o ≠ D.e
  hm : 0 < D.m
  hA : chkP D.n D.la D.lai = true
  hB : chkP D.n D.lb D.lbi = true
  hU : D.chkU = true
  hV : D.chkV = true
  hC : D.chkC = true
  hZ : D.chkZ = true
  hLa : ∀ x < D.n, D.chkLx D.la (nthD [] D.cert 0) x = true
  hLb : ∀ x < D.n, D.chkLx D.lb (nthD [] D.cert 1) x = true
  hGa : D.chkG D.la D.ga = true
  hGb : D.chkG D.lb D.gb = true

variable {D}

def A (h : D.Ok) : Perm (Fin D.n) := mkPerm D.la D.lai h.hA
def B (h : D.Ok) : Perm (Fin D.n) := mkPerm D.lb D.lbi h.hB
def Uf (h : D.Ok) (x : Fin D.n) : Perm (Fin D.n) := wP (A h) (B h) (nthD [] D.uw x)
def Vf (h : D.Ok) (x : Fin D.n) : Perm (Fin D.n) := wP (A h) (B h) (nthD [] D.vw x)
def Cf (h : D.Ok) : Perm (Fin D.n) := wP (A h) (B h) D.cw
def Zf (h : D.Ok) : Perm (Fin D.n) := wP (A h) (B h) D.zw
def oF (h : D.Ok) : Fin D.n := ⟨D.o, h.ho⟩
def eF (h : D.Ok) : Fin D.n := ⟨D.e, h.he⟩
def pF (h : D.Ok) : Fin D.n := ⟨D.p, h.hp⟩

theorem rW (h : D.Ok) (w : List Bool) : Rep (wP (A h) (B h) w) (D.W w) :=
  rep_w (rep_mk h.hA) (rep_mk h.hB) w

theorem fU (h : D.Ok) : leq (D.tU D.o) (List.range D.n) = true ∧ ∀ x < D.n,
    ((leq (D.W (nthD [] D.uw x)) (D.tU x) = true ∧ nth (D.tU x) D.o = x) ∧
    ∀ i < D.n, nth (D.tUi x) i < D.n ∧ nth (D.tU x) (nth (D.tUi x) i) = i) := by
  have := h.hU
  simpa only [chkU, Bool.and_eq_true, List.all_eq_true, List.mem_range, Nat.beq_eq,
    Nat.blt_eq] using this

theorem rU (h : D.Ok) (x : Fin D.n) : Rep (Uf h x) (D.tU x) :=
  rep_of_leq (rW h _) ((fU h).2 x x.2).1.1

theorem rUi (h : D.Ok) (x : Fin D.n) : Rep (Uf h x)⁻¹ (D.tUi x) :=
  rep_inv (rU h x) (fun i hi => (((fU h).2 x x.2).2 i hi).1) (fun i hi => (((fU h).2 x x.2).2 i hi).2)

theorem fV (h : D.Ok) : leq (D.tV D.e) (List.range D.n) = true ∧ ∀ y < D.n,
    ((leq (D.W (nthD [] D.vw y)) (D.tV y) = true ∧ nth (D.tV y) D.o = D.o) ∧
    (y = D.o ∨ nth (D.tV y) D.e = y)) := by
  have := h.hV
  simpa only [chkV, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.mem_range,
    Nat.beq_eq] using this

theorem rV (h : D.Ok) (y : Fin D.n) : Rep (Vf h y) (D.tV y) :=
  rep_of_leq (rW h _) ((fV h).2 y y.2).1.1

theorem fC (h : D.Ok) : ((((leq (D.W D.cw) D.cl = true ∧ nth D.cl D.o = D.o) ∧ nth D.cl D.e = D.e) ∧
    leq (lp D.n D.cl D.m) (List.range D.n) = true) ∧
    ∀ k < D.m, leq (lp D.n D.cl k) (D.tC k) = true) ∧
    ∀ k < D.m, ∀ k' < D.m, (Nat.beq (nth (D.tC k) D.p) (nth (D.tC k') D.p) = false ∨ k = k') := by
  have := h.hC
  simpa only [chkC, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.mem_range,
    Nat.beq_eq, Bool.not_eq_true'] using this

theorem rC (h : D.Ok) : Rep (Cf h) D.cl := rep_of_leq (rW h _) (fC h).1.1.1.1.1

theorem rCk (h : D.Ok) {k : ℕ} (hk : k < D.m) : Rep (Cf h ^ k) (D.tC k) :=
  rep_of_leq (rep_pow (rC h) k) ((fC h).1.2 k hk)

theorem fZ (h : D.Ok) : (((leq (D.W D.zw) D.zl = true ∧
    ∀ k < D.oz, leq (lp D.n D.zl k) (D.tZ k) = true) ∧ 2 < D.oz) ∧
    leq (comp D.n D.cl D.zl) (comp D.n (D.tZ 2) D.cl) = true) ∧
    ∀ y < D.n, (y = D.o ∨ (nth D.vz y < D.oz ∧
      leq (comp D.n (D.tV y) D.zl) (comp D.n (D.tZ (nth D.vz y)) (D.tV y)) = true)) := by
  have := h.hZ
  simpa only [chkZ, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.mem_range,
    Nat.beq_eq, Nat.blt_eq] using this

theorem rZ (h : D.Ok) : Rep (Zf h) D.zl := rep_of_leq (rW h _) (fZ h).1.1.1.1

theorem rZk (h : D.Ok) {k : ℕ} (hk : k < D.oz) : Rep (Zf h ^ k) (D.tZ k) :=
  rep_of_leq (rep_pow (rZ h) k) ((fZ h).1.1.1.2 k hk)

theorem clE_spec {ls : List ℕ} {x y : ℕ} {t : ℕ × ℕ × ℕ} (hc : D.clE ls x y t = true) :
    (((t.1 < D.n ∧ t.2.1 < D.n) ∧ Nat.beq t.2.1 D.o = false) ∧ t.2.2 < D.m) ∧
    leq (comp D.n (comp D.n ls (D.tU x)) (D.tV y))
      (comp D.n (comp D.n (D.tU t.1) (D.tV t.2.1)) (D.tC t.2.2)) = true := by
  simpa only [clE, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] using hc

theorem fL {ls : List ℕ} {cs : List (List (ℕ × ℕ × ℕ))} (hc : ∀ x < D.n, D.chkLx ls cs x = true)
    (x y : ℕ) (hx : x < D.n) (hy : y < D.n) (hyo : y ≠ D.o) :
    D.clE ls x y (nthD (0, 0, 0) (nthD [] cs x) y) = true := by
  have h0 := hc x hx
  unfold chkLx at h0
  have h1 := of_all h0 hy
  simp only [Bool.or_eq_true, Nat.beq_eq] at h1
  exact h1.resolve_left hyo

theorem fG {ls : List ℕ} {g : List (ℕ × ℕ)} (hc : D.chkG ls g = true) :
    (∀ t ∈ g, t.1 < D.n ∧ t.2 < D.oz) ∧ leq ls (D.prodL g) = true := by
  simpa only [chkG, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] using hc

theorem prod_mem (h : D.Ok) (N : Subgroup (Perm (Fin D.n)))
    (hN : ∀ x (k : ℕ), Uf h x * Zf h ^ k * (Uf h x)⁻¹ ∈ N) :
    ∀ g : List (ℕ × ℕ), (∀ t ∈ g, t.1 < D.n ∧ t.2 < D.oz) → ∃ σ ∈ N, Rep σ (D.prodL g)
  | [], _ => ⟨1, one_mem _, rep_one⟩
  | t :: g, hg => by
    obtain ⟨σ, hσ, hr⟩ := prod_mem h N hN g (fun t' ht' => hg t' (List.mem_cons_of_mem _ ht'))
    have ht := hg t List.mem_cons_self
    refine ⟨Uf h ⟨t.1, ht.1⟩ * Zf h ^ t.2 * (Uf h ⟨t.1, ht.1⟩)⁻¹ * σ, mul_mem (hN _ _) hσ, ?_⟩
    exact rep_mul (rep_mul (rep_mul (rU h _) (rZk h ht.2)) (rUi h _)) hr

theorem certOf (h : D.Ok) :
    Cert D.n D.m (A h) (B h) (Cf h) (Zf h) (Uf h) (Vf h) (oF h) (eF h) (pF h) where
  hoe := fun e => h.hoe (congrArg Fin.val e)
  hm := h.hm
  hU := fun _ => wP_mem _ _ _
  hUo := fun x => Fin.ext (by rw [rU h x]; exact ((fU h).2 x x.2).1.2)
  hU1 := rep_ext' (rU h _) rep_one (fU h).1
  hV := fun _ => wP_mem _ _ _
  hVo := fun y => Fin.ext (by rw [rV h y]; exact ((fV h).2 y y.2).1.2)
  hVe := fun y hy => Fin.ext (by
    rw [rV h y]
    exact ((fV h).2 y y.2).2.resolve_left (fun e => hy (Fin.ext e)))
  hV1 := rep_ext' (rV h _) rep_one (fV h).1
  hc := wP_mem _ _ _
  hco := Fin.ext (by rw [rC h]; exact (fC h).1.1.1.1.2)
  hce := Fin.ext (by rw [rC h]; exact (fC h).1.1.1.2)
  hcm := rep_ext' (rep_pow (rC h) D.m) rep_one (fC h).1.1.2
  hcp := fun k hk k' hk' e => by
    have e2 := congrArg Fin.val e
    rw [rCk h hk, rCk h hk'] at e2
    exact ((fC h).2 k hk k' hk').resolve_left (fun ne => ne_of_beq ne e2)
  hcl := fun s hs x y hy => by
    have hyo : (y : ℕ) ≠ D.o := fun e => hy (Fin.ext e)
    rcases hs with rfl | rfl
    · obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := clE_spec (fL h.hLa x y x.2 y.2 hyo)
      exact ⟨⟨_, h1⟩, ⟨_, h2⟩, _, fun e => ne_of_beq h3 (congrArg Fin.val e),
        rep_ext' (rep_mul (rep_mul (rep_mk h.hA) (rU h x)) (rV h y))
          (rep_mul (rep_mul (rU h ⟨_, h1⟩) (rV h ⟨_, h2⟩)) (rCk h h4)) h5⟩
    · obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := clE_spec (fL h.hLb x y x.2 y.2 hyo)
      exact ⟨⟨_, h1⟩, ⟨_, h2⟩, _, fun e => ne_of_beq h3 (congrArg Fin.val e),
        rep_ext' (rep_mul (rep_mul (rep_mk h.hB) (rU h x)) (rV h y))
          (rep_mul (rep_mul (rU h ⟨_, h1⟩) (rV h ⟨_, h2⟩)) (rCk h h4)) h5⟩
  hz := wP_mem _ _ _
  hcz := by
    have e := rep_ext' (rep_mul (rC h) (rZ h)) (rep_mul (rZk h (fZ h).1.1.2) (rC h)) (fZ h).1.2
    rw [e, mul_inv_cancel_right]
  hVz := fun y hy => by
    have hyo : (y : ℕ) ≠ D.o := fun e => hy (Fin.ext e)
    obtain ⟨h1, h2⟩ := ((fZ h).2 y y.2).resolve_left hyo
    have e := rep_ext' (rep_mul (rV h y) (rZ h)) (rep_mul (rZk h h1) (rV h y)) h2
    rw [e, mul_inv_cancel_right]
    exact pow_mem (mem_zpowers _) _
  hgen := fun N hN => by
    obtain ⟨ga1, ga2⟩ := fG h.hGa
    obtain ⟨gb1, gb2⟩ := fG h.hGb
    obtain ⟨σ, hσ, hr⟩ := prod_mem h N hN D.ga ga1
    obtain ⟨τ, hτ, hr'⟩ := prod_mem h N hN D.gb gb1
    have ea : A h = σ := rep_ext' (rep_mk h.hA) hr ga2
    have eb : B h = τ := rep_ext' (rep_mk h.hB) hr' gb2
    rw [ea, eb]
    exact ⟨hσ, hτ⟩

end Dat

def Ld : Dat where
  n := 8
  m := 3
  oz := 7
  o := 0
  e := 1
  p := 2
  la := [0, 2, 3, 4, 5, 6, 7, 1]
  lai := [0, 7, 1, 2, 3, 4, 5, 6]
  lb := [1, 0, 7, 4, 3, 6, 5, 2]
  lbi := [1, 0, 7, 4, 3, 6, 5, 2]
  uw := [[], [false], [true, false], [true, true, false], [true, true, true, false], [true, true, true, true, false], [true, true, true, true, true, false], [false, true, false]]
  ut := [[0, 1, 2, 3, 4, 5, 6, 7], [1, 0, 7, 4, 3, 6, 5, 2], [2, 0, 1, 5, 4, 7, 6, 3], [3, 0, 2, 6, 5, 1, 7, 4], [4, 0, 3, 7, 6, 2, 1, 5], [5, 0, 4, 1, 7, 3, 2, 6], [6, 0, 5, 2, 1, 4, 3, 7], [7, 1, 0, 6, 3, 2, 5, 4]]
  uit := [[0, 1, 2, 3, 4, 5, 6, 7], [1, 0, 7, 4, 3, 6, 5, 2], [1, 2, 0, 7, 4, 3, 6, 5], [1, 5, 2, 0, 7, 4, 3, 6], [1, 6, 5, 2, 0, 7, 4, 3], [1, 3, 6, 5, 2, 0, 7, 4], [1, 4, 3, 6, 5, 2, 0, 7], [2, 1, 5, 4, 7, 6, 3, 0]]
  vw := [[], [], [true], [true, true], [true, true, true], [true, true, true, true], [true, true, true, true, true], [false, true, false, true, false]]
  vt := [[0, 1, 2, 3, 4, 5, 6, 7], [0, 1, 2, 3, 4, 5, 6, 7], [0, 2, 3, 4, 5, 6, 7, 1], [0, 3, 4, 5, 6, 7, 1, 2], [0, 4, 5, 6, 7, 1, 2, 3], [0, 5, 6, 7, 1, 2, 3, 4], [0, 6, 7, 1, 2, 3, 4, 5], [0, 7, 1, 2, 3, 4, 5, 6]]
  cw := [false, true, true, false, true, true, true, true, false, true, true]
  cl := [0, 1, 3, 5, 7, 2, 4, 6]
  ct := [[0, 1, 2, 3, 4, 5, 6, 7], [0, 1, 3, 5, 7, 2, 4, 6], [0, 1, 5, 2, 6, 3, 7, 4]]
  zw := [true]
  zl := [0, 2, 3, 4, 5, 6, 7, 1]
  zt := [[0, 1, 2, 3, 4, 5, 6, 7], [0, 2, 3, 4, 5, 6, 7, 1], [0, 3, 4, 5, 6, 7, 1, 2], [0, 4, 5, 6, 7, 1, 2, 3], [0, 5, 6, 7, 1, 2, 3, 4], [0, 6, 7, 1, 2, 3, 4, 5], [0, 7, 1, 2, 3, 4, 5, 6]]
  cert := [[[(0, 0, 0), (0, 2, 0), (0, 3, 0), (0, 4, 0), (0, 5, 0), (0, 6, 0), (0, 7, 0), (0, 1, 0)],
      [(0, 0, 0), (2, 1, 0), (2, 2, 0), (2, 3, 0), (2, 4, 0), (2, 5, 0), (2, 6, 0), (2, 7, 0)],
      [(0, 0, 0), (3, 1, 0), (3, 2, 0), (3, 3, 0), (3, 4, 0), (3, 5, 0), (3, 6, 0), (3, 7, 0)],
      [(0, 0, 0), (4, 1, 0), (4, 2, 0), (4, 3, 0), (4, 4, 0), (4, 5, 0), (4, 6, 0), (4, 7, 0)],
      [(0, 0, 0), (5, 1, 0), (5, 2, 0), (5, 3, 0), (5, 4, 0), (5, 5, 0), (5, 6, 0), (5, 7, 0)],
      [(0, 0, 0), (6, 1, 0), (6, 2, 0), (6, 3, 0), (6, 4, 0), (6, 5, 0), (6, 6, 0), (6, 7, 0)],
      [(0, 0, 0), (7, 2, 0), (7, 3, 0), (7, 4, 0), (7, 5, 0), (7, 6, 0), (7, 7, 0), (7, 1, 0)],
      [(0, 0, 0), (1, 7, 0), (1, 1, 0), (1, 2, 0), (1, 3, 0), (1, 4, 0), (1, 5, 0), (1, 6, 0)]],
    [[(0, 0, 0), (1, 1, 0), (1, 2, 0), (1, 3, 0), (1, 4, 0), (1, 5, 0), (1, 6, 0), (1, 7, 0)],
      [(0, 0, 0), (0, 1, 0), (0, 2, 0), (0, 3, 0), (0, 4, 0), (0, 5, 0), (0, 6, 0), (0, 7, 0)],
      [(0, 0, 0), (7, 1, 0), (7, 2, 0), (7, 3, 0), (7, 4, 0), (7, 5, 0), (7, 6, 0), (7, 7, 0)],
      [(0, 0, 0), (4, 6, 2), (4, 3, 2), (4, 7, 2), (4, 4, 2), (4, 1, 2), (4, 5, 2), (4, 2, 2)],
      [(0, 0, 0), (3, 5, 1), (3, 7, 1), (3, 2, 1), (3, 4, 1), (3, 6, 1), (3, 1, 1), (3, 3, 1)],
      [(0, 0, 0), (6, 4, 1), (6, 6, 1), (6, 1, 1), (6, 3, 1), (6, 5, 1), (6, 7, 1), (6, 2, 1)],
      [(0, 0, 0), (5, 3, 2), (5, 7, 2), (5, 4, 2), (5, 1, 2), (5, 5, 2), (5, 2, 2), (5, 6, 2)],
      [(0, 0, 0), (2, 1, 0), (2, 2, 0), (2, 3, 0), (2, 4, 0), (2, 5, 0), (2, 6, 0), (2, 7, 0)]]]
  vz := [0, 1, 1, 1, 1, 1, 1, 1]
  ga := [(0, 1)]
  gb := [(2, 1), (0, 2)]

def Pd : Dat where
  n := 28
  m := 8
  oz := 3
  o := 0
  e := 1
  p := 4
  la := [21, 16, 6, 15, 14, 0, 25, 20, 24, 5, 27, 13, 26, 12, 3, 17, 4, 1, 19, 23, 22, 2, 8, 11, 10, 9, 18, 7]
  lai := [5, 17, 21, 14, 16, 9, 2, 27, 22, 25, 24, 23, 13, 11, 4, 3, 1, 15, 26, 18, 7, 0, 20, 19, 8, 6, 12, 10]
  lb := [10, 23, 26, 5, 3, 14, 7, 8, 2, 27, 9, 16, 11, 25, 15, 19, 21, 12, 4, 18, 22, 13, 24, 6, 0, 17, 1, 20]
  lbi := [24, 26, 8, 4, 18, 3, 23, 6, 7, 10, 0, 12, 17, 21, 5, 14, 11, 25, 19, 15, 27, 16, 20, 1, 22, 13, 2, 9]
  uw := [[], [false, false, true, true], [true, true], [true, false, true, false, false], [false, true, false, true, true], [true, false, false], [true, true, true], [true, true, false], [false, true, true, false], [false, false], [false], [false, true, false, true], [true, false, true], [false, true], [false, true, false, false], [false, false, true, false, false], [true, false, false, true, true], [false, false, false, true], [true, false, true, true], [true, true, false, true, true], [false, true, false], [true], [true, false, true, false], [false, false, false, true, true], [true, false, true, true, false], [false, false, true], [false, true, true], [true, false]]
  ut := [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [1, 5, 12, 11, 14, 25, 20, 0, 27, 9, 2, 16, 3, 23, 18, 6, 19, 13, 7, 21, 26, 8, 10, 17, 22, 15, 4, 24], [2, 4, 25, 17, 3, 21, 9, 22, 10, 0, 7, 12, 18, 26, 15, 1, 14, 16, 23, 11, 8, 6, 24, 13, 27, 5, 19, 20], [3, 1, 2, 0, 27, 26, 21, 20, 14, 10, 24, 18, 15, 11, 25, 19, 13, 9, 23, 17, 5, 7, 12, 8, 22, 16, 4, 6], [4, 19, 23, 1, 10, 11, 8, 9, 14, 20, 0, 25, 15, 21, 6, 16, 12, 26, 17, 3, 7, 22, 13, 27, 24, 5, 18, 2], [5, 25, 16, 3, 0, 17, 24, 6, 18, 22, 7, 2, 4, 1, 23, 19, 12, 13, 15, 14, 10, 9, 21, 20, 27, 26, 11, 8], [6, 14, 9, 1, 15, 2, 5, 8, 27, 21, 20, 26, 19, 18, 17, 16, 3, 4, 11, 13, 24, 25, 10, 12, 7, 0, 23, 22], [7, 13, 19, 21, 17, 15, 22, 10, 25, 20, 0, 14, 12, 5, 1, 11, 6, 18, 3, 23, 24, 26, 27, 9, 2, 16, 4, 8], [8, 25, 18, 13, 12, 19, 24, 9, 17, 22, 10, 15, 11, 14, 23, 16, 7, 4, 5, 6, 0, 1, 20, 27, 26, 21, 3, 2], [9, 6, 1, 14, 5, 15, 8, 2, 26, 20, 27, 21, 16, 17, 19, 18, 13, 11, 3, 4, 24, 25, 0, 7, 10, 12, 23, 22], [10, 23, 26, 5, 3, 14, 7, 8, 2, 27, 9, 16, 11, 25, 15, 19, 21, 12, 4, 18, 22, 13, 24, 6, 0, 17, 1, 20], [11, 26, 22, 6, 12, 20, 23, 2, 13, 5, 24, 27, 21, 25, 10, 1, 19, 16, 18, 17, 9, 4, 7, 3, 14, 8, 15, 0], [12, 2, 20, 23, 17, 27, 1, 8, 21, 3, 22, 9, 16, 13, 0, 26, 15, 11, 19, 25, 10, 18, 6, 4, 5, 7, 14, 24], [13, 21, 7, 19, 15, 10, 17, 22, 0, 14, 20, 25, 1, 11, 5, 12, 3, 23, 18, 6, 24, 26, 2, 16, 9, 27, 4, 8], [14, 17, 21, 5, 10, 12, 0, 7, 4, 24, 8, 26, 3, 23, 6, 18, 11, 25, 19, 15, 9, 27, 13, 22, 20, 1, 16, 2], [15, 12, 13, 14, 9, 11, 10, 8, 3, 0, 2, 1, 5, 6, 7, 4, 16, 17, 18, 19, 27, 20, 25, 24, 22, 23, 21, 26], [16, 0, 26, 13, 3, 9, 22, 21, 7, 5, 6, 4, 15, 11, 19, 25, 23, 12, 20, 2, 18, 24, 27, 1, 8, 17, 14, 10], [17, 25, 2, 4, 18, 27, 11, 0, 9, 19, 24, 12, 6, 21, 15, 16, 14, 7, 3, 8, 10, 23, 1, 13, 20, 22, 5, 26], [18, 15, 1, 26, 0, 12, 7, 10, 5, 27, 24, 13, 14, 16, 23, 11, 17, 2, 25, 4, 6, 20, 21, 9, 22, 3, 19, 8], [19, 17, 16, 18, 21, 26, 20, 27, 0, 7, 10, 12, 3, 4, 11, 13, 1, 6, 9, 14, 25, 22, 2, 5, 8, 15, 23, 24], [20, 16, 4, 10, 19, 5, 22, 0, 7, 8, 14, 3, 25, 27, 12, 6, 26, 1, 15, 18, 2, 11, 9, 17, 13, 23, 21, 24], [21, 16, 6, 15, 14, 0, 25, 20, 24, 5, 27, 13, 26, 12, 3, 17, 4, 1, 19, 23, 22, 2, 8, 11, 10, 9, 18, 7], [22, 4, 14, 27, 23, 0, 8, 21, 20, 24, 3, 15, 9, 7, 26, 25, 18, 16, 17, 19, 6, 13, 5, 1, 12, 11, 2, 10], [23, 14, 11, 16, 15, 17, 22, 10, 20, 27, 26, 21, 5, 6, 4, 7, 18, 25, 8, 13, 1, 2, 9, 12, 24, 19, 3, 0], [24, 9, 19, 12, 26, 23, 10, 5, 1, 8, 27, 17, 13, 3, 11, 4, 20, 14, 0, 25, 21, 16, 22, 7, 18, 2, 15, 6], [25, 13, 8, 18, 19, 9, 12, 24, 10, 15, 22, 17, 23, 16, 14, 11, 5, 6, 4, 7, 0, 1, 26, 21, 27, 20, 3, 2], [26, 3, 17, 12, 5, 13, 27, 24, 9, 10, 8, 11, 4, 1, 19, 23, 15, 21, 6, 16, 2, 7, 0, 25, 20, 14, 18, 22], [27, 11, 18, 0, 15, 3, 20, 24, 6, 7, 5, 4, 13, 9, 17, 23, 2, 26, 14, 19, 8, 12, 10, 25, 21, 1, 16, 22]]
  uit := [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [7, 0, 10, 12, 26, 1, 15, 18, 21, 9, 22, 3, 2, 17, 4, 25, 11, 23, 14, 16, 6, 19, 24, 13, 27, 5, 20, 8], [9, 15, 0, 4, 1, 25, 21, 10, 20, 6, 8, 19, 11, 23, 16, 14, 17, 3, 12, 26, 27, 5, 7, 18, 22, 2, 13, 24], [3, 1, 2, 0, 26, 20, 27, 21, 23, 17, 9, 13, 22, 16, 8, 12, 25, 19, 11, 15, 7, 6, 24, 18, 10, 14, 5, 4], [10, 3, 27, 19, 0, 25, 14, 20, 6, 7, 4, 5, 16, 22, 8, 12, 15, 18, 26, 1, 9, 13, 21, 2, 24, 11, 17, 23], [4, 13, 11, 3, 12, 0, 7, 10, 27, 21, 20, 26, 16, 17, 19, 18, 2, 5, 8, 15, 23, 22, 9, 14, 6, 1, 25, 24], [25, 3, 5, 16, 17, 6, 0, 24, 7, 2, 22, 18, 23, 19, 1, 4, 15, 14, 13, 12, 10, 9, 27, 26, 20, 21, 11, 8], [10, 14, 24, 18, 26, 13, 16, 0, 27, 23, 7, 15, 12, 1, 11, 5, 25, 4, 17, 2, 9, 3, 6, 19, 20, 8, 21, 22], [20, 21, 27, 26, 17, 18, 19, 16, 0, 7, 10, 12, 4, 3, 13, 11, 15, 8, 2, 5, 22, 25, 9, 14, 6, 1, 24, 23], [22, 2, 7, 18, 19, 4, 1, 23, 6, 0, 24, 17, 25, 16, 3, 5, 12, 13, 15, 14, 9, 11, 27, 26, 20, 21, 8, 10], [24, 26, 8, 4, 18, 3, 23, 6, 7, 10, 0, 12, 17, 21, 5, 14, 11, 25, 19, 15, 27, 16, 20, 1, 22, 13, 2, 9], [27, 15, 7, 23, 21, 9, 3, 22, 25, 20, 14, 0, 4, 8, 24, 26, 17, 19, 18, 16, 5, 12, 2, 6, 10, 13, 1, 11], [14, 6, 1, 9, 23, 24, 22, 25, 7, 11, 20, 17, 0, 13, 26, 16, 12, 4, 21, 18, 2, 8, 10, 3, 27, 19, 15, 5], [8, 12, 22, 16, 26, 14, 19, 2, 27, 24, 5, 13, 15, 0, 9, 4, 23, 6, 18, 3, 10, 1, 7, 17, 20, 11, 21, 25], [6, 25, 27, 12, 8, 3, 14, 7, 10, 20, 4, 16, 5, 22, 0, 19, 26, 1, 15, 18, 24, 2, 23, 13, 9, 17, 11, 21], [9, 11, 10, 8, 15, 12, 13, 14, 7, 4, 6, 5, 1, 2, 3, 0, 16, 17, 18, 19, 21, 26, 24, 25, 23, 22, 27, 20], [1, 23, 19, 4, 11, 9, 10, 8, 24, 5, 27, 13, 17, 3, 26, 12, 0, 25, 20, 14, 18, 7, 6, 16, 21, 15, 2, 22], [7, 22, 2, 18, 3, 26, 12, 17, 19, 8, 20, 6, 11, 23, 16, 14, 15, 0, 4, 9, 24, 13, 25, 21, 10, 1, 27, 5], [4, 2, 17, 25, 19, 8, 20, 6, 27, 23, 7, 15, 5, 11, 12, 1, 13, 16, 0, 26, 21, 22, 24, 14, 10, 18, 3, 9], [8, 16, 22, 12, 13, 23, 17, 9, 24, 18, 10, 14, 11, 15, 19, 25, 2, 1, 3, 0, 6, 4, 21, 26, 27, 20, 5, 7], [7, 17, 20, 11, 2, 5, 15, 8, 9, 22, 3, 21, 14, 24, 10, 18, 1, 23, 19, 4, 0, 26, 6, 25, 27, 12, 16, 13], [5, 17, 21, 14, 16, 9, 2, 27, 22, 25, 24, 23, 13, 11, 4, 3, 1, 15, 26, 18, 7, 0, 20, 19, 8, 6, 12, 10], [5, 23, 26, 10, 1, 22, 20, 13, 6, 12, 27, 25, 24, 21, 2, 11, 17, 18, 16, 19, 8, 7, 0, 4, 9, 15, 14, 3], [27, 20, 21, 26, 14, 12, 13, 15, 18, 22, 7, 2, 23, 19, 1, 4, 3, 5, 16, 25, 8, 11, 6, 0, 24, 17, 10, 9], [18, 8, 25, 13, 15, 7, 27, 23, 9, 1, 6, 14, 3, 12, 17, 26, 21, 11, 24, 2, 16, 20, 22, 5, 0, 19, 4, 10], [20, 21, 27, 26, 18, 16, 17, 19, 2, 5, 8, 15, 6, 1, 14, 9, 13, 11, 3, 4, 25, 23, 10, 12, 7, 0, 22, 24], [22, 13, 20, 1, 12, 4, 18, 21, 10, 8, 9, 11, 3, 5, 25, 16, 19, 2, 26, 14, 24, 17, 27, 15, 7, 23, 0, 6], [3, 25, 16, 5, 11, 10, 8, 9, 20, 13, 22, 1, 21, 12, 18, 4, 26, 14, 2, 19, 6, 24, 27, 15, 7, 23, 17, 0]]
  vw := [[], [], [false, true, false, true, false, false, false], [false, true, true, true, true, false, true, true, true], [false, true, true, false, true, false, true, true, true], [false, false, true, false, true, false], [false, true, false, false, true, true, true], [false, true, true, false, false, true, false], [true, true, false, false, true, true, false, false], [true, true, false, false], [false, false, true, false, false, false, false], [true, false, true, false, true, false, false], [true, false, false, true, false, false, true, false, true], [true, false, false, false, true, true, true, false, true], [true, false, false, false, true, false, true, true], [true, true, true, false, true, false, true, false, true], [false, false, false, true, false, true, true, true], [false, true, true, false, false, false, false, false], [true, true, true, false, false, true], [false, true, false, false, true, false, true, false, false, true, false], [false, true, true, true, false, false, false, false], [false, false, false, true, true, true, false], [false, true, false, false, false, true, true, true, false, true, true], [false, false, true, true, true, true, false], [true, true, false, false, false, true, false, true, true, false], [false, false, false, false, true, false], [false, false, true, true, true, false, false, false], [false, true, false, true, true, false]]
  vt := [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 2, 3, 1, 10, 17, 22, 15, 26, 7, 9, 25, 4, 21, 18, 12, 8, 19, 20, 6, 11, 16, 24, 13, 5, 27, 23, 14], [0, 3, 2, 1, 11, 16, 23, 14, 9, 18, 20, 5, 25, 12, 6, 27, 7, 21, 19, 13, 17, 15, 26, 4, 8, 24, 10, 22], [0, 4, 9, 15, 27, 5, 13, 24, 20, 11, 17, 7, 6, 23, 3, 18, 8, 16, 12, 22, 1, 25, 19, 14, 26, 2, 21, 10], [0, 5, 19, 22, 7, 9, 26, 25, 24, 10, 14, 18, 20, 2, 23, 12, 3, 13, 11, 4, 8, 17, 15, 6, 16, 21, 1, 27], [0, 6, 24, 17, 18, 21, 12, 4, 2, 27, 9, 16, 15, 19, 25, 11, 5, 10, 26, 23, 20, 1, 8, 3, 7, 14, 22, 13], [0, 7, 12, 10, 6, 19, 20, 8, 9, 17, 23, 13, 21, 2, 11, 24, 3, 25, 16, 5, 18, 15, 22, 4, 14, 27, 1, 26], [0, 8, 21, 23, 5, 9, 20, 18, 3, 19, 27, 10, 11, 26, 6, 22, 13, 14, 12, 15, 24, 1, 4, 2, 25, 17, 16, 7], [0, 9, 4, 15, 21, 1, 10, 25, 19, 8, 20, 6, 14, 16, 11, 23, 26, 12, 17, 3, 27, 5, 2, 22, 7, 18, 13, 24], [0, 10, 12, 7, 11, 4, 3, 13, 21, 27, 26, 20, 16, 17, 19, 18, 6, 1, 14, 9, 22, 23, 15, 8, 2, 5, 24, 25], [0, 11, 18, 27, 22, 16, 12, 8, 17, 5, 21, 14, 23, 4, 1, 19, 9, 7, 25, 26, 3, 24, 13, 6, 10, 2, 15, 20], [0, 12, 7, 10, 1, 18, 26, 15, 22, 3, 9, 21, 4, 25, 17, 2, 14, 16, 23, 11, 6, 19, 27, 5, 13, 24, 20, 8], [0, 13, 16, 26, 9, 21, 3, 22, 6, 4, 5, 7, 19, 25, 11, 15, 20, 2, 12, 23, 18, 24, 8, 17, 1, 27, 14, 10], [0, 14, 20, 25, 7, 2, 18, 22, 23, 10, 5, 26, 19, 9, 24, 12, 4, 11, 13, 3, 6, 21, 1, 8, 27, 17, 15, 16], [0, 15, 9, 4, 14, 7, 3, 8, 26, 20, 21, 27, 23, 22, 24, 25, 5, 1, 11, 12, 17, 16, 10, 13, 2, 6, 19, 18], [0, 16, 26, 13, 8, 5, 15, 2, 10, 21, 1, 25, 3, 18, 6, 23, 27, 4, 14, 22, 17, 7, 19, 12, 9, 24, 11, 20], [0, 17, 24, 6, 16, 5, 3, 25, 27, 26, 20, 21, 14, 15, 12, 13, 4, 1, 23, 19, 10, 11, 22, 18, 2, 7, 9, 8], [0, 18, 27, 11, 13, 21, 19, 7, 20, 16, 10, 4, 12, 3, 17, 26, 2, 5, 15, 8, 6, 14, 23, 25, 22, 24, 1, 9], [0, 19, 22, 5, 15, 14, 12, 13, 27, 9, 16, 2, 26, 8, 24, 4, 21, 10, 1, 25, 6, 18, 20, 11, 7, 17, 23, 3], [0, 20, 14, 25, 21, 16, 6, 15, 11, 8, 9, 10, 4, 1, 19, 23, 3, 17, 12, 26, 22, 18, 13, 27, 24, 5, 2, 7], [0, 21, 8, 23, 7, 16, 1, 24, 22, 10, 17, 15, 6, 27, 25, 12, 11, 3, 4, 13, 20, 5, 26, 19, 2, 14, 18, 9], [0, 22, 5, 19, 16, 10, 20, 4, 23, 13, 9, 17, 15, 18, 1, 26, 27, 25, 6, 12, 2, 21, 7, 8, 14, 3, 11, 24], [0, 23, 21, 8, 13, 6, 10, 2, 15, 26, 1, 18, 3, 25, 5, 16, 20, 7, 11, 17, 22, 4, 24, 9, 12, 19, 14, 27], [0, 24, 17, 6, 9, 10, 8, 11, 22, 4, 27, 14, 18, 1, 26, 15, 2, 23, 20, 12, 16, 5, 7, 19, 21, 13, 3, 25], [0, 25, 14, 20, 3, 19, 10, 27, 26, 1, 18, 15, 11, 24, 21, 2, 6, 7, 4, 5, 23, 13, 22, 16, 12, 8, 17, 9], [0, 26, 16, 13, 11, 17, 20, 7, 19, 27, 10, 3, 12, 4, 21, 18, 9, 14, 1, 6, 8, 5, 24, 22, 25, 23, 15, 2], [0, 27, 18, 11, 1, 6, 9, 14, 23, 2, 20, 12, 25, 5, 16, 3, 22, 15, 10, 17, 13, 21, 24, 8, 4, 26, 19, 7]]
  cw := [true, true, false, false, false, false, true, false, true, false]
  cl := [0, 1, 3, 2, 25, 8, 13, 18, 7, 20, 11, 17, 27, 4, 22, 14, 15, 16, 6, 21, 19, 12, 23, 10, 26, 5, 9, 24]
  ct := [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 3, 2, 25, 8, 13, 18, 7, 20, 11, 17, 27, 4, 22, 14, 15, 16, 6, 21, 19, 12, 23, 10, 26, 5, 9, 24], [0, 1, 2, 3, 5, 7, 4, 6, 18, 19, 17, 16, 24, 25, 23, 22, 14, 15, 13, 12, 21, 27, 10, 11, 9, 8, 20, 26], [0, 1, 3, 2, 8, 18, 25, 13, 6, 21, 16, 15, 26, 5, 10, 23, 22, 14, 4, 27, 12, 24, 11, 17, 20, 7, 19, 9], [0, 1, 2, 3, 7, 6, 5, 4, 13, 12, 15, 14, 9, 8, 11, 10, 23, 22, 25, 24, 27, 26, 17, 16, 19, 18, 21, 20], [0, 1, 3, 2, 18, 13, 8, 25, 4, 27, 14, 22, 20, 7, 17, 11, 10, 23, 5, 26, 24, 9, 16, 15, 21, 6, 12, 19], [0, 1, 2, 3, 6, 4, 7, 5, 25, 24, 22, 23, 19, 18, 16, 17, 11, 10, 8, 9, 26, 20, 15, 14, 12, 13, 27, 21], [0, 1, 3, 2, 13, 25, 18, 8, 5, 26, 23, 10, 21, 6, 15, 16, 17, 11, 7, 20, 9, 19, 14, 22, 27, 4, 24, 12]]
  zw := [true, false, true, false, true, true, false, false, true]
  zl := [0, 2, 3, 1, 15, 22, 17, 10, 21, 4, 12, 18, 7, 26, 25, 9, 13, 24, 27, 5, 14, 23, 19, 8, 6, 20, 16, 11]
  zt := [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 2, 3, 1, 15, 22, 17, 10, 21, 4, 12, 18, 7, 26, 25, 9, 13, 24, 27, 5, 14, 23, 19, 8, 6, 20, 16, 11], [0, 3, 1, 2, 9, 19, 24, 12, 23, 15, 7, 27, 10, 16, 20, 4, 26, 6, 11, 22, 25, 8, 5, 21, 17, 14, 13, 18]]
  cert := [[[(0, 0, 0), (21, 1, 0), (21, 2, 0), (21, 3, 0), (21, 4, 0), (21, 5, 0), (21, 6, 0), (21, 7, 0), (21, 8, 0), (21, 9, 0), (21, 10, 0), (21, 11, 0), (21, 12, 0), (21, 13, 0), (21, 14, 0), (21, 15, 0), (21, 16, 0), (21, 17, 0), (21, 18, 0), (21, 19, 0), (21, 20, 0), (21, 21, 0), (21, 22, 0), (21, 23, 0), (21, 24, 0), (21, 25, 0), (21, 26, 0), (21, 27, 0)],
      [(0, 0, 0), (16, 1, 0), (16, 2, 0), (16, 3, 0), (16, 4, 0), (16, 5, 0), (16, 6, 0), (16, 7, 0), (16, 8, 0), (16, 9, 0), (16, 10, 0), (16, 11, 0), (16, 12, 0), (16, 13, 0), (16, 14, 0), (16, 15, 0), (16, 16, 0), (16, 17, 0), (16, 18, 0), (16, 19, 0), (16, 20, 0), (16, 21, 0), (16, 22, 0), (16, 23, 0), (16, 24, 0), (16, 25, 0), (16, 26, 0), (16, 27, 0)],
      [(0, 0, 0), (6, 1, 0), (6, 2, 0), (6, 3, 0), (6, 4, 0), (6, 5, 0), (6, 6, 0), (6, 7, 0), (6, 8, 0), (6, 9, 0), (6, 10, 0), (6, 11, 0), (6, 12, 0), (6, 13, 0), (6, 14, 0), (6, 15, 0), (6, 16, 0), (6, 17, 0), (6, 18, 0), (6, 19, 0), (6, 20, 0), (6, 21, 0), (6, 22, 0), (6, 23, 0), (6, 24, 0), (6, 25, 0), (6, 26, 0), (6, 27, 0)],
      [(0, 0, 0), (15, 16, 5), (15, 13, 3), (15, 26, 3), (15, 14, 4), (15, 18, 1), (15, 10, 1), (15, 24, 2), (15, 8, 4), (15, 20, 0), (15, 6, 7), (15, 19, 3), (15, 17, 0), (15, 2, 5), (15, 4, 4), (15, 25, 5), (15, 1, 3), (15, 12, 0), (15, 5, 7), (15, 11, 5), (15, 9, 0), (15, 21, 4), (15, 27, 0), (15, 23, 4), (15, 7, 6), (15, 15, 3), (15, 3, 5), (15, 22, 0)],
      [(0, 0, 0), (14, 13, 2), (14, 16, 4), (14, 26, 6), (14, 21, 1), (14, 22, 1), (14, 9, 4), (14, 3, 3), (14, 12, 3), (14, 23, 6), (14, 2, 5), (14, 20, 1), (14, 1, 7), (14, 27, 3), (14, 17, 6), (14, 8, 1), (14, 11, 6), (14, 15, 5), (14, 25, 4), (14, 19, 7), (14, 24, 2), (14, 10, 6), (14, 5, 5), (14, 7, 1), (14, 4, 7), (14, 6, 5), (14, 18, 3), (14, 14, 5)],
      [(0, 0, 0), (0, 9, 0), (0, 4, 3), (0, 15, 1), (0, 21, 4), (0, 1, 1), (0, 10, 7), (0, 25, 6), (0, 19, 5), (0, 8, 0), (0, 20, 6), (0, 6, 3), (0, 14, 7), (0, 16, 0), (0, 11, 5), (0, 23, 5), (0, 26, 3), (0, 12, 6), (0, 17, 0), (0, 3, 6), (0, 27, 7), (0, 5, 4), (0, 2, 3), (0, 22, 0), (0, 7, 4), (0, 18, 5), (0, 13, 3), (0, 24, 0)],
      [(0, 0, 0), (25, 26, 0), (25, 16, 3), (25, 13, 6), (25, 11, 1), (25, 17, 1), (25, 20, 7), (25, 7, 6), (25, 19, 1), (25, 27, 7), (25, 10, 6), (25, 3, 1), (25, 12, 6), (25, 4, 0), (25, 21, 0), (25, 18, 2), (25, 9, 3), (25, 14, 7), (25, 1, 0), (25, 6, 0), (25, 8, 0), (25, 5, 0), (25, 24, 0), (25, 22, 4), (25, 25, 4), (25, 23, 0), (25, 15, 6), (25, 2, 3)],
      [(0, 0, 0), (20, 14, 1), (20, 25, 3), (20, 20, 3), (20, 17, 3), (20, 23, 0), (20, 9, 1), (20, 13, 0), (20, 22, 3), (20, 6, 7), (20, 26, 0), (20, 11, 4), (20, 16, 5), (20, 7, 0), (20, 1, 7), (20, 24, 7), (20, 12, 3), (20, 4, 5), (20, 18, 4), (20, 21, 4), (20, 3, 5), (20, 19, 4), (20, 8, 5), (20, 5, 0), (20, 15, 1), (20, 2, 5), (20, 10, 0), (20, 27, 4)],
      [(0, 0, 0), (24, 1, 0), (24, 2, 0), (24, 3, 0), (24, 4, 0), (24, 5, 0), (24, 6, 0), (24, 7, 0), (24, 8, 0), (24, 9, 0), (24, 10, 0), (24, 11, 0), (24, 12, 0), (24, 13, 0), (24, 14, 0), (24, 15, 0), (24, 16, 0), (24, 17, 0), (24, 18, 0), (24, 19, 0), (24, 20, 0), (24, 21, 0), (24, 22, 0), (24, 23, 0), (24, 24, 0), (24, 25, 0), (24, 26, 0), (24, 27, 0)],
      [(0, 0, 0), (5, 1, 0), (5, 2, 0), (5, 3, 0), (5, 4, 0), (5, 5, 0), (5, 6, 0), (5, 7, 0), (5, 8, 0), (5, 9, 0), (5, 10, 0), (5, 11, 0), (5, 12, 0), (5, 13, 0), (5, 14, 0), (5, 15, 0), (5, 16, 0), (5, 17, 0), (5, 18, 0), (5, 19, 0), (5, 20, 0), (5, 21, 0), (5, 22, 0), (5, 23, 0), (5, 24, 0), (5, 25, 0), (5, 26, 0), (5, 27, 0)],
      [(0, 0, 0), (27, 1, 0), (27, 2, 0), (27, 3, 0), (27, 4, 0), (27, 5, 0), (27, 6, 0), (27, 7, 0), (27, 8, 0), (27, 9, 0), (27, 10, 0), (27, 11, 0), (27, 12, 0), (27, 13, 0), (27, 14, 0), (27, 15, 0), (27, 16, 0), (27, 17, 0), (27, 18, 0), (27, 19, 0), (27, 20, 0), (27, 21, 0), (27, 22, 0), (27, 23, 0), (27, 24, 0), (27, 25, 0), (27, 26, 0), (27, 27, 0)],
      [(0, 0, 0), (13, 18, 2), (13, 27, 7), (13, 11, 1), (13, 21, 6), (13, 7, 2), (13, 13, 6), (13, 19, 4), (13, 15, 2), (13, 8, 2), (13, 5, 7), (13, 2, 0), (13, 22, 7), (13, 24, 6), (13, 25, 2), (13, 23, 7), (13, 17, 7), (13, 26, 2), (13, 3, 1), (13, 12, 5), (13, 14, 7), (13, 9, 3), (13, 10, 7), (13, 4, 4), (13, 16, 0), (13, 20, 3), (13, 6, 3), (13, 1, 5)],
      [(0, 0, 0), (26, 18, 0), (26, 27, 5), (26, 11, 7), (26, 13, 0), (26, 21, 0), (26, 19, 0), (26, 7, 2), (26, 20, 0), (26, 16, 5), (26, 10, 2), (26, 4, 7), (26, 12, 2), (26, 3, 2), (26, 17, 1), (26, 26, 2), (26, 2, 5), (26, 5, 7), (26, 15, 6), (26, 8, 7), (26, 6, 1), (26, 14, 0), (26, 23, 4), (26, 25, 0), (26, 22, 0), (26, 24, 4), (26, 1, 0), (26, 9, 1)],
      [(0, 0, 0), (12, 1, 0), (12, 2, 0), (12, 3, 0), (12, 4, 0), (12, 5, 0), (12, 6, 0), (12, 7, 0), (12, 8, 0), (12, 9, 0), (12, 10, 0), (12, 11, 0), (12, 12, 0), (12, 13, 0), (12, 14, 0), (12, 15, 0), (12, 16, 0), (12, 17, 0), (12, 18, 0), (12, 19, 0), (12, 20, 0), (12, 21, 0), (12, 22, 0), (12, 23, 0), (12, 24, 0), (12, 25, 0), (12, 26, 0), (12, 27, 0)],
      [(0, 0, 0), (3, 1, 0), (3, 2, 0), (3, 3, 0), (3, 4, 0), (3, 5, 0), (3, 6, 0), (3, 7, 0), (3, 8, 0), (3, 9, 0), (3, 10, 0), (3, 11, 0), (3, 12, 0), (3, 13, 0), (3, 14, 0), (3, 15, 0), (3, 16, 0), (3, 17, 0), (3, 18, 0), (3, 19, 0), (3, 20, 0), (3, 21, 0), (3, 22, 0), (3, 23, 0), (3, 24, 0), (3, 25, 0), (3, 26, 0), (3, 27, 0)],
      [(0, 0, 0), (17, 27, 1), (17, 11, 6), (17, 18, 5), (17, 26, 7), (17, 23, 6), (17, 5, 2), (17, 10, 1), (17, 14, 3), (17, 13, 7), (17, 12, 4), (17, 15, 4), (17, 7, 1), (17, 1, 7), (17, 24, 2), (17, 16, 1), (17, 3, 4), (17, 22, 1), (17, 9, 2), (17, 21, 2), (17, 17, 4), (17, 25, 6), (17, 8, 3), (17, 20, 7), (17, 19, 4), (17, 6, 0), (17, 2, 4), (17, 4, 0)],
      [(0, 0, 0), (4, 13, 5), (4, 26, 0), (4, 16, 0), (4, 12, 5), (4, 25, 4), (4, 6, 2), (4, 27, 2), (4, 9, 4), (4, 10, 2), (4, 11, 4), (4, 8, 6), (4, 18, 0), (4, 22, 2), (4, 2, 1), (4, 7, 7), (4, 5, 2), (4, 17, 2), (4, 21, 3), (4, 14, 0), (4, 1, 0), (4, 4, 0), (4, 20, 1), (4, 15, 7), (4, 24, 2), (4, 3, 2), (4, 19, 7), (4, 23, 0)],
      [(0, 0, 0), (1, 9, 7), (1, 15, 7), (1, 4, 3), (1, 16, 5), (1, 18, 6), (1, 17, 4), (1, 19, 1), (1, 1, 5), (1, 13, 6), (1, 22, 6), (1, 20, 3), (1, 5, 2), (1, 10, 4), (1, 23, 1), (1, 26, 1), (1, 12, 0), (1, 6, 6), (1, 25, 6), (1, 27, 1), (1, 8, 3), (1, 3, 5), (1, 11, 6), (1, 2, 0), (1, 24, 1), (1, 21, 5), (1, 7, 6), (1, 14, 7)],
      [(0, 0, 0), (19, 1, 0), (19, 2, 0), (19, 3, 0), (19, 4, 0), (19, 5, 0), (19, 6, 0), (19, 7, 0), (19, 8, 0), (19, 9, 0), (19, 10, 0), (19, 11, 0), (19, 12, 0), (19, 13, 0), (19, 14, 0), (19, 15, 0), (19, 16, 0), (19, 17, 0), (19, 18, 0), (19, 19, 0), (19, 20, 0), (19, 21, 0), (19, 22, 0), (19, 23, 0), (19, 24, 0), (19, 25, 0), (19, 26, 0), (19, 27, 0)],
      [(0, 0, 0), (23, 20, 0), (23, 14, 7), (23, 25, 6), (23, 21, 0), (23, 16, 6), (23, 6, 6), (23, 15, 1), (23, 11, 2), (23, 8, 4), (23, 9, 6), (23, 10, 4), (23, 4, 3), (23, 1, 3), (23, 19, 0), (23, 23, 1), (23, 3, 0), (23, 17, 6), (23, 12, 0), (23, 26, 1), (23, 22, 7), (23, 18, 5), (23, 13, 6), (23, 27, 0), (23, 24, 6), (23, 5, 4), (23, 2, 0), (23, 7, 6)],
      [(0, 0, 0), (22, 1, 0), (22, 2, 0), (22, 3, 0), (22, 4, 0), (22, 5, 0), (22, 6, 0), (22, 7, 0), (22, 8, 0), (22, 9, 0), (22, 10, 0), (22, 11, 0), (22, 12, 0), (22, 13, 0), (22, 14, 0), (22, 15, 0), (22, 16, 0), (22, 17, 0), (22, 18, 0), (22, 19, 0), (22, 20, 0), (22, 21, 0), (22, 22, 0), (22, 23, 0), (22, 24, 0), (22, 25, 0), (22, 26, 0), (22, 27, 0)],
      [(0, 0, 0), (2, 1, 0), (2, 2, 0), (2, 3, 0), (2, 4, 0), (2, 5, 0), (2, 6, 0), (2, 7, 0), (2, 8, 0), (2, 9, 0), (2, 10, 0), (2, 11, 0), (2, 12, 0), (2, 13, 0), (2, 14, 0), (2, 15, 0), (2, 16, 0), (2, 17, 0), (2, 18, 0), (2, 19, 0), (2, 20, 0), (2, 21, 0), (2, 22, 0), (2, 23, 0), (2, 24, 0), (2, 25, 0), (2, 26, 0), (2, 27, 0)],
      [(0, 0, 0), (8, 13, 5), (8, 26, 0), (8, 16, 0), (8, 12, 5), (8, 25, 4), (8, 6, 2), (8, 27, 2), (8, 9, 4), (8, 10, 2), (8, 11, 4), (8, 8, 6), (8, 18, 0), (8, 22, 2), (8, 2, 1), (8, 7, 7), (8, 5, 2), (8, 17, 2), (8, 21, 3), (8, 14, 0), (8, 1, 0), (8, 4, 0), (8, 20, 1), (8, 15, 7), (8, 24, 2), (8, 3, 2), (8, 19, 7), (8, 23, 0)],
      [(0, 0, 0), (11, 23, 1), (11, 8, 4), (11, 21, 0), (11, 19, 6), (11, 15, 5), (11, 25, 6), (11, 11, 5), (11, 2, 4), (11, 22, 1), (11, 18, 4), (11, 7, 3), (11, 27, 3), (11, 13, 4), (11, 24, 4), (11, 5, 3), (11, 16, 4), (11, 20, 2), (11, 10, 4), (11, 4, 2), (11, 17, 6), (11, 3, 0), (11, 9, 7), (11, 1, 7), (11, 14, 4), (11, 6, 2), (11, 26, 4), (11, 12, 5)],
      [(0, 0, 0), (10, 3, 5), (10, 1, 6), (10, 2, 3), (10, 19, 4), (10, 12, 1), (10, 9, 7), (10, 24, 0), (10, 11, 6), (10, 22, 7), (10, 6, 5), (10, 26, 4), (10, 17, 6), (10, 14, 4), (10, 21, 4), (10, 5, 1), (10, 20, 3), (10, 4, 3), (10, 16, 5), (10, 10, 1), (10, 8, 4), (10, 18, 1), (10, 7, 6), (10, 27, 4), (10, 15, 7), (10, 23, 4), (10, 25, 3), (10, 13, 6)],
      [(0, 0, 0), (9, 25, 3), (9, 20, 6), (9, 14, 2), (9, 26, 5), (9, 4, 4), (9, 8, 3), (9, 24, 6), (9, 10, 2), (9, 13, 5), (9, 6, 3), (9, 2, 4), (9, 17, 4), (9, 19, 4), (9, 18, 1), (9, 16, 7), (9, 22, 2), (9, 21, 3), (9, 3, 5), (9, 9, 7), (9, 11, 6), (9, 12, 1), (9, 15, 7), (9, 7, 2), (9, 23, 0), (9, 27, 4), (9, 5, 7), (9, 1, 1)],
      [(0, 0, 0), (18, 1, 0), (18, 2, 0), (18, 3, 0), (18, 4, 0), (18, 5, 0), (18, 6, 0), (18, 7, 0), (18, 8, 0), (18, 9, 0), (18, 10, 0), (18, 11, 0), (18, 12, 0), (18, 13, 0), (18, 14, 0), (18, 15, 0), (18, 16, 0), (18, 17, 0), (18, 18, 0), (18, 19, 0), (18, 20, 0), (18, 21, 0), (18, 22, 0), (18, 23, 0), (18, 24, 0), (18, 25, 0), (18, 26, 0), (18, 27, 0)],
      [(0, 0, 0), (7, 1, 0), (7, 2, 0), (7, 3, 0), (7, 4, 0), (7, 5, 0), (7, 6, 0), (7, 7, 0), (7, 8, 0), (7, 9, 0), (7, 10, 0), (7, 11, 0), (7, 12, 0), (7, 13, 0), (7, 14, 0), (7, 15, 0), (7, 16, 0), (7, 17, 0), (7, 18, 0), (7, 19, 0), (7, 20, 0), (7, 21, 0), (7, 22, 0), (7, 23, 0), (7, 24, 0), (7, 25, 0), (7, 26, 0), (7, 27, 0)]],
    [[(0, 0, 0), (10, 1, 0), (10, 2, 0), (10, 3, 0), (10, 4, 0), (10, 5, 0), (10, 6, 0), (10, 7, 0), (10, 8, 0), (10, 9, 0), (10, 10, 0), (10, 11, 0), (10, 12, 0), (10, 13, 0), (10, 14, 0), (10, 15, 0), (10, 16, 0), (10, 17, 0), (10, 18, 0), (10, 19, 0), (10, 20, 0), (10, 21, 0), (10, 22, 0), (10, 23, 0), (10, 24, 0), (10, 25, 0), (10, 26, 0), (10, 27, 0)],
      [(0, 0, 0), (23, 1, 0), (23, 2, 0), (23, 3, 0), (23, 4, 0), (23, 5, 0), (23, 6, 0), (23, 7, 0), (23, 8, 0), (23, 9, 0), (23, 10, 0), (23, 11, 0), (23, 12, 0), (23, 13, 0), (23, 14, 0), (23, 15, 0), (23, 16, 0), (23, 17, 0), (23, 18, 0), (23, 19, 0), (23, 20, 0), (23, 21, 0), (23, 22, 0), (23, 23, 0), (23, 24, 0), (23, 25, 0), (23, 26, 0), (23, 27, 0)],
      [(0, 0, 0), (26, 1, 0), (26, 2, 0), (26, 3, 0), (26, 4, 0), (26, 5, 0), (26, 6, 0), (26, 7, 0), (26, 8, 0), (26, 9, 0), (26, 10, 0), (26, 11, 0), (26, 12, 0), (26, 13, 0), (26, 14, 0), (26, 15, 0), (26, 16, 0), (26, 17, 0), (26, 18, 0), (26, 19, 0), (26, 20, 0), (26, 21, 0), (26, 22, 0), (26, 23, 0), (26, 24, 0), (26, 25, 0), (26, 26, 0), (26, 27, 0)],
      [(0, 0, 0), (5, 14, 3), (5, 25, 5), (5, 20, 5), (5, 23, 6), (5, 13, 0), (5, 17, 1), (5, 9, 5), (5, 18, 0), (5, 21, 7), (5, 4, 5), (5, 12, 6), (5, 15, 0), (5, 2, 7), (5, 5, 2), (5, 8, 0), (5, 1, 5), (5, 24, 7), (5, 7, 7), (5, 16, 0), (5, 19, 3), (5, 27, 6), (5, 26, 5), (5, 11, 1), (5, 6, 2), (5, 22, 6), (5, 3, 7), (5, 10, 5)],
      [(0, 0, 0), (3, 11, 3), (3, 27, 6), (3, 18, 6), (3, 17, 2), (3, 25, 5), (3, 2, 6), (3, 4, 1), (3, 12, 7), (3, 24, 2), (3, 9, 3), (3, 19, 2), (3, 15, 5), (3, 16, 1), (3, 21, 5), (3, 6, 2), (3, 13, 5), (3, 1, 7), (3, 22, 0), (3, 20, 6), (3, 23, 6), (3, 10, 2), (3, 14, 5), (3, 7, 5), (3, 3, 1), (3, 8, 4), (3, 26, 3), (3, 5, 5)],
      [(0, 0, 0), (14, 1, 0), (14, 2, 0), (14, 3, 0), (14, 4, 0), (14, 5, 0), (14, 6, 0), (14, 7, 0), (14, 8, 0), (14, 9, 0), (14, 10, 0), (14, 11, 0), (14, 12, 0), (14, 13, 0), (14, 14, 0), (14, 15, 0), (14, 16, 0), (14, 17, 0), (14, 18, 0), (14, 19, 0), (14, 20, 0), (14, 21, 0), (14, 22, 0), (14, 23, 0), (14, 24, 0), (14, 25, 0), (14, 26, 0), (14, 27, 0)],
      [(0, 0, 0), (7, 5, 7), (7, 22, 5), (7, 19, 2), (7, 2, 5), (7, 21, 4), (7, 11, 5), (7, 24, 4), (7, 9, 0), (7, 1, 0), (7, 6, 1), (7, 14, 3), (7, 17, 2), (7, 26, 5), (7, 12, 1), (7, 3, 7), (7, 13, 0), (7, 18, 0), (7, 25, 3), (7, 8, 3), (7, 10, 2), (7, 4, 4), (7, 23, 0), (7, 15, 3), (7, 27, 0), (7, 7, 2), (7, 16, 5), (7, 20, 1)],
      [(0, 0, 0), (8, 1, 0), (8, 2, 0), (8, 3, 0), (8, 4, 0), (8, 5, 0), (8, 6, 0), (8, 7, 0), (8, 8, 0), (8, 9, 0), (8, 10, 0), (8, 11, 0), (8, 12, 0), (8, 13, 0), (8, 14, 0), (8, 15, 0), (8, 16, 0), (8, 17, 0), (8, 18, 0), (8, 19, 0), (8, 20, 0), (8, 21, 0), (8, 22, 0), (8, 23, 0), (8, 24, 0), (8, 25, 0), (8, 26, 0), (8, 27, 0)],
      [(0, 0, 0), (2, 3, 5), (2, 1, 6), (2, 2, 3), (2, 19, 4), (2, 12, 1), (2, 9, 7), (2, 24, 0), (2, 11, 6), (2, 22, 7), (2, 6, 5), (2, 26, 4), (2, 17, 6), (2, 14, 4), (2, 21, 4), (2, 5, 1), (2, 20, 3), (2, 4, 3), (2, 16, 5), (2, 10, 1), (2, 8, 4), (2, 18, 1), (2, 7, 6), (2, 27, 4), (2, 15, 7), (2, 23, 4), (2, 25, 3), (2, 13, 6)],
      [(0, 0, 0), (27, 9, 1), (27, 15, 1), (27, 4, 5), (27, 18, 4), (27, 19, 1), (27, 16, 3), (27, 17, 0), (27, 25, 2), (27, 27, 4), (27, 6, 6), (27, 12, 3), (27, 24, 0), (27, 21, 7), (27, 2, 2), (27, 11, 1), (27, 23, 7), (27, 26, 1), (27, 10, 3), (27, 5, 5), (27, 3, 4), (27, 14, 1), (27, 22, 3), (27, 20, 0), (27, 13, 1), (27, 1, 0), (27, 8, 5), (27, 7, 3)],
      [(0, 0, 0), (9, 1, 0), (9, 2, 0), (9, 3, 0), (9, 4, 0), (9, 5, 0), (9, 6, 0), (9, 7, 0), (9, 8, 0), (9, 9, 0), (9, 10, 0), (9, 11, 0), (9, 12, 0), (9, 13, 0), (9, 14, 0), (9, 15, 0), (9, 16, 0), (9, 17, 0), (9, 18, 0), (9, 19, 0), (9, 20, 0), (9, 21, 0), (9, 22, 0), (9, 23, 0), (9, 24, 0), (9, 25, 0), (9, 26, 0), (9, 27, 0)],
      [(0, 0, 0), (16, 23, 0), (16, 21, 6), (16, 8, 4), (16, 13, 1), (16, 6, 3), (16, 10, 0), (16, 2, 0), (16, 15, 1), (16, 26, 7), (16, 1, 5), (16, 18, 1), (16, 3, 6), (16, 25, 3), (16, 5, 7), (16, 16, 2), (16, 20, 4), (16, 7, 6), (16, 11, 5), (16, 17, 0), (16, 22, 4), (16, 4, 1), (16, 24, 5), (16, 9, 4), (16, 12, 6), (16, 19, 7), (16, 14, 6), (16, 27, 3)],
      [(0, 0, 0), (11, 1, 0), (11, 2, 0), (11, 3, 0), (11, 4, 0), (11, 5, 0), (11, 6, 0), (11, 7, 0), (11, 8, 0), (11, 9, 0), (11, 10, 0), (11, 11, 0), (11, 12, 0), (11, 13, 0), (11, 14, 0), (11, 15, 0), (11, 16, 0), (11, 17, 0), (11, 18, 0), (11, 19, 0), (11, 20, 0), (11, 21, 0), (11, 22, 0), (11, 23, 0), (11, 24, 0), (11, 25, 0), (11, 26, 0), (11, 27, 0)],
      [(0, 0, 0), (25, 1, 0), (25, 2, 0), (25, 3, 0), (25, 4, 0), (25, 5, 0), (25, 6, 0), (25, 7, 0), (25, 8, 0), (25, 9, 0), (25, 10, 0), (25, 11, 0), (25, 12, 0), (25, 13, 0), (25, 14, 0), (25, 15, 0), (25, 16, 0), (25, 17, 0), (25, 18, 0), (25, 19, 0), (25, 20, 0), (25, 21, 0), (25, 22, 0), (25, 23, 0), (25, 24, 0), (25, 25, 0), (25, 26, 0), (25, 27, 0)],
      [(0, 0, 0), (15, 1, 0), (15, 2, 0), (15, 3, 0), (15, 4, 0), (15, 5, 0), (15, 6, 0), (15, 7, 0), (15, 8, 0), (15, 9, 0), (15, 10, 0), (15, 11, 0), (15, 12, 0), (15, 13, 0), (15, 14, 0), (15, 15, 0), (15, 16, 0), (15, 17, 0), (15, 18, 0), (15, 19, 0), (15, 20, 0), (15, 21, 0), (15, 22, 0), (15, 23, 0), (15, 24, 0), (15, 25, 0), (15, 26, 0), (15, 27, 0)],
      [(0, 0, 0), (19, 14, 0), (19, 20, 1), (19, 25, 3), (19, 7, 5), (19, 2, 6), (19, 18, 0), (19, 22, 7), (19, 23, 4), (19, 10, 3), (19, 5, 6), (19, 26, 5), (19, 19, 2), (19, 9, 6), (19, 24, 3), (19, 12, 1), (19, 4, 7), (19, 11, 7), (19, 13, 0), (19, 3, 7), (19, 6, 2), (19, 21, 3), (19, 1, 0), (19, 8, 2), (19, 27, 5), (19, 17, 4), (19, 15, 3), (19, 16, 5)],
      [(0, 0, 0), (21, 24, 0), (21, 17, 3), (21, 6, 1), (21, 9, 4), (21, 10, 0), (21, 8, 6), (21, 11, 4), (21, 22, 2), (21, 4, 2), (21, 27, 4), (21, 14, 0), (21, 18, 1), (21, 1, 0), (21, 26, 0), (21, 15, 3), (21, 2, 6), (21, 23, 4), (21, 20, 7), (21, 12, 4), (21, 16, 2), (21, 5, 5), (21, 7, 7), (21, 19, 5), (21, 21, 5), (21, 13, 3), (21, 3, 4), (21, 25, 7)],
      [(0, 0, 0), (12, 4, 7), (12, 15, 0), (12, 9, 5), (12, 23, 2), (12, 2, 5), (12, 12, 1), (12, 20, 5), (12, 5, 7), (12, 21, 3), (12, 14, 1), (12, 17, 6), (12, 25, 5), (12, 13, 2), (12, 18, 3), (12, 8, 4), (12, 16, 2), (12, 7, 5), (12, 24, 1), (12, 1, 3), (12, 11, 0), (12, 22, 6), (12, 3, 2), (12, 19, 4), (12, 10, 3), (12, 27, 6), (12, 26, 2), (12, 6, 4)],
      [(0, 0, 0), (4, 1, 0), (4, 2, 0), (4, 3, 0), (4, 4, 0), (4, 5, 0), (4, 6, 0), (4, 7, 0), (4, 8, 0), (4, 9, 0), (4, 10, 0), (4, 11, 0), (4, 12, 0), (4, 13, 0), (4, 14, 0), (4, 15, 0), (4, 16, 0), (4, 17, 0), (4, 18, 0), (4, 19, 0), (4, 20, 0), (4, 21, 0), (4, 22, 0), (4, 23, 0), (4, 24, 0), (4, 25, 0), (4, 26, 0), (4, 27, 0)],
      [(0, 0, 0), (18, 5, 5), (18, 22, 3), (18, 19, 0), (18, 11, 7), (18, 2, 7), (18, 24, 0), (18, 21, 4), (18, 7, 7), (18, 27, 5), (18, 23, 3), (18, 15, 6), (18, 8, 0), (18, 25, 4), (18, 13, 2), (18, 18, 0), (18, 14, 0), (18, 6, 1), (18, 9, 4), (18, 1, 5), (18, 16, 3), (18, 10, 3), (18, 3, 4), (18, 12, 7), (18, 17, 3), (18, 26, 3), (18, 20, 4), (18, 4, 2)],
      [(0, 0, 0), (22, 7, 5), (22, 10, 0), (22, 12, 3), (22, 16, 2), (22, 2, 1), (22, 9, 3), (22, 27, 6), (22, 6, 3), (22, 26, 2), (22, 11, 0), (22, 22, 1), (22, 18, 4), (22, 8, 7), (22, 25, 4), (22, 13, 7), (22, 23, 2), (22, 4, 7), (22, 19, 7), (22, 1, 7), (22, 14, 1), (22, 17, 3), (22, 3, 6), (22, 24, 6), (22, 15, 3), (22, 20, 5), (22, 21, 3), (22, 5, 0)],
      [(0, 0, 0), (13, 1, 0), (13, 2, 0), (13, 3, 0), (13, 4, 0), (13, 5, 0), (13, 6, 0), (13, 7, 0), (13, 8, 0), (13, 9, 0), (13, 10, 0), (13, 11, 0), (13, 12, 0), (13, 13, 0), (13, 14, 0), (13, 15, 0), (13, 16, 0), (13, 17, 0), (13, 18, 0), (13, 19, 0), (13, 20, 0), (13, 21, 0), (13, 22, 0), (13, 23, 0), (13, 24, 0), (13, 25, 0), (13, 26, 0), (13, 27, 0)],
      [(0, 0, 0), (24, 13, 1), (24, 26, 4), (24, 16, 4), (24, 27, 0), (24, 6, 6), (24, 25, 0), (24, 12, 7), (24, 22, 5), (24, 18, 6), (24, 7, 7), (24, 2, 2), (24, 10, 4), (24, 9, 1), (24, 8, 5), (24, 11, 4), (24, 15, 7), (24, 20, 4), (24, 3, 3), (24, 24, 4), (24, 23, 1), (24, 19, 6), (24, 17, 7), (24, 5, 2), (24, 14, 6), (24, 21, 2), (24, 4, 1), (24, 1, 7)],
      [(0, 0, 0), (6, 4, 5), (6, 15, 6), (6, 9, 3), (6, 12, 3), (6, 23, 4), (6, 20, 1), (6, 2, 5), (6, 27, 3), (6, 10, 0), (6, 3, 5), (6, 19, 7), (6, 1, 0), (6, 24, 2), (6, 16, 4), (6, 7, 5), (6, 17, 3), (6, 14, 1), (6, 5, 3), (6, 21, 0), (6, 26, 0), (6, 11, 1), (6, 8, 1), (6, 18, 1), (6, 25, 6), (6, 13, 0), (6, 6, 7), (6, 22, 4)],
      [(0, 0, 0), (0, 27, 0), (0, 18, 3), (0, 11, 6), (0, 1, 4), (0, 6, 1), (0, 9, 6), (0, 14, 7), (0, 23, 2), (0, 2, 7), (0, 20, 5), (0, 12, 1), (0, 25, 4), (0, 5, 7), (0, 16, 5), (0, 3, 2), (0, 22, 3), (0, 15, 7), (0, 10, 1), (0, 17, 6), (0, 13, 2), (0, 21, 1), (0, 24, 3), (0, 8, 0), (0, 4, 1), (0, 26, 0), (0, 19, 6), (0, 7, 1)],
      [(0, 0, 0), (17, 1, 0), (17, 2, 0), (17, 3, 0), (17, 4, 0), (17, 5, 0), (17, 6, 0), (17, 7, 0), (17, 8, 0), (17, 9, 0), (17, 10, 0), (17, 11, 0), (17, 12, 0), (17, 13, 0), (17, 14, 0), (17, 15, 0), (17, 16, 0), (17, 17, 0), (17, 18, 0), (17, 19, 0), (17, 20, 0), (17, 21, 0), (17, 22, 0), (17, 23, 0), (17, 24, 0), (17, 25, 0), (17, 26, 0), (17, 27, 0)],
      [(0, 0, 0), (1, 1, 0), (1, 2, 0), (1, 3, 0), (1, 4, 0), (1, 5, 0), (1, 6, 0), (1, 7, 0), (1, 8, 0), (1, 9, 0), (1, 10, 0), (1, 11, 0), (1, 12, 0), (1, 13, 0), (1, 14, 0), (1, 15, 0), (1, 16, 0), (1, 17, 0), (1, 18, 0), (1, 19, 0), (1, 20, 0), (1, 21, 0), (1, 22, 0), (1, 23, 0), (1, 24, 0), (1, 25, 0), (1, 26, 0), (1, 27, 0)],
      [(0, 0, 0), (20, 1, 0), (20, 2, 0), (20, 3, 0), (20, 4, 0), (20, 5, 0), (20, 6, 0), (20, 7, 0), (20, 8, 0), (20, 9, 0), (20, 10, 0), (20, 11, 0), (20, 12, 0), (20, 13, 0), (20, 14, 0), (20, 15, 0), (20, 16, 0), (20, 17, 0), (20, 18, 0), (20, 19, 0), (20, 20, 0), (20, 21, 0), (20, 22, 0), (20, 23, 0), (20, 24, 0), (20, 25, 0), (20, 26, 0), (20, 27, 0)]]]
  vz := [0, 1, 1, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 2, 1, 2, 1, 1, 2, 1, 2, 2, 2, 2, 2, 1, 2]
  ga := [(9, 2), (1, 2), (0, 2)]
  gb := [(22, 2), (4, 1), (0, 1)]

set_option maxHeartbeats 20000000 in
theorem okL_hA : chkP Ld.n Ld.la Ld.lai = true := by decide +kernel

set_option maxHeartbeats 20000000 in
theorem okL_hB : chkP Ld.n Ld.lb Ld.lbi = true := by decide +kernel

set_option maxHeartbeats 20000000 in
theorem okL_hU : Ld.chkU = true := by decide +kernel

set_option maxHeartbeats 20000000 in
theorem okL_hV : Ld.chkV = true := by decide +kernel

set_option maxHeartbeats 20000000 in
theorem okL_hC : Ld.chkC = true := by decide +kernel

set_option maxHeartbeats 20000000 in
theorem okL_hZ : Ld.chkZ = true := by decide +kernel

set_option maxHeartbeats 20000000 in
theorem okL_hLa : ∀ x < Ld.n, Ld.chkLx Ld.la (nthD [] Ld.cert 0) x = true := by decide +kernel

set_option maxHeartbeats 20000000 in
theorem okL_hLb : ∀ x < Ld.n, Ld.chkLx Ld.lb (nthD [] Ld.cert 1) x = true := by decide +kernel

set_option maxHeartbeats 20000000 in
theorem okL_hGa : Ld.chkG Ld.la Ld.ga = true := by decide +kernel

set_option maxHeartbeats 20000000 in
theorem okL_hGb : Ld.chkG Ld.lb Ld.gb = true := by decide +kernel

theorem okL : Ld.Ok where
  ho := by decide
  he := by decide
  hp := by decide
  hoe := by decide
  hm := by decide
  hA := okL_hA
  hB := okL_hB
  hU := okL_hU
  hV := okL_hV
  hC := okL_hC
  hZ := okL_hZ
  hLa := okL_hLa
  hLb := okL_hLb
  hGa := okL_hGa
  hGb := okL_hGb

set_option maxHeartbeats 20000000 in
theorem okP_hA : chkP Pd.n Pd.la Pd.lai = true := by decide +kernel

set_option maxHeartbeats 20000000 in
theorem okP_hB : chkP Pd.n Pd.lb Pd.lbi = true := by decide +kernel

set_option maxHeartbeats 20000000 in
theorem okP_hU : Pd.chkU = true := by decide +kernel

set_option maxHeartbeats 20000000 in
theorem okP_hV : Pd.chkV = true := by decide +kernel

set_option maxHeartbeats 20000000 in
theorem okP_hC : Pd.chkC = true := by decide +kernel

set_option maxHeartbeats 20000000 in
theorem okP_hZ : Pd.chkZ = true := by decide +kernel

set_option maxHeartbeats 20000000 in
theorem okP_hLa_0 :
    (List.range 4).all (fun i => Pd.chkLx Pd.la (nthD [] Pd.cert 0) (4 * 0 + i)) = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem okP_hLa_1 :
    (List.range 4).all (fun i => Pd.chkLx Pd.la (nthD [] Pd.cert 0) (4 * 1 + i)) = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem okP_hLa_2 :
    (List.range 4).all (fun i => Pd.chkLx Pd.la (nthD [] Pd.cert 0) (4 * 2 + i)) = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem okP_hLa_3 :
    (List.range 4).all (fun i => Pd.chkLx Pd.la (nthD [] Pd.cert 0) (4 * 3 + i)) = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem okP_hLa_4 :
    (List.range 4).all (fun i => Pd.chkLx Pd.la (nthD [] Pd.cert 0) (4 * 4 + i)) = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem okP_hLa_5 :
    (List.range 4).all (fun i => Pd.chkLx Pd.la (nthD [] Pd.cert 0) (4 * 5 + i)) = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem okP_hLa_6 :
    (List.range 4).all (fun i => Pd.chkLx Pd.la (nthD [] Pd.cert 0) (4 * 6 + i)) = true := by
  decide +kernel

theorem okP_hLa : ∀ x < Pd.n, Pd.chkLx Pd.la (nthD [] Pd.cert 0) x = true := by
  intro x hx
  have hx' : x < 28 := hx
  have hm : x % 4 < 4 := Nat.mod_lt _ (by norm_num)
  obtain ⟨q, hq⟩ : ∃ q, q = x / 4 := ⟨_, rfl⟩
  have hq4 : q < 7 := by omega
  rw [← Nat.div_add_mod x 4, ← hq]
  interval_cases q
  · exact of_all okP_hLa_0 hm
  · exact of_all okP_hLa_1 hm
  · exact of_all okP_hLa_2 hm
  · exact of_all okP_hLa_3 hm
  · exact of_all okP_hLa_4 hm
  · exact of_all okP_hLa_5 hm
  · exact of_all okP_hLa_6 hm

set_option maxHeartbeats 20000000 in
theorem okP_hLb_0 :
    (List.range 4).all (fun i => Pd.chkLx Pd.lb (nthD [] Pd.cert 1) (4 * 0 + i)) = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem okP_hLb_1 :
    (List.range 4).all (fun i => Pd.chkLx Pd.lb (nthD [] Pd.cert 1) (4 * 1 + i)) = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem okP_hLb_2 :
    (List.range 4).all (fun i => Pd.chkLx Pd.lb (nthD [] Pd.cert 1) (4 * 2 + i)) = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem okP_hLb_3 :
    (List.range 4).all (fun i => Pd.chkLx Pd.lb (nthD [] Pd.cert 1) (4 * 3 + i)) = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem okP_hLb_4 :
    (List.range 4).all (fun i => Pd.chkLx Pd.lb (nthD [] Pd.cert 1) (4 * 4 + i)) = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem okP_hLb_5 :
    (List.range 4).all (fun i => Pd.chkLx Pd.lb (nthD [] Pd.cert 1) (4 * 5 + i)) = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem okP_hLb_6 :
    (List.range 4).all (fun i => Pd.chkLx Pd.lb (nthD [] Pd.cert 1) (4 * 6 + i)) = true := by
  decide +kernel

theorem okP_hLb : ∀ x < Pd.n, Pd.chkLx Pd.lb (nthD [] Pd.cert 1) x = true := by
  intro x hx
  have hx' : x < 28 := hx
  have hm : x % 4 < 4 := Nat.mod_lt _ (by norm_num)
  obtain ⟨q, hq⟩ : ∃ q, q = x / 4 := ⟨_, rfl⟩
  have hq4 : q < 7 := by omega
  rw [← Nat.div_add_mod x 4, ← hq]
  interval_cases q
  · exact of_all okP_hLb_0 hm
  · exact of_all okP_hLb_1 hm
  · exact of_all okP_hLb_2 hm
  · exact of_all okP_hLb_3 hm
  · exact of_all okP_hLb_4 hm
  · exact of_all okP_hLb_5 hm
  · exact of_all okP_hLb_6 hm

set_option maxHeartbeats 20000000 in
theorem okP_hGa : Pd.chkG Pd.la Pd.ga = true := by decide +kernel

set_option maxHeartbeats 20000000 in
theorem okP_hGb : Pd.chkG Pd.lb Pd.gb = true := by decide +kernel

theorem okP : Pd.Ok where
  ho := by decide
  he := by decide
  hp := by decide
  hoe := by decide
  hm := by decide
  hA := okP_hA
  hB := okP_hB
  hU := okP_hU
  hV := okP_hV
  hC := okP_hC
  hZ := okP_hZ
  hLa := okP_hLa
  hLb := okP_hLb
  hGa := okP_hGa
  hGb := okP_hGb

theorem cardL : Nat.card (Gp (Dat.A okL) (Dat.B okL)) = 168 := by
  rw [OMA.G2Prim.card (Dat.certOf okL)]; rfl

theorem cardP : Nat.card (Gp (Dat.A okP) (Dat.B okP)) = 6048 := by
  rw [OMA.G2Prim.card (Dat.certOf okP)]; rfl

theorem counter (P L : Type) [Group P] [Finite P] [IsSimpleGroup P] [Group L] [Finite L]
    [IsSimpleGroup L] (hP : Nat.card P = 6048) (hL : Nat.card L = 168) :
    ¬ (type_of% @OMA.S_mo_485778.main) := by
  intro h
  classical
  letI tG : TopologicalSpace (P × L × Multiplicative ℤ) := ⊥
  haveI : DiscreteTopology (P × L × Multiplicative ℤ) := ⟨rfl⟩
  obtain ⟨p0, hp0⟩ := exists_ne (1 : P)
  obtain ⟨l0, hl0⟩ := exists_ne (1 : L)
  let f : ℤ → P × L × Multiplicative ℤ := fun k => (1, 1, Multiplicative.ofAdd k)
  have finj : Function.Injective f := fun k k' hk => by
    simpa [f] using congrArg (fun q => Multiplicative.toAdd q.2.2) hk
  have inf : ∀ S : Subgroup (P × L × Multiplicative ℤ), (∀ k, f k ∈ S) →
      ¬ (S : Set (P × L × Multiplicative ℤ)).Finite := by
    intro S hS
    exact Set.infinite_of_injective_forall_mem (s := (S : Set (P × L × Multiplicative ℤ))) finj hS
  let sl3 : Subgroup (P × L × Multiplicative ℤ) := (⊥ : Subgroup P).prod ⊤
  let K : Subgroup (P × L × Multiplicative ℤ) := (⊤ : Subgroup P).prod ((⊥ : Subgroup L).prod ⊤)
  have hsl3 : ∀ k, f k ∈ sl3 := fun k => by simp [sl3, f, Subgroup.mem_prod]
  have hK : ∀ k, f k ∈ K := fun k => by simp [K, f, Subgroup.mem_prod]
  have sl3_ne : sl3 ≠ ⊤ := by
    intro e
    have h1 : ((p0, 1, 1) : P × L × Multiplicative ℤ) ∈ sl3 := by rw [e]; exact mem_top _
    simp [sl3, Subgroup.mem_prod] at h1
    exact hp0 h1
  have K_ne : K ≠ ⊤ := by
    intro e
    have h1 : ((1, l0, 1) : P × L × Multiplicative ℤ) ∈ K := by rw [e]; exact mem_top _
    simp [K, Subgroup.mem_prod] at h1
    exact hl0 h1
  have top_inf : ¬ ((⊤ : Subgroup (P × L × Multiplicative ℤ)) : Set (P × L × Multiplicative ℤ)).Finite :=
    inf ⊤ (fun _ => mem_top _)
  let dim : Subgroup (P × L × Multiplicative ℤ) → ℕ := fun S =>
    if S = ⊤ then 14 else if (S : Set (P × L × Multiplicative ℤ)).Finite then 0 else 8
  let D : OMA.S_mo_485778.G2FiniteData (P × L × Multiplicative ℤ) P L :=
    { psuHom := MonoidHom.inl P (L × Multiplicative ℤ)
      psuHom_injective := fun x y hxy => congrArg Prod.fst hxy
      glHom := (MonoidHom.inr P (L × Multiplicative ℤ)).comp (MonoidHom.inl L (Multiplicative ℤ))
      glHom_injective := fun x y hxy => congrArg (fun q => q.2.1) hxy
      card_psu := hP
      card_gl := hL
      sl3 := sl3
      sl3_closed := isClosed_discrete _
      sl3_ne_top := sl3_ne
      gl_le_sl3 := by
        rintro _ ⟨g, rfl⟩
        simp [sl3, Subgroup.mem_prod]
      g22 := (MonoidHom.inl P (L × Multiplicative ℤ)).range
      psu_le_g22 := le_rfl
      g22_finite := by rw [MonoidHom.coe_range]; exact Set.finite_range _
      psu_not_le_sl3_conj := by
        intro g hle
        obtain ⟨s, hs, hs'⟩ := Subgroup.mem_map.1 (hle ⟨p0, rfl⟩)
        have h1 := congrArg Prod.fst hs'
        simp only [sl3, Subgroup.mem_prod, Subgroup.mem_bot] at hs
        simp [hs.1] at h1
        exact hp0 h1.symm
      dim := dim
      dim_top := by simp [dim]
      dim_mono := by
        intro S T hST
        by_cases hS : S = ⊤
        · have hT : T = ⊤ := top_le_iff.1 (hS ▸ hST)
          simp [dim, hS, hT]
        · by_cases hSf : (S : Set (P × L × Multiplicative ℤ)).Finite
          · simp [dim, hS, hSf]
          · have hTf : ¬ (T : Set (P × L × Multiplicative ℤ)).Finite := fun h => hSf (h.subset hST)
            by_cases hT : T = ⊤ <;> simp [dim, hS, hSf, hT, hTf]
      dim_finite := by
        intro S hS
        have hne : S ≠ ⊤ := by rintro rfl; exact top_inf hS
        simp [dim, hne, hS]
      dim_sl3 := by simp [dim, sl3_ne, inf sl3 hsl3] }
  have h1 := (h D).1 K (isClosed_discrete _) (by
    rintro _ ⟨x, rfl⟩
    simp [K, D, Subgroup.mem_prod]) K_ne
  simp [D, dim, K_ne, inf K hK] at h1

end OMA.G2Prim

open OMA.S_mo_485778 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_485778.main) := by
  haveI := OMA.G2Prim.simple (OMA.G2Prim.Dat.certOf OMA.G2Prim.okP)
  haveI := OMA.G2Prim.simple (OMA.G2Prim.Dat.certOf OMA.G2Prim.okL)
  exact OMA.G2Prim.counter _ _ OMA.G2Prim.cardP OMA.G2Prim.cardL
