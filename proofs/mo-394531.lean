import OMAStatements.S_mo_394531
open OMA.S_mo_394531
open scoped commutatorElement
noncomputable section

/- Proof outline.
For m < n a freely generated genus m surface word in the previous stage
forces all its inputs into that stage. In each new block choose a parity
character killing the inputs but nonzero on that block. This separates
the two traversals of a selected edge of the boundary word. The resulting
path integral reproduces endpoint differences on the old subgroup.
Subtract it from the endpoint difference on arbitrary paths. The resulting
cocycle vanishes on the old subgroup. By prescribing differences on free
orbits (forestK), it vanishes on each input. Testing the characteristic
function of the old subgroup proves descent.

Apply descent to the images of successive free bases to rule out an
isomorphism. For m = 1 it also prevents a noncommutator from becoming a
commutator. Two genus two words, detected by a Heisenberg quotient, then
give each handle commutator as their quotient. -/
theorem mapSurf {G H : Type} [Group G] [Group H] {m : ℕ} (f : G →* H)
    (x : Fin m × Bool → G) : f (surf x) = surf (fun i => f (x i)) := by
  simp [surf, map_list_prod, List.map_ofFn, Function.comp_def, map_commutatorElement]

instance curveFinite (n k : ℕ) : Finite (Curves n k) := by
  induction k with
  | zero => rw [Curves]; infer_instance
  | succ k ih => rw [Curves]; infer_instance

theorem growing {G : Type} [Group G] {n : ℕ} (A : Grope n G) :
    Monotone (fun k => (A.inc k).range) := by
  apply monotone_nat_of_le_succ
  rintro k _ ⟨w,rfl⟩
  exact ⟨step n w, A.glue k w⟩

theorem common {G ι : Type} [Group G] [Finite ι] {n : ℕ} (A : Grope n G)
    (x : ι → G) : ∃ k, ∀ i, x i ∈ (A.inc k).range := by
  choose k hk using fun i => A.cover (x i)
  obtain ⟨b,hb⟩ := (Set.finite_range k).bddAbove
  exact ⟨b, fun i => growing A (hb (Set.mem_range_self i)) (hk i)⟩
namespace Edge
abbrev B := Multiplicative (ZMod 2)
variable {G : Type} [Group G]

structure Path (p : G →* B) where
  g : G
  d : B → (G → ℤ) → ℤ

def sh (a : G) (f : G → ℤ) : G → ℤ := fun t => f (a*t)
@[simp] lemma shift (a b : G) (f : G → ℤ) : sh a (sh b f) = sh (b*a) f := by
  funext t; simp [sh, mul_assoc]
@[simp] lemma sh1 (f : G → ℤ) : sh 1 f = f := by funext t; simp [sh]

variable {p : G →* B}
lemma path_ext {a b : Path p} (hg : a.g = b.g)
    (hd : ∀ c f, a.d c f = b.d c f) : a = b := by
  cases a; cases b; congr; exact funext fun c => funext (hd c)

instance (p : G →* B) : Group (Path p) where
  one := ⟨1,fun _ _ => 0⟩
  mul a b := ⟨a.g*b.g, fun c f => a.d c f + b.d (c*p a.g) (sh a.g f)⟩
  inv a := ⟨a.g⁻¹, fun c f => -a.d (c*p a.g⁻¹) (sh a.g⁻¹ f)⟩
  one_mul a := by
    apply path_ext
    · exact one_mul a.g
    · intro c f
      change 0 + a.d (c*p 1) (sh 1 f) = _
      simp
  mul_one a := by
    apply path_ext
    · exact mul_one a.g
    · exact fun c f => add_zero (a.d c f)
  mul_assoc a b d := by
    apply path_ext
    · exact mul_assoc a.g b.g d.g
    · intro c f
      change a.d c f + b.d (c*p a.g) (sh a.g f) + d.d (c*p (a.g*b.g)) (sh (a.g*b.g) f) =
        a.d c f + (b.d (c*p a.g) (sh a.g f) + d.d (c*p a.g*p b.g) (sh b.g (sh a.g f)))
      simp [mul_assoc,add_assoc]
  inv_mul_cancel a := by
    apply path_ext
    · exact inv_mul_cancel a.g
    · intro c f
      exact neg_add_cancel (a.d (c*p a.g⁻¹) (sh a.g⁻¹ f))

variable {I : Type} (q : FreeGroup I →* B) (w : I → B → (FreeGroup I → ℤ) → ℤ)

def path : FreeGroup I →* Path q := FreeGroup.lift fun i => ⟨FreeGroup.of i, w i⟩
def D (a : FreeGroup I) := (path q w a).d
lemma proj (a : FreeGroup I) : (path q w a).g = a := by
  let π : Path q →* FreeGroup I := ⟨⟨Path.g,rfl⟩,fun _ _ => rfl⟩
  have eq : π.comp (path q w) = MonoidHom.id _ := by
    ext i
    simp [path,π]
  exact DFunLike.congr_fun eq a

@[simp] lemma edge (i : I) : D q w (FreeGroup.of i) = w i := by simp [D,path]
@[simp] lemma start (c f) : D q w 1 c f = 0 := by rw [D,map_one]; rfl
lemma cat (a b c f) : D q w (a*b) c f =
    D q w a c f + D q w b (c*q a) (sh a f) := by
  unfold D
  rw [map_mul]
  change (path q w a).d c f + (path q w b).d (c*q (path q w a).g) (sh (path q w a).g f) = _
  rw [proj]
lemma rev (a c f) : D q w a⁻¹ c f = -D q w a (c*q a⁻¹) (sh a⁻¹ f) := by
  unfold D
  rw [map_inv]
  change -(path q w a).d (c*q (path q w a).g⁻¹) (sh (path q w a).g⁻¹ f) = _
  rw [proj]

lemma shadd (a : G) (f g : G → ℤ) : sh a (fun t => f t + g t) = fun t => sh a f t + sh a g t := rfl
lemma linear (hw : ∀ i c f g, w i c (fun t => f t + g t) = w i c f + w i c g)
    (a : FreeGroup I) (c f g) :
    D q w a c (fun t => f t + g t) = D q w a c f + D q w a c g := by
  induction a using FreeGroup.induction_on generalizing c f g with
  | C1 => simp
  | of i => simp [hw]
  | inv_of i ih => rw [rev, rev, rev, shadd, ih _ (sh (FreeGroup.of i)⁻¹ f) (sh (FreeGroup.of i)⁻¹ g)]; ring
  | mul a b ha hb => rw [cat,cat,cat,shadd,ha,hb _ (sh a f) (sh a g)]; ring

lemma vanishes (f : FreeGroup I → ℤ)
    (hw : ∀ i c t, w i c (sh t f) = 0) (a : FreeGroup I) (c t) :
    D q w a c (sh t f) = 0 := by
  induction a using FreeGroup.induction_on generalizing c t with
  | C1 => simp
  | of i => simp [hw]
  | inv_of i ih => simp only [rev,shift,ih,neg_zero]
  | mul a b ha hb => simp only [cat,shift,ha,hb,add_zero]
end Edge
namespace Edge
open FreeGroup (of)
variable {α : Type} {n : ℕ}
abbrev F (α : Type) (n : ℕ) := FreeGroup (α × Fin n × Bool)
def gen (a : α) (i : Fin n × Bool) : F α n := of (a,i)
def block (a : α) (i : Fin n) : F α n := ⁅gen a (i,true),gen a (i,false)⁆
def seg (a : α) (l : List (Fin n)) : F α n := (l.map (block a)).prod
def W (a : α) : F α n := step n (of a)
lemma W_eq (a : α) : W a = seg a (List.finRange n) := by
  rw [W,step,FreeGroup.lift_apply_of,surf,List.ofFn_eq_map]; rfl

variable (q : F α n →* B)
lemma qcomm (x y : F α n) : q ⁅x,y⁆ = 1 := by
  rw [map_commutatorElement,commutatorElement_eq_one_iff_mul_comm,mul_comm]
lemma qs (a : α) (l : List (Fin n)) : q (seg a l) = 1 := by
  induction l with
  | nil => simp [seg]
  | cons i l ih =>
    change q (block a i * seg a l) = 1
    rw [map_mul,ih,block,qcomm,mul_one]

structure Mark (α : Type) (n : ℕ) where
  idx : Fin n × Bool
  col : B
  pos : F α n

open Classical in
def wt (r : α → Mark α n) (j : α × Fin n × Bool) (c : B) (f : F α n → ℤ) :=
  if j.2 = (r j.1).idx ∧ c = (r j.1).col then
    f ((r j.1).pos⁻¹ * W j.1) - f (r j.1).pos⁻¹ else 0

variable (r : α → Mark α n)
lemma changeBlock (a : α) (i : Fin n) (f : F α n → ℤ) :
    D q (wt r) (block a i) 1 f =
    wt r (a,i,true) 1 f + wt r (a,i,false) (q (gen a (i,true))) (sh (gen a (i,true)) f) +
    -wt r (a,i,true) (q (gen a (i,false))) (sh (gen a (i,true)*gen a (i,false)*(gen a (i,true))⁻¹) f) +
    -wt r (a,i,false) 1 (sh (block a i) f) := by
  simp only [block,commutatorElement_def,cat,rev,shift,one_mul,map_mul,gen,edge]
  simp only [mul_one,one_mul,mul_inv_cancel, map_inv, mul_comm (q (of (a,i,true))) (q (of (a,i,false))),mul_assoc]

lemma skip (a : α) (l : List (Fin n)) (h : (r a).idx.1 ∉ l) (f : F α n → ℤ) :
    D q (wt r) (seg a l) 1 f = 0 := by
  induction l generalizing f with
  | nil => simp [seg]
  | cons i l ih =>
    simp only [List.mem_cons,not_or] at h
    obtain ⟨hne,hn⟩ := h
    have ne (c : Bool) : (i,c) ≠ (r a).idx := fun he => hne (congrArg Prod.fst he.symm)
    change D q (wt r) (block a i * seg a l) 1 f = 0
    rw [cat,show q (block a i) = 1 from qcomm q _ _,one_mul,ih hn,changeBlock]
    simp [wt, ne]

lemma splitSeg (a : α) (l t : List (Fin n)) (h : (r a).idx.1 ∉ l)
    (ht : (r a).idx.1 ∉ t) (i : Fin n) (f : F α n → ℤ) :
    D q (wt r) (seg a (l ++ i :: t)) 1 f =
      D q (wt r) (block a i) 1 (sh (seg a l) f) := by
  have e : seg a (l ++ i :: t) = seg a l * (block a i * seg a t) := by simp [seg]
  rw [e,cat,skip q r a l h,qs,one_mul,cat,show q (block a i) = 1 from qcomm q _ _,
    one_mul,skip q r a t ht,zero_add,add_zero]

def good (a : α) (b : Mark α n) : Prop :=
  ∀ r : α → Mark α n, r a = b → ∀ f, D q (wt r) (W a) 1 f = f (W a) - f 1

lemma existsGood (a : α) (hp : ∃ i : Fin n × Bool, q (of (a,i)) ≠ 1) :
    ∃ b, good q a b := by
  obtain ⟨⟨i,c⟩,hc⟩ := hp
  obtain ⟨l,t,he⟩ := List.append_of_mem (List.mem_finRange i)
  have nd := List.nodup_finRange n
  rw [he] at nd
  have hl : i ∉ l := fun hi => nd.disjoint hi (by simp)
  have ht := (List.nodup_cons.mp (List.nodup_append'.mp nd).2.1).1
  cases c
  · refine ⟨⟨(i,true),1,seg a l⟩,?_⟩
    intro r hr f
    have e := splitSeg q r a l t (by simpa [hr] using hl) (by simpa [hr] using ht) i f
    rw [← he, ← W_eq] at e
    rw [e,changeBlock]
    simp [wt,hr,gen,hc,sh,mul_assoc]
  · refine ⟨⟨(i,false),q (gen a (i,true)),seg a l * gen a (i,true)⟩,?_⟩
    intro r hr f
    have e := splitSeg q r a l t (by simpa [hr] using hl) (by simpa [hr] using ht) i f
    rw [← he, ← W_eq] at e
    rw [e,changeBlock,shift]
    simp [wt,hr,gen,Ne.symm hc,sh,mul_assoc]
end Edge
namespace GropeForest
open scoped commutatorElement
variable {G H I : Type} [Group G] [Group H]

-- On each orbit, integrate arbitrary edge increments using the unique free word.
theorem integrate (x : I → G) (hx : Function.Injective (FreeGroup.lift x))
    (z : I → G → ℤ) :
    ∃ f : G → ℤ, ∀ i t, f t - f (x i * t) = z i t := by
  classical
  let φ := FreeGroup.lift x
  let S : G → Set G := fun t => {u | ∃ w, φ w * u = t}
  have hn (t : G) : (S t).Nonempty := ⟨t, 1, by simp⟩
  let r (t : G) := (hn t).choose
  have hr (i : I) (t : G) : r (x i * t) = r t := by
    have h : S (x i * t) = S t := by
      ext u
      change (∃ w, φ w * u = x i * t) ↔ (∃ w, φ w * u = t)
      constructor
      · rintro ⟨w, hw⟩
        refine ⟨(FreeGroup.of i)⁻¹ * w, ?_⟩
        simp [φ, mul_assoc, show FreeGroup.lift x w * u = x i * t from hw]
      · rintro ⟨w, hw⟩
        refine ⟨FreeGroup.of i * w, ?_⟩
        simp [φ, mul_assoc, show FreeGroup.lift x w * u = t from hw]
    exact congrArg (fun s : {a : Set G // a.Nonempty} => s.property.choose)
      (Subtype.ext h : (⟨S (x i * t), hn _⟩ : {a : Set G // a.Nonempty}) = ⟨S t, hn _⟩)
  have hw (t : G) : ∃ w, φ w * r t = t := (hn t).choose_spec
  choose w hw using hw
  have he (i : I) (t : G) : w (x i * t) = FreeGroup.of i * w t := by
    apply hx
    change φ _ = φ _
    apply mul_right_cancel (b := r t)
    have hh := hw (x i * t)
    rw [hr] at hh
    rw [hh, map_mul, mul_assoc, hw]
    simp [φ]
  let shift (i : I) : Equiv.Perm (G → ℤ) :=
    { toFun := fun f t => f ((x i)⁻¹ * t) - z i ((x i)⁻¹ * t)
      invFun := fun f t => f (x i * t) + z i t
      left_inv := by intro f; funext t; simp
      right_inv := by intro f; funext t; simp }
  refine ⟨fun t => FreeGroup.lift shift (w t) 0 t, ?_⟩
  intro i t
  dsimp only
  rw [he, map_mul, FreeGroup.lift_apply_of, Equiv.Perm.mul_apply]
  change _ - (FreeGroup.lift shift (w t) 0 ((x i)⁻¹ * (x i * t)) -
    z i ((x i)⁻¹ * (x i * t))) = _
  simp

variable [DecidableEq I]

def handle (x : I × Bool → G) (i : I) := ⁅x (i,true), x (i,false)⁆

def start (x : I × Bool → G) : List I → G → I → G
  | [], p, _ => p
  | i::l, p, j => if j = i then p else start x l (p * handle x i) j

def pos (p a : G) (b : Bool) := if b then p else p * a

def neg (p a b : G) (c : Bool) := if c then p * a * b * a⁻¹ else p * ⁅a,b⁆

def gap (p a b : G) (c : Bool) := neg p a b c * (pos p a c)⁻¹

def jumps (x : I × Bool → G) (l : List I) (p : G) (j : I × Bool) :=
  gap (start x l p j.1) (x (j.1,true)) (x (j.1,false)) j.2

lemma map_jumps (φ : G →* H) (x : I × Bool → G) (l : List I) (p : G) (j : I × Bool) :
    φ (jumps x l p j) = jumps (φ ∘ x) l (φ p) j := by
  have hs (i : I) : φ (start x l p i) = start (φ ∘ x) l (φ p) i := by
    induction l generalizing p with
    | nil => rfl
    | cons k l ih =>
      by_cases h : i = k
      · simp [start, h]
      · simp [start, h, ih, handle]
  rcases j with ⟨j, _|_⟩ <;> simp [jumps, gap, neg, pos, hs]

lemma solve_handle (p : G) (y : Bool → G) : ∃ a b : G, ∀ c, gap p a b c = y c := by
  let X := p⁻¹ * y true * p
  let Y := p⁻¹ * y false * p
  let d := Y⁻¹ * X
  let a := X⁻¹ * d
  let b := a⁻¹ * d
  have hab : a*b = d := by simp [b]
  have hx : a*b*a⁻¹ = X := by rw [hab]; simp [a]
  refine ⟨a,b,?_⟩
  intro c
  cases c
  · change p * ⁅a,b⁆ * (p*a)⁻¹ = y false
    calc
      _ = p * (a*b*a⁻¹) * (a*b)⁻¹ * p⁻¹ := by rw [commutatorElement_def]; group
      _ = _ := by rw [hx, hab]; simp [d, Y, mul_assoc]
  · change p * a * b * a⁻¹ * p⁻¹ = y true
    rw [mul_assoc p a b, mul_assoc p (a*b), hx]
    simp [X, mul_assoc]

lemma solve_jumps (l : List I) (hl : l.Nodup) (p : G) (y : I × Bool → G) :
    ∃ x : I × Bool → G, ∀ i ∈ l, ∀ c, jumps x l p (i,c) = y (i,c) := by
  induction l generalizing p with
  | nil => exact ⟨fun _ => 1, by simp⟩
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    obtain ⟨a,b,hab⟩ := solve_handle p (fun c => y (i,c))
    obtain ⟨x,hx⟩ := ih hl (p * ⁅a,b⁆)
    let u : I × Bool → G := fun j => if j.1 = i then (if j.2 then a else b) else x j
    have hs (k : List I) (hk : i ∉ k) (q : G) (j : I) : start u k q j = start x k q j := by
      induction k generalizing q with
      | nil => rfl
      | cons t k ht =>
        have ht' : t ≠ i := by rintro rfl; simp at hk
        have hk' : i ∉ k := fun h => hk (List.mem_cons_of_mem _ h)
        have he : handle u t = handle x t := by simp [handle, u, ht']
        simp only [start, he, ht hk']
    refine ⟨u,?_⟩
    intro j hj c
    rcases List.mem_cons.mp hj with rfl | hj
    · simpa [jumps, start, u] using hab c
    · have hji : j ≠ i := by rintro rfl; contradiction
      have he : handle u i = ⁅a,b⁆ := by simp [handle, u]
      change gap (start u (i::l) p j) (u (j,true)) (u (j,false)) c = _
      rw [start, if_neg hji, he, hs l hi]
      simpa [u, hji, jumps] using hx j hj c

lemma jumps_inj (x : I × Bool → G) (hx : Function.Injective (FreeGroup.lift x))
    (l : List I) (hl : l.Nodup) (hall : ∀ i, i ∈ l) :
    Function.Injective (FreeGroup.lift (jumps x l 1)) := by
  let u := jumps (FreeGroup.of : I × Bool → FreeGroup (I × Bool)) l 1
  obtain ⟨z,hz⟩ := solve_jumps l hl 1 (FreeGroup.of : I × Bool → FreeGroup (I × Bool))
  have hu : (FreeGroup.lift z).comp (FreeGroup.lift u) = MonoidHom.id _ := by
    ext ⟨i,c⟩
    simp only [MonoidHom.comp_apply, FreeGroup.lift_apply_of, u, map_jumps, map_one,
      MonoidHom.id_apply]
    simpa [Function.comp_def] using hz i (hall i) c
  have he : FreeGroup.lift (jumps x l 1) = (FreeGroup.lift x).comp (FreeGroup.lift u) := by
    ext j
    simp [u, map_jumps, Function.comp_def]
  rw [he]
  exact hx.comp (Function.LeftInverse.injective (g := FreeGroup.lift z)
    (fun a => DFunLike.congr_fun hu a))

end GropeForest

namespace GropeForest
open scoped commutatorElement
variable {G I : Type} [Group G] [DecidableEq I]

def diff (f : G → ℤ) (p a b : G) (c : Bool) (t : G) :=
  f (pos p a c * t) - f (neg p a b c * t)

def diffs (x : I × Bool → G) (l : List I) (p : G) (f : G → ℤ) (i : I) (c : Bool) :=
  diff f (start x l p i) (x (i,true)) (x (i,false)) c

lemma prescribe (x : I × Bool → G) (hx : Function.Injective (FreeGroup.lift x))
    (l : List I) (hl : l.Nodup) (hall : ∀ i, i ∈ l) (z : I × Bool → G → ℤ) :
    ∃ f : G → ℤ, ∀ i c, diffs x l 1 f i c = z (i,c) := by
  let P (j : I × Bool) := pos (start x l 1 j.1) (x (j.1,true)) j.2
  obtain ⟨f,hf⟩ := integrate _ (jumps_inj x hx l hl hall) (fun j t => z j ((P j)⁻¹ * t))
  refine ⟨f,?_⟩
  intro i c
  funext t
  simpa [diffs, diff, jumps, gap, P, mul_assoc] using hf (i,c) (P (i,c) * t)

variable (D : G → (G → ℤ) → ℤ)
  (ha : ∀ a f g, D a (fun t => f t + g t) = D a f + D a g)

omit [Group G] in
include ha in
lemma zero_aux (a : G) : D a (fun _ => 0) = 0 := by
  have h := ha a (fun _ => 0) (fun _ => 0)
  simp only [add_zero] at h
  omega

end GropeForest
namespace GropeForest
open scoped commutatorElement
variable {G I : Type} [Group G] [DecidableEq I] (K : Subgroup G)
variable (D : G → (G → ℤ) → ℤ)
  (hm : ∀ a b f, a ∈ K → D (a*b) f = D a f + D b (fun t => f (a*t)))
  (ha : ∀ a f g, D a (fun t => f t + g t) = D a f + D a g)

include hm ha in
lemma change_auxK (p a b : G) (f : G → ℤ) (hp : p ∈ K) (ha₁ : a ∈ K) (hb₁ : b ∈ K) :
    D (p * ⁅a,b⁆) f = D p f + D a (diff f p a b true) + D b (diff f p a b false) := by
  have hi (u v : G) (hu : u ∈ K) (hv : v ∈ K) : D (u * v⁻¹) f = D u f - D v (fun t => f (u * v⁻¹ * t)) := by
    have h := hm (u*v⁻¹) v f (K.mul_mem hu (K.inv_mem hv))
    rw [inv_mul_cancel_right] at h
    omega
  have hs (a : G) (g h : G → ℤ) : D a (fun t => g t - h t) = D a g - D a h := by
    have r := ha a (fun t => g t - h t) h
    simp only [sub_add_cancel] at r
    exact eq_sub_iff_add_eq.mpr r.symm
  change D (p * ⁅a,b⁆) f =
    D p f + D a (fun t => f (p*t) - f (p*a*b*a⁻¹*t)) +
      D b (fun t => f (p*a*t) - f (p*⁅a,b⁆*t))
  simp only [commutatorElement_def, ← mul_assoc]
  have hpa := K.mul_mem hp ha₁
  have hpab := K.mul_mem hpa hb₁
  have hpan := K.mul_mem hpab (K.inv_mem ha₁)
  rw [hi _ _ hpan hb₁, hi _ _ hpab ha₁, hm _ _ _ hpa, hm _ _ _ hp, hs a (fun t => f (p*t)) (fun t => f (p*a*b*a⁻¹*t)),
    hs b (fun t => f (p*a*t)) (fun t => f (p*a*b*a⁻¹*b⁻¹*t))]
  omega

include hm ha in
lemma telescopeK (x : I × Bool → G) (hk : ∀ i, x i ∈ K) (l : List I) (hl : l.Nodup) (p : G) (hp : p ∈ K)
    (f g : G → ℤ) (j : I × Bool)
    (hf : ∀ i ∈ l, ∀ c, diffs x l p f i c = if (i,c) = j then g else (fun _ => 0)) :
    D (p * (l.map (handle x)).prod) f =
      D p f + if j.1 ∈ l then D (x j) g else 0 := by
  induction l generalizing p with
  | nil => simp
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    have ht (k : I) (hk : k ∈ l) (c : Bool) :
        diffs x l (p * handle x i) f k c = if (k,c) = j then g else (fun _ => 0) := by
      have hki : k ≠ i := by rintro rfl; contradiction
      simpa [diffs, start, hki] using hf k (List.mem_cons_of_mem _ hk) c
    have h0 (c : Bool) : diff f p (x (i,true)) (x (i,false)) c =
        if (i,c) = j then g else (fun _ => 0) := by
      simpa [diffs, start] using hf i (by simp) c
    have hpi : p * handle x i ∈ K := by
      unfold handle
      rw [commutatorElement_def]
      exact K.mul_mem hp (K.mul_mem (K.mul_mem (K.mul_mem (hk _) (hk _))
        (K.inv_mem (hk _))) (K.inv_mem (hk _)))
    rw [List.map_cons, List.prod_cons, ← mul_assoc, ih hl _ hpi ht]
    unfold handle
    rw [change_auxK K D hm ha _ _ _ _ hp (hk (i,true)) (hk (i,false)), h0, h0]
    rcases j with ⟨k,c⟩
    by_cases he : i = k
    · subst k
      cases c <;> simp [hi, zero_aux D ha]
    · simp [he, Ne.symm he, zero_aux D ha]
end GropeForest

theorem forestK {G : Type} [Group G] {m : ℕ} (x : Fin m × Bool → G)
    (hx : Function.Injective (FreeGroup.lift x)) (K : Subgroup G) (hk : ∀ i, x i ∈ K)
    (D : G → (G → ℤ) → ℤ)
    (hm : ∀ a b f, a ∈ K → D (a*b) f = D a f + D b (fun t => f (a*t)))
    (ha : ∀ a f g, D a (fun t => f t + g t) = D a f + D a g)
    (hw : ∀ f, D (surf x) f = 0) : ∀ i f, D (x i) f = 0 := by
  intro j g
  obtain ⟨f,hf⟩ := GropeForest.prescribe x hx (List.finRange m) (List.nodup_finRange m)
    (fun i => by simp) (fun k => if k = j then g else (fun _ => 0))
  have h := GropeForest.telescopeK K D hm ha x hk _ (List.nodup_finRange m) 1 K.one_mem f g j
    (fun i _ c => hf i c)
  have h1 := hm 1 1 f K.one_mem
  simp only [one_mul] at h1
  have h2 : D 1 f = 0 := by
    exact add_left_cancel (show D 1 f + D 1 f = D 1 f + 0 from
      h1.symm.trans (add_zero _).symm)
  simp only [one_mul, List.mem_finRange, if_true, h2, zero_add] at h
  rw [← h]
  have he := hw f
  rw [surf, List.ofFn_eq_map] at he
  exact he

namespace PairAux
open FreeGroup
private abbrev F := FreeGroup Bool

private def Compatible (S : Finset F) (p : Bool → Equiv.Perm S) : Prop :=
  ∀ i (u v : S), of i * u.val = v.val → p i u = v

private lemma path (w x : F) :
    ∃ T : Finset F, ∀ S : Finset F, T ⊆ S → ∀ p : Bool → Equiv.Perm S,
      Compatible S p → ∀ u : S, u.val = x → (lift p w u).val = w * x := by
  classical
  induction w using FreeGroup.induction_on generalizing x with
  | C1 => exact ⟨∅, by intro S _ p _ u hu; simp [hu]⟩
  | of i =>
    refine ⟨{of i * x}, ?_⟩
    intro S hs p hp u hu
    let v : S := ⟨of i * x, hs (by simp)⟩
    rw [lift_apply_of, hp i u v (by simp [hu, v])]
  | inv_of i _ =>
    refine ⟨{(of i)⁻¹ * x}, ?_⟩
    intro S hs p hp u hu
    let v : S := ⟨(of i)⁻¹ * x, hs (by simp)⟩
    have hv := hp i v u (by simp [v, hu])
    have hi : (p i)⁻¹ u = v := (p i).symm_apply_eq.mpr hv.symm
    rw [_root_.map_inv, lift_apply_of, hi]
  | mul a b ha hb =>
    obtain ⟨T, ht⟩ := ha (b * x)
    obtain ⟨U, hu⟩ := hb x
    refine ⟨T ∪ U, ?_⟩
    intro S hs p hp u hx
    rw [_root_.map_mul, Equiv.Perm.mul_apply, mul_assoc]
    exact ht S (Finset.Subset.trans Finset.subset_union_left hs) p hp _
      (hu S (Finset.Subset.trans Finset.subset_union_right hs) p hp u hx)

private lemma approx (S : Finset F) : ∃ p, Compatible S p := by
  classical
  have H (i : Bool) : ∃ σ : Equiv.Perm S, ∀ u v : S, of i * u.val = v.val → σ u = v := by
    let A := {u : S // of i * u.val ∈ S}
    let g : A → S := fun u => ⟨of i * u.val.val, u.property⟩
    have hg : Function.Injective g := by
      intro u v h
      apply Subtype.ext
      apply Subtype.ext
      exact mul_left_cancel (show of i * u.val.val = of i * v.val.val from
        congrArg Subtype.val h)
    obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (fun u : A => u.val) g
      Subtype.val_injective hg
    refine ⟨σ, ?_⟩
    intro u v he
    exact (hσ ⟨u, he.symm ▸ v.property⟩).trans (Subtype.ext he)
  choose p hp using H
  exact ⟨p, hp⟩

private lemma hopf (f : F →* F) (hf : Function.Surjective f) :
    Function.Injective f := by
  classical
  intro x y h
  obtain ⟨T, ht⟩ := path x 1
  obtain ⟨U, hu⟩ := path y 1
  let S := insert (1 : F) (T ∪ U)
  let e : S := ⟨1, by simp [S]⟩
  obtain ⟨p, hp⟩ := approx S
  letI : Finite (F →* Equiv.Perm S) :=
    Finite.of_equiv (Bool → Equiv.Perm S) FreeGroup.lift
  let c : (F →* Equiv.Perm S) → (F →* Equiv.Perm S) := fun k => k.comp f
  have hc : Function.Injective c := by
    intro a b hab
    apply MonoidHom.ext
    intro z
    obtain ⟨w, rfl⟩ := hf z
    exact DFunLike.congr_fun hab w
  obtain ⟨k, hk⟩ := Finite.surjective_of_injective hc (lift p)
  have he : lift p x = lift p y := by
    rw [← hk]
    exact congrArg k h
  have hx := ht S (by intro a ha; simp [S, ha]) p hp e rfl
  have hy := hu S (by intro a ha; simp [S, ha]) p hp e rfl
  rw [he, hy, mul_one, mul_one] at hx
  exact hx.symm

private lemma ab {ι : Type} [Subsingleton ι] (x y : FreeGroup ι) : Commute x y := by
  have H (i : ι) : Commute (of i) y := by
    induction y with
    | C1 => exact Commute.one_right _
    | of j => rw [Subsingleton.elim i j]
    | inv_of _ h => exact h.inv_right
    | mul _ _ h k => exact h.mul_right k
  induction x with
  | C1 => exact Commute.one_left _
  | of i => exact H i
  | inv_of _ h => exact h.inv_left
  | mul _ _ h k => exact h.mul_left k

lemma free {α : Type} (a b : FreeGroup α) (h : a*b ≠ b*a) :
    Function.Injective (FreeGroup.lift (fun i : Bool => if i then a else b)) := by
  classical
  let f := FreeGroup.lift (fun i : Bool => if i then a else b)
  let I := IsFreeGroup.Generators f.range
  have hn : Nontrivial I := by
    by_contra hs
    letI : Subsingleton I := not_nontrivial_iff_subsingleton.mp hs
    let m := IsFreeGroup.toFreeGroup f.range
    let u := f.rangeRestrict (of true)
    let v := f.rangeRestrict (of false)
    have he : u * v = v * u := m.injective (by
      rw [_root_.map_mul, _root_.map_mul]
      exact (ab (ι := I) (m u) (m v)).eq)
    apply h
    have hh : f (of true) * f (of false) = f (of false) * f (of true) :=
      congrArg Subtype.val he
    simpa [f] using hh
  obtain ⟨i, j, hij⟩ := exists_pair_ne I
  let g : f.range →* F := IsFreeGroup.lift (G := f.range)
    (fun k : I => of (decide (k = i)))
  let s : F →* f.range := FreeGroup.lift (fun b : Bool =>
    IsFreeGroup.of (G := f.range) (if b then i else j))
  have hs : g.comp s = MonoidHom.id F := by
    apply FreeGroup.ext_hom
    intro b
    cases b <;> simp [g, s, hij.symm]
  have hg : Function.Surjective g := fun x => ⟨s x, DFunLike.congr_fun hs x⟩
  have hi := hopf (g.comp f.rangeRestrict) (hg.comp f.rangeRestrict_surjective)
  intro x y he
  exact hi (congrArg g (show f.rangeRestrict x = f.rangeRestrict y from Subtype.ext he))
end PairAux

theorem pairFree {α : Type} (a b : FreeGroup α) (h : a*b ≠ b*a) :
    Function.Injective (FreeGroup.lift (fun i : Bool => if i then a else b)) :=
  PairAux.free a b h

namespace SurfaceParity

abbrev Bit := Multiplicative (ZMod 2)

-- Two different bit assignments have the same values on all the short tuple.
theorem annihilator {α : Type} {m n : ℕ} (hlt : m < n)
    (x : Fin m × Bool → FreeGroup α)
    (s : (Fin n × Bool → Bit) → α → Bit) :
    ∃ f g : Fin n × Bool → Bit, f ≠ g ∧
      ∀ i, FreeGroup.lift (s f) (x i) = FreeGroup.lift (s g) (x i) := by
  let T : (Fin n × Bool → Bit) → (Fin m × Bool → Bit) :=
    fun f i => FreeGroup.lift (s f) (x i)
  have hcard : Fintype.card (Fin m × Bool → Bit) < Fintype.card (Fin n × Bool → Bit) := by
    simp only [Bit, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, Fintype.card_multiplicative, ZMod.card]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  obtain ⟨f, g, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt T hcard
  exact ⟨f, g, hne, fun i => congrFun heq i⟩

end SurfaceParity

open SurfaceParity in
theorem parity {α : Type} [Fintype α] {m n : ℕ} (hlt : m < n)
    (x : Fin m × Bool → FreeGroup (α × (Fin n × Bool))) :
    ∃ p : FreeGroup (α × (Fin n × Bool)) →* Multiplicative (ZMod 2),
      (∀ i, p (x i) = 1) ∧ (∀ a : α, ∃ i : Fin n × Bool, p (FreeGroup.of (a,i)) ≠ 1) := by
  classical
  let s : α → (Fin n × Bool → Bit) → α × (Fin n × Bool) → Bit :=
    fun a f z => if z.1 = a then f z.2 else 1
  have hb (a : α) : ∃ q : FreeGroup (α × (Fin n × Bool)) →* Bit,
      (∀ i, q (x i) = 1) ∧ (∃ i, q (FreeGroup.of (a,i)) ≠ 1) ∧
      ∀ b, b ≠ a → ∀ i, q (FreeGroup.of (b,i)) = 1 := by
    obtain ⟨f,g,hne,he⟩ := annihilator hlt x (s a)
    refine ⟨FreeGroup.lift (s a f) / FreeGroup.lift (s a g), ?_, ?_, ?_⟩
    · intro i
      simp [he i]
    · by_contra! h
      apply hne
      funext i
      simpa [s, div_eq_one] using h i
    · intro b h i
      simp [s, h]
  choose q hq hne hoff using hb
  refine ⟨∏ a, q a, ?_, ?_⟩
  · intro i
    simp [hq]
  · intro a
    obtain ⟨i, hi⟩ := hne a
    refine ⟨i, ?_⟩
    rw [MonoidHom.finsetProd_apply, Finset.prod_eq_single_of_mem a (Finset.mem_univ a)]
    · exact hi
    · intro b _ h
      exact hoff b a (Ne.symm h) i

theorem vanishParity {m : ℕ} (hlt : 1 < m) (a b : FreeGroup (Fin m × Bool)) :
    ∃ p : FreeGroup (Fin m × Bool) →* Multiplicative (ZMod 2),
      p a = 1 ∧ p b = 1 ∧ ∃ i, p (FreeGroup.of i) ≠ 1 := by
  let x : Fin 1 × Bool → FreeGroup (Fin m × Bool) := fun i => if i.2 then a else b
  obtain ⟨f,g,hne,he⟩ := SurfaceParity.annihilator hlt x id
  refine ⟨FreeGroup.lift f / FreeGroup.lift g, ?_, ?_, ?_⟩
  · have h : FreeGroup.lift f a = FreeGroup.lift g a := he (0,true)
    simp [h]
  · have h : FreeGroup.lift f b = FreeGroup.lift g b := he (0,false)
    simp [h]
  · by_contra! h
    apply hne
    funext i
    simpa [div_eq_one] using h i

namespace SurfaceParity

-- The upper unitriangular group over the two-element field.
structure H where
  u : ZMod 2
  v : ZMod 2
  w : ZMod 2

theorem H.ext {a b : H} (hu : a.u = b.u) (hv : a.v = b.v) (hw : a.w = b.w) : a = b := by
  cases a; cases b; congr

instance : Mul H := ⟨fun a b => ⟨a.u+b.u, a.v+b.v, a.w+b.w+a.u*b.v⟩⟩
instance : One H := ⟨⟨0,0,0⟩⟩
instance : Inv H := ⟨fun a => ⟨-a.u,-a.v,-a.w+a.u*a.v⟩⟩

theorem hmul (a b : H) : a * b = ⟨a.u+b.u, a.v+b.v, a.w+b.w+a.u*b.v⟩ := rfl
theorem hone : (1 : H) = ⟨0,0,0⟩ := rfl
theorem hinv (a : H) : a⁻¹ = ⟨-a.u,-a.v,-a.w+a.u*a.v⟩ := rfl

instance : Group H where
  mul_assoc a b c := by apply H.ext <;> simp only [hmul] <;> ring
  one_mul a := by apply H.ext <;> simp [hmul, hone]
  mul_one a := by apply H.ext <;> simp [hmul, hone]
  inv_mul_cancel a := by apply H.ext <;> simp only [hmul, hone, hinv] <;> ring

def proj : H →* Bit where
  toFun a := Multiplicative.ofAdd a.u
  map_one' := rfl
  map_mul' _ _ := rfl

def central : Bit →* H where
  toFun a := ⟨0,0,a.toAdd⟩
  map_one' := rfl
  map_mul' a b := by
    change (⟨0,0,a.toAdd + b.toAdd⟩ : H) = ⟨0,0,a.toAdd⟩ * ⟨0,0,b.toAdd⟩
    simp [hmul]

theorem comm (a b : H) :
    ⁅a,b⁆ = central (Multiplicative.ofAdd (a.u*b.v - b.u*a.v)) := by
  rw [commutatorElement_def]
  change _ = (⟨0,0,a.u*b.v - b.u*a.v⟩ : H)
  apply H.ext <;> simp only [hmul, hinv] <;> ring

end SurfaceParity

open SurfaceParity in
theorem noSingle {G : Type} [Group G] {m : ℕ} (hlt : 1 < m)
    (x : Fin m × Bool → G) (r : G →* FreeGroup (Fin m × Bool))
    (hr : ∀ i, r (x i) = FreeGroup.of i) (a b : G) : surf x ≠ ⁅a,b⁆ := by
  obtain ⟨p, ha, hb, ⟨j,t⟩, hj⟩ := vanishParity hlt (r a) (r b)
  let u : Fin m × Bool → ZMod 2 := fun i => (p (FreeGroup.of i)).toAdd
  let v : Fin m × Bool → ZMod 2 := fun i => if i = (j,!t) then 1 else 0
  let l : FreeGroup (Fin m × Bool) →* H :=
    FreeGroup.lift (fun i => ⟨u i,v i,0⟩)
  let q := l.comp r
  have hp : proj.comp l = p := by
    apply FreeGroup.ext_hom
    intro i
    simp [l, proj, u]
  have hua : (q a).u = 0 := by
    change (proj.comp l) (r a) = 1
    rw [hp, ha]
  have hub : (q b).u = 0 := by
    change (proj.comp l) (r b) = 1
    rw [hp, hb]
  have hq (i) : q (x i) = (⟨u i,v i,0⟩ : H) := by simp [q,l,hr]
  let d : Fin m → Bit := fun i =>
    Multiplicative.ofAdd (u (i,true)*v (i,false) - u (i,false)*v (i,true))
  have hd : d j ≠ 1 := by
    cases t <;> simp [d, v, u, hj]
  have he : q (surf x) = central (∏ i, d i) := by
    unfold surf
    rw [map_list_prod, List.map_ofFn, ← Fin.prod_ofFn, map_list_prod, List.map_ofFn]
    apply congrArg List.prod
    apply congrArg List.ofFn
    funext i
    simp only [Function.comp_apply, map_commutatorElement, hq, SurfaceParity.comm]
    rfl
  intro h
  rw [h, map_commutatorElement, SurfaceParity.comm, hua, hub] at he
  rw [Finset.prod_eq_single_of_mem j (Finset.mem_univ j)] at he
  · apply hd
    have hw := congrArg H.w he
    change (0 : ZMod 2)*(q b).v - 0*(q a).v = (d j).toAdd at hw
    simpa using hw.symm
  · intro i _ hi
    simp [d, v, hi]
namespace Edge
variable {α : Type} {m n : ℕ}
lemma pull (q : F α n →* B) (r : α → Mark α n) (hr : ∀ a, good q a (r a))
    (w : FreeGroup α) :
    q (step n w) = 1 ∧ ∀ f, D q (wt r) (step n w) 1 f = f (step n w) - f 1 := by
  induction w using FreeGroup.induction_on with
  | C1 => simp
  | of a =>
    refine ⟨?_,hr a r rfl⟩
    change q (W a) = 1
    rw [W_eq,qs]
  | inv_of a ih =>
    rw [map_inv]
    refine ⟨by rw [map_inv,ih.1,inv_one],?_⟩
    intro f
    rw [rev,map_inv,ih.1,inv_one,one_mul,ih.2]
    simp [sh]
  | mul a b ha hb =>
    rw [map_mul]
    refine ⟨by rw [map_mul,ha.1,hb.1,one_mul],?_⟩
    intro f
    rw [cat,ha.1,one_mul,ha.2,hb.2]
    simp only [sh,mul_one]
    ring

theorem descend [Fintype α] (hlt : m < n) (x : Fin m × Bool → F α n)
    (hx : Function.Injective (FreeGroup.lift x)) (hw : surf x ∈ (step n).range) :
    ∀ i, x i ∈ (step n).range := by
  classical
  obtain ⟨q,hq,hp⟩ := parity hlt x
  choose r hr using fun a => existsGood q a (hp a)
  let d (a : F α n) (f : F α n → ℤ) := f a - f 1 - D q (wt r) a 1 f
  have hm (a b : F α n) (f : F α n → ℤ) (h : a ∈ q.ker) :
      d (a*b) f = d a f + d b (fun t => f (a*t)) := by
    change q a = 1 at h
    unfold d
    rw [cat,h,one_mul]
    simp only [mul_one]
    unfold sh
    ring
  have ha (a : F α n) (f g : F α n → ℤ) :
      d a (fun t => f t + g t) = d a f + d a g := by
    have e : ∀ i c f g, wt r i c (fun t => f t + g t) = wt r i c f + wt r i c g := by
      intro i c f g
      unfold wt
      split <;> ring
    unfold d
    rw [linear q _ e]
    ring
  have hz (f : F α n → ℤ) : d (surf x) f = 0 := by
    obtain ⟨w,he⟩ := hw
    unfold d
    rw [← he,(pull q r hr w).2,sub_self]
  let H : Subgroup (F α n) := (step n).range
  let f : F α n → ℤ := fun t => if t ∈ H then 1 else 0
  have hv (j : α × Fin n × Bool) (c : B) (t : F α n) : wt r j c (sh t f) = 0 := by
    have hwj : W j.1 ∈ H := ⟨FreeGroup.of j.1,rfl⟩
    have eq (u : F α n) : u * W j.1 ∈ H ↔ u ∈ H :=
      ⟨fun h => by simpa using H.mul_mem h (H.inv_mem hwj), fun h => H.mul_mem h hwj⟩
    simp [wt,sh,f,← mul_assoc,eq]
  intro i
  have z := forestK x hx q.ker hq d hm ha hz i f
  have v := vanishes q (wt r) f hv (x i) 1 1
  rw [sh1] at v
  by_contra h
  change x i ∉ H at h
  unfold d at z
  rw [v] at z
  simp [f,h] at z
end Edge

theorem down {G : Type} [Group G] {m n : ℕ} (A : Grope n G) (hlt : m < n)
    (x : Fin m × Bool → G) (hx : Function.Injective (FreeGroup.lift x))
    (k : ℕ) (hw : surf x ∈ (A.inc k).range) : ∀ i, x i ∈ (A.inc k).range := by
  classical
  obtain ⟨l,hl⟩ := common A x
  suffices h : ∀ j, k ≤ j → (∀ i, x i ∈ (A.inc j).range) → ∀ i, x i ∈ (A.inc k).range by
    exact h (max k l) (le_max_left _ _) fun i => growing A (le_max_right _ _) (hl i)
  intro j hj
  induction hj with
  | refl => exact id
  | @step j hj ih =>
    intro h
    apply ih
    letI := Fintype.ofFinite (Curves n j)
    let f : Edge.F (Curves n j) n →* G := A.inc (j+1)
    have he : ∀ i, ∃ w, f w = x i := h
    choose y hy using he
    have eq : f.comp (FreeGroup.lift y) = FreeGroup.lift x := by
      apply FreeGroup.ext_hom
      intro i
      simp [hy]
    have hi : Function.Injective (FreeGroup.lift y) := by
      intro a b hab
      apply hx
      rw [← eq,MonoidHom.comp_apply,MonoidHom.comp_apply,hab]
    obtain ⟨w,hw'⟩ := growing A hj hw
    have hs : surf y ∈ (step n).range := by
      refine ⟨w,?_⟩
      apply (show Function.Injective f from A.inj _)
      rw [mapSurf,show (fun i => f (y i)) = x from funext hy]
      exact (A.glue j w).trans hw'
    intro i
    obtain ⟨v,hv⟩ := Edge.descend hlt y hi hs i
    exact ⟨v,(A.glue j v).symm.trans ((congrArg f hv).trans (hy i))⟩

theorem notSingle {G : Type} [Group G] (A : Grope 3 G) (k : ℕ)
    (w : FreeGroup (Curves 3 k)) (hw : ∀ a b : FreeGroup (Curves 3 k), w ≠ ⁅a,b⁆) :
    ∀ a b : G, A.inc k w ≠ ⁅a,b⁆ := by
  intro a b h
  let t : Fin 1 × Bool → G := fun i => if i.2 then a else b
  have hn : a*b ≠ b*a := by
    intro hc
    have he : A.inc k w = 1 := h.trans (commutatorElement_eq_one_iff_mul_comm.mpr hc)
    apply hw 1 1
    apply A.inj k
    simpa [commutatorElement_def] using he
  obtain ⟨l, hl⟩ := common A t
  obtain ⟨u, hu⟩ : ∃ u, A.inc l u = a := hl (0,true)
  obtain ⟨v, hv⟩ : ∃ v, A.inc l v = b := hl (0,false)
  have hne : u*v ≠ v*u := by
    intro h'
    apply hn
    simpa [hu,hv] using congrArg (A.inc l) h'
  let y : Bool → FreeGroup (Curves 3 l) := fun i => if i then u else v
  have ht : FreeGroup.lift t = (A.inc l).comp
      ((FreeGroup.lift y).comp (FreeGroup.map (Prod.snd : Fin 1 × Bool → Bool))) := by
    apply FreeGroup.ext_hom
    rintro ⟨i,d⟩
    cases d <;> simp [t,y,hu,hv]
  have hi : Function.Injective (FreeGroup.lift t) := by
    rw [ht]
    have his : Function.Injective (Prod.snd : Fin 1 × Bool → Bool) :=
      fun _ _ he => Prod.ext (Subsingleton.elim _ _) he
    exact (A.inj l).comp ((pairFree u v hne).comp (FreeGroup.map_injective his))
  have hs : surf t ∈ (A.inc k).range := ⟨w, by simpa [surf,t,List.ofFn_succ] using h⟩
  have hd := down A (by decide : 1 < 3) t hi k hs
  obtain ⟨u',hu'⟩ : ∃ u', A.inc k u' = a := hd (0,true)
  obtain ⟨v',hv'⟩ : ∃ v', A.inc k v' = b := hd (0,false)
  apply hw u' v'
  apply A.inj k
  rw [map_commutatorElement, hu', hv', h]


namespace GropeSeparation

private theorem properStage {n : ℕ} (hn : 0 < n)
    {H : Type} [Group H] (A : Grope n H) (k : ℕ) :
    ¬ ∀ y : H, y ∈ (A.inc k).range := by
  intro h
  have inhabitedLevel (l : ℕ) : Nonempty (Curves n l) := by
    induction l with
    | zero => exact ⟨(⟨0, hn⟩, true)⟩
    | succ l ih =>
      obtain ⟨a⟩ := ih
      exact ⟨(a, ⟨0, hn⟩, true)⟩
  obtain ⟨a⟩ := inhabitedLevel (k + 1)
  change Curves n k × (Fin n × Bool) at a
  let q : FreeGroup (Curves n k × (Fin n × Bool)) →* Multiplicative ℤ :=
    FreeGroup.lift (fun _ => Multiplicative.ofAdd (1 : ℤ))
  have hq : q.comp (step (α := Curves n k) n) = 1 := by
    apply FreeGroup.ext_hom
    intro b
    rw [MonoidHom.comp_apply, step, FreeGroup.lift_apply_of, mapSurf]
    rw [surf, MonoidHom.one_apply]
    apply List.prod_eq_one
    intro y hy
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp hy
    simp [commutatorElement_def, q]
  obtain ⟨w, hw⟩ := h (A.inc (k+1) (FreeGroup.of a))
  have he : step n w = FreeGroup.of a := A.inj (k+1) ((A.glue k w).trans hw)
  have hz : q (step n w) = 1 := DFunLike.congr_fun hq w
  rw [he] at hz
  have ho : Multiplicative.ofAdd (1 : ℤ) = 1 := by simpa [q] using hz
  exact one_ne_zero (α := ℤ) (congrArg Multiplicative.toAdd ho)

private theorem ordered {m n : ℕ} (hlt : m < n)
    {G H : Type} [Group G] [Group H] (B : Grope m G) (A : Grope n H)
    (e : G ≃* H) : False := by
  obtain ⟨k, hk⟩ := common A (fun a : Curves m 0 => e (B.inc 0 (FreeGroup.of a)))
  have allLevels (l : ℕ) (a : Curves m l) :
      e (B.inc l (FreeGroup.of a)) ∈ (A.inc k).range := by
    induction l with
    | zero => exact hk a
    | succ l ih =>
      change Curves m l × (Fin m × Bool) at a
      obtain ⟨b, j⟩ := a
      let f := e.toMonoidHom.comp (B.inc (l+1))
      let t : Fin m × Bool → Curves m (l+1) := fun i => (b, i)
      let x : Fin m × Bool → H := fun i => f (FreeGroup.of (t i))
      have ht : Function.Injective t := by
        intro u v he
        exact congrArg Prod.snd he
      have hx : Function.Injective (FreeGroup.lift x) := by
        have eq : FreeGroup.lift x = f.comp (FreeGroup.map t) := by
          apply FreeGroup.ext_hom
          intro i
          simp [x]
        rw [eq]
        exact (e.injective.comp (B.inj (l+1))).comp (FreeGroup.map_injective ht)
      have hw : surf x ∈ (A.inc k).range := by
        have hg := congrArg e (B.glue l (FreeGroup.of b))
        have he : f (step m (FreeGroup.of b)) = e (B.inc l (FreeGroup.of b)) := hg
        rw [step, FreeGroup.lift_apply_of] at he
        change f (surf (fun i : Fin m × Bool => FreeGroup.of (t i))) = _ at he
        rw [mapSurf] at he
        rw [show surf x = e (B.inc l (FreeGroup.of b)) from he]
        exact ih b
      exact down A hlt x hx k hw j
  apply properStage (Nat.zero_le m |>.trans_lt hlt) A k
  intro y
  obtain ⟨g, rfl⟩ := e.surjective y
  obtain ⟨l, w, rfl⟩ := B.cover g
  induction w using FreeGroup.induction_on with
  | C1 => simp
  | of i => exact allLevels l i
  | inv_of i hi =>
    rw [map_inv, map_inv]
    exact (A.inc k).range.inv_mem hi
  | mul u v hu hv =>
    rw [map_mul, map_mul]
    exact (A.inc k).range.mul_mem hu hv

end GropeSeparation

theorem distinguish :
    ∀ (m n : ℕ), 0 < m → 0 < n → m ≠ n →
      ∀ (G H : Type) [Group G] [Group H], Grope m G → Grope n H →
        ¬ Nonempty (G ≃* H) := by
  rintro m n _ _ hne G H _ _ B A ⟨e⟩
  rcases lt_or_gt_of_ne hne with h | h
  · exact GropeSeparation.ordered h B A e
  · exact GropeSeparation.ordered h A B e.symm

namespace GenTwo

/-- A retraction retaining four independent letters certifies exact length. -/
theorem ofRetraction {G α : Type} [Group G] (f : FreeGroup α →* G)
    (cert : ∀ w : FreeGroup α, (∀ a b : FreeGroup α, w ≠ ⁅a,b⁆) → ∀ a b : G, f w ≠ ⁅a,b⁆)
    (a b c d : FreeGroup α) (r : FreeGroup α →* FreeGroup (Fin 2 × Bool))
    (ha : r a = FreeGroup.of (0,true)) (hb : r b = FreeGroup.of (0,false))
    (hc : r c = FreeGroup.of (1,true)) (hd : r d = FreeGroup.of (1,false)) :
    f (⁅a,b⁆ * ⁅c,d⁆) ∈ Subgroup.closure {g : G | LengthTwo g} := by
  apply Subgroup.subset_closure
  refine ⟨⟨f a, f b, f c, f d,
    by rw [map_mul, map_commutatorElement, map_commutatorElement]⟩, ?_⟩
  refine cert _ ?_
  intro y z h
  have he := congrArg r h
  rw [map_mul, map_commutatorElement, map_commutatorElement, map_commutatorElement,
    ha, hb, hc, hd] at he
  apply noSingle (m := 2) (by decide) FreeGroup.of (MonoidHom.id _) (fun _ => rfl) (r y) (r z)
  simpa [surf, List.ofFn_succ] using he

theorem piece {G α : Type} [Group G] (f : FreeGroup (α × (Fin 3 × Bool)) →* G)
    (cert : ∀ w : FreeGroup (α × (Fin 3 × Bool)),
      (∀ a b : FreeGroup (α × (Fin 3 × Bool)), w ≠ ⁅a,b⁆) → ∀ a b : G, f w ≠ ⁅a,b⁆)
    (s : α)
    (i : Fin 3) :
    f (⁅FreeGroup.of (s,(i,true)),FreeGroup.of (s,(i,false))⁆) ∈
      Subgroup.closure {g : G | LengthTwo g} := by
  have hjk : ∀ i : Fin 3, ∃ j ℓ : Fin 3, j ≠ i ∧ ℓ ≠ i ∧ ℓ ≠ j := by decide
  obtain ⟨j,ℓ,hj,hℓ,hℓj⟩ := hjk i
  let a : FreeGroup (α × (Fin 3 × Bool)) := FreeGroup.of (s,(i,true))
  let b : FreeGroup (α × (Fin 3 × Bool)) := FreeGroup.of (s,(i,false))
  let c : FreeGroup (α × (Fin 3 × Bool)) := FreeGroup.of (s,(j,true))
  let d : FreeGroup (α × (Fin 3 × Bool)) := FreeGroup.of (s,(ℓ,true))
  let e : FreeGroup (α × (Fin 3 × Bool)) := FreeGroup.of (s,(ℓ,false))
  let r : FreeGroup (α × (Fin 3 × Bool)) →* FreeGroup (Fin 2 × Bool) :=
    FreeGroup.lift fun w : α × (Fin 3 × Bool) =>
      if w.2.1 = i then (if w.2.2 then FreeGroup.of (0,true) else 1)
      else if w.2.1 = j then FreeGroup.of (0,false) else FreeGroup.of (1,w.2.2)
  have ha : r a = FreeGroup.of (0,true) := by simp [r,a]
  have hb : r b = 1 := by simp [r,b]
  have hc : r c = FreeGroup.of (0,false) := by simp [r,c,hj]
  have hd : r d = FreeGroup.of (1,true) := by simp [r,d,hℓ,hℓj]
  have he : r e = FreeGroup.of (1,false) := by simp [r,e,hℓ,hℓj]
  have h₁ := ofRetraction f cert a (b*c) d e r ha (by simp [hb,hc]) hd he
  have h₂ := ofRetraction f cert (b*a*b⁻¹) (b*c*b⁻¹) d e r
    (by simp [ha,hb]) (by simp [hb,hc]) hd he
  have eqn : ⁅a,b⁆ =
      (⁅a,b*c⁆ * ⁅d,e⁆) * (⁅b*a*b⁻¹,b*c*b⁻¹⁆ * ⁅d,e⁆)⁻¹ := by
    simp only [commutatorElement_def]
    group
  change f ⁅a,b⁆ ∈ _
  rw [eqn, map_mul, map_inv]
  exact Subgroup.mul_mem _ h₁ (Subgroup.inv_mem _ h₂)

end GenTwo

theorem generateTwo : ∀ (G : Type) [Group G], Grope 3 G →
    ∃ S : Set G, Subgroup.closure S = ⊤ ∧ ∀ g ∈ S, LengthTwo g := by
  intro G _ A
  let K := Subgroup.closure {g : G | LengthTwo g}
  refine ⟨{g : G | LengthTwo g}, ?_, fun _ h => h⟩
  apply top_unique
  intro g hg
  clear hg
  obtain ⟨k,w,rfl⟩ := A.cover g
  change A.inc k w ∈ K
  induction w using FreeGroup.induction_on with
  | C1 => rw [map_one]; exact K.one_mem
  | of s =>
    let f : FreeGroup (Curves 3 k × (Fin 3 × Bool)) →* G := A.inc (k+1)
    rw [← A.glue k]
    change f (step 3 (FreeGroup.of s)) ∈ K
    rw [step, FreeGroup.lift_apply_of, mapSurf, surf]
    apply K.list_prod_mem
    rw [List.forall_mem_ofFn_iff]
    intro i
    rw [← map_commutatorElement]
    exact GenTwo.piece f (notSingle A (k+1)) s i
  | inv_of s ih => rw [map_inv]; exact K.inv_mem ih
  | mul a b ha hb => rw [map_mul]; exact K.mul_mem ha hb

theorem OMA.solution : type_of% @OMA.S_mo_394531.main := ⟨generateTwo, distinguish⟩
