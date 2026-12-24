import OMAStatements.S_mo_320766
import Mathlib

open OMA.S_mo_320766

namespace OMA.P_mo_320766

instance instFieldCarrier (K : FieldStruct) : Field K.Carrier :=
  @Field.ofMinimalAxioms K.Carrier ⟨K.add⟩ ⟨K.mul⟩ ⟨K.neg⟩ ⟨K.inv⟩ ⟨K.zero⟩ ⟨K.one⟩
    K.add_assoc K.zero_add K.add_left_neg K.mul_assoc K.mul_comm K.one_mul K.mul_inv_cancel
    K.inv_zero K.left_distrib ⟨K.zero, K.one, K.zero_ne_one⟩

theorem F_add_zero (K : FieldStruct) (a : K.Carrier) : K.add a K.zero = a := by
  rw [K.add_comm]; exact K.zero_add a

theorem fadd (K : FieldStruct) (a b : K.Carrier) : K.add a b = a + b := rfl
theorem fmul (K : FieldStruct) (a b : K.Carrier) : K.mul a b = a * b := rfl
theorem fneg (K : FieldStruct) (a : K.Carrier) : K.neg a = -a := rfl
theorem fzero (K : FieldStruct) : K.zero = 0 := rfl
theorem fone (K : FieldStruct) : K.one = 1 := rfl

theorem ffs (K : FieldStruct) : ∀ {n : ℕ} (f : Fin n → K.Carrier), fieldFinSum K f = ∑ i, f i
  | 0, f => by simp [fieldFinSum, fzero]
  | n + 1, f => by
    have h := ffs K (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    rw [Fin.sum_univ_castSucc]
    show K.add (fieldFinSum K (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) (f ⟨n, Nat.lt_succ_self n⟩) = _
    exact congrArg (fun t => K.add t (f ⟨n, Nat.lt_succ_self n⟩)) h

theorem ded (K : FieldStruct) (M : Type) [Monoid M] (r : ℕ) (f : Fin r → (M →* K.Carrier))
    (hne : ∀ i j, i ≠ j → ∃ m, f i m ≠ f j m) (c : Fin r → K.Carrier)
    (h : ∀ m, ∑ i, c i * f i m = 0) : ∀ i, c i = 0 := by
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne'
    obtain ⟨m, hm⟩ := hne i j hne'
    exact hm (by rw [hij])
  have hli := (linearIndependent_monoidHom M K.Carrier).comp f hinj
  rw [Fintype.linearIndependent_iff] at hli
  apply hli c
  funext m
  simpa [Finset.sum_apply] using h m

theorem part1a : ∀ (M : MonoidStruct) (K : FieldStruct) (r : Nat)
       (χ : Fin r → MonoidChar M K),
       (∀ i j : Fin r, i ≠ j → ∃ m : M.Carrier, (χ i).toFun m ≠ (χ j).toFun m) →
       ∀ c : Fin r → K.Carrier,
         (∀ m : M.Carrier, fieldFinSum K (fun i => K.mul (c i) ((χ i).toFun m)) = K.zero) →
         ∀ i : Fin r, c i = K.zero := by
  intro M K r χ hne c h
  let _ : Monoid M.Carrier :=
    { mul := M.mul, one := M.one, mul_assoc := M.mul_assoc, one_mul := M.one_mul, mul_one := M.mul_one }
  exact ded K M.Carrier r
    (fun i => { toFun := (χ i).toFun, map_one' := (χ i).map_one, map_mul' := (χ i).map_mul })
    hne c (fun m => by rw [← ffs]; exact h m)

theorem part1b : ∀ (k : FieldStruct) (E : FieldExt k) (A : KAlg k) (r : Nat)
       (ι : Fin r → KAlgHom A E.toKAlg),
       (∀ i j : Fin r, i ≠ j → ∃ a : A.Carrier, (ι i).toFun a ≠ (ι j).toFun a) →
       ∀ c : Fin r → E.K.Carrier,
         (∀ a : A.Carrier, fieldFinSum E.K (fun i => E.K.mul (c i) ((ι i).toFun a)) = E.K.zero) →
         ∀ i : Fin r, c i = E.K.zero := by
  intro k E A r ι hne c h
  let _ : Monoid A.Carrier :=
    { mul := A.mul, one := A.one, mul_assoc := A.mul_assoc, one_mul := A.one_mul,
      mul_one := fun a => by
        show A.mul a A.one = a
        rw [A.mul_comm]; exact A.one_mul a }
  exact ded E.K A.Carrier r
    (fun i => { toFun := (ι i).toFun, map_one' := (ι i).map_one, map_mul' := (ι i).map_mul })
    hne c (fun m => by rw [← ffs]; exact h m)

/- generic evaluation of a raw tensor list -/
def ev (K : FieldStruct) {α : Type} (g : α → K.Carrier) : List (α × K.Carrier) → K.Carrier
  | [] => 0
  | p :: l => p.2 * g p.1 + ev K g l

theorem ev_nil (K : FieldStruct) {α : Type} (g : α → K.Carrier) : ev K g [] = 0 := rfl

theorem ev_cons (K : FieldStruct) {α : Type} (g : α → K.Carrier) (p : α × K.Carrier)
    (l : List (α × K.Carrier)) : ev K g (p :: l) = p.2 * g p.1 + ev K g l := rfl

theorem ev_append (K : FieldStruct) {α : Type} (g : α → K.Carrier) (l1 l2 : List (α × K.Carrier)) :
    ev K g (l1 ++ l2) = ev K g l1 + ev K g l2 := by
  induction l1 with
  | nil => simp [ev_nil]
  | cons p l ih => simp [ev_cons, ih, add_assoc]

theorem ev_map (K : FieldStruct) {α β : Type} (g : α → K.Carrier) (F : β → α)
    (l : List (β × K.Carrier)) :
    ev K g (l.map (fun p => (F p.1, p.2))) = ev K (fun u => g (F u)) l := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    show p.2 * g (F p.1) + ev K g (l.map (fun p => (F p.1, p.2))) =
      p.2 * g (F p.1) + ev K (fun u => g (F u)) l
    rw [ih]

theorem ev_sum (K : FieldStruct) {α ι : Type} [Fintype ι] (w : ι → K.Carrier)
    (h : ι → α → K.Carrier) (l : List (α × K.Carrier)) :
    ev K (fun u => ∑ s, w s * h s u) l = ∑ s, w s * ev K (h s) l := by
  induction l with
  | nil => simp [ev_nil]
  | cons p l ih =>
    simp only [ev_cons, ih, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro s _
    ring

theorem ev_congr (K : FieldStruct) {α : Type} (g g' : α → K.Carrier) (l : List (α × K.Carrier))
    (h : ∀ u, g u = g' u) : ev K g l = ev K g' l := by
  rw [show g = g' from funext h]

theorem ev_zero (K : FieldStruct) {α : Type} (l : List (α × K.Carrier)) :
    ev K (fun _ => 0) l = 0 := by
  induction l with
  | nil => rfl
  | cons p l ih => simp [ev_cons, ih]

theorem ev_sum_form (K : FieldStruct) {α : Type} (g : α → K.Carrier) (l : List (α × K.Carrier)) :
    (l.map (fun p => g p.1 * p.2)).sum = ev K g l := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [List.map_cons, List.sum_cons, ih, ev_cons]
    exact congrArg (fun t => t + ev K g l) (mul_comm _ _)

def tf {k : FieldStruct} {A : KAlg k} {E : FieldExt k} (ι : KAlgHom A E.toKAlg) :
    A.Carrier → E.K.Carrier := ι.toFun

theorem re_ev {k : FieldStruct} (A : KAlg k) (E : FieldExt k) (ι : KAlgHom A E.toKAlg)
    (l : List (A.Carrier × E.K.Carrier)) : rawEvalAt A E ι l = ev E.K (tf ι) l := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨a, c⟩ := p
    exact congrArg (E.K.add (E.K.mul c (ι.toFun a))) ih

theorem tf_add {k : FieldStruct} {A : KAlg k} {E : FieldExt k} (ι : KAlgHom A E.toKAlg)
    (a b : A.Carrier) : tf ι (A.add a b) = tf ι a + tf ι b := ι.map_add a b

theorem tf_mul {k : FieldStruct} {A : KAlg k} {E : FieldExt k} (ι : KAlgHom A E.toKAlg)
    (a b : A.Carrier) : tf ι (A.mul a b) = tf ι a * tf ι b := ι.map_mul a b

theorem tf_zero {k : FieldStruct} {A : KAlg k} {E : FieldExt k} (ι : KAlgHom A E.toKAlg) :
    tf ι A.zero = 0 := ι.map_zero

theorem tf_one {k : FieldStruct} {A : KAlg k} {E : FieldExt k} (ι : KAlgHom A E.toKAlg) :
    tf ι A.one = 1 := ι.map_one

theorem tf_smul {k : FieldStruct} {A : KAlg k} {E : FieldExt k} (ι : KAlgHom A E.toKAlg)
    (r : k.Carrier) (a : A.Carrier) : tf ι (A.smul r a) = E.embed r * tf ι a := ι.map_smul r a

theorem hom_ext {k : FieldStruct} {A B : KAlg k} (f g : KAlgHom A B) (h : f.toFun = g.toFun) :
    f = g := by
  cases f; cases g
  simp only [KAlgHom.mk.injEq]
  exact h

theorem ev_smul {k : FieldStruct} (A : KAlg k) (E : FieldExt k) (g : A.Carrier → E.K.Carrier)
    (c : E.K.Carrier) (l : List (A.Carrier × E.K.Carrier)) :
    ev E.K g (rawTensorSmul A E c l) = c * ev E.K g l := by
  induction l with
  | nil => exact (mul_zero c).symm
  | cons p l ih =>
    show (c * p.2) * g p.1 + ev E.K g (rawTensorSmul A E c l) = c * (p.2 * g p.1 + ev E.K g l)
    rw [ih]; ring

theorem ev_mul_aux {k : FieldStruct} (A : KAlg k) (E : FieldExt k) (g : A.Carrier → E.K.Carrier)
    (hg : ∀ a b, g (A.mul a b) = g a * g b) (a : A.Carrier) (c : E.K.Carrier)
    (l : List (A.Carrier × E.K.Carrier)) :
    ev E.K g (l.map (fun p => (A.mul a p.1, E.K.mul c p.2))) = (c * g a) * ev E.K g l := by
  induction l with
  | nil => exact (mul_zero _).symm
  | cons q l ih =>
    show (c * q.2) * g (A.mul a q.1) + ev E.K g (l.map (fun p => (A.mul a p.1, E.K.mul c p.2))) =
      (c * g a) * (q.2 * g q.1 + ev E.K g l)
    rw [ih, hg]; ring

theorem ev_mul {k : FieldStruct} (A : KAlg k) (E : FieldExt k) (g : A.Carrier → E.K.Carrier)
    (hg : ∀ a b, g (A.mul a b) = g a * g b) (l1 l2 : List (A.Carrier × E.K.Carrier)) :
    ev E.K g (rawTensorMul A E l1 l2) = ev E.K g l1 * ev E.K g l2 := by
  induction l1 with
  | nil => exact (zero_mul _).symm
  | cons p l ih =>
    obtain ⟨a, c⟩ := p
    show ev E.K g (l2.map (fun q => (A.mul a q.1, E.K.mul c q.2)) ++ rawTensorMul A E l l2) =
      (c * g a + ev E.K g l) * ev E.K g l2
    rw [ev_append, ev_mul_aux A E g hg, ih]; ring

theorem cast_bij {α β : Type} (h : β = α) : Function.Bijective (fun z : α => (h ▸ z : β)) := by
  subst h
  exact Function.bijective_id

theorem proj_lemma (K : FieldStruct) (n : ℕ) (g : (Fin n → K.Carrier) → K.Carrier)
    (hadd : ∀ v w, g (v + w) = g v + g w) (hmul : ∀ v w, g (v * w) = g v * g w)
    (hsmul : ∀ (c : K.Carrier) v, g (c • v) = c * g v) (hone : g 1 = 1) :
    ∃ i, ∀ v, g v = v i := by
  let L : (Fin n → K.Carrier) →ₗ[K.Carrier] K.Carrier :=
    { toFun := g, map_add' := hadd, map_smul' := fun c v => hsmul c v }
  have hsum : ∀ v, g v = ∑ i, v i * g (fun j => if i = j then 1 else 0) :=
    fun v => LinearMap.pi_apply_eq_sum_univ L v
  obtain ⟨i, hi⟩ : ∃ i, g (fun j => if i = j then 1 else 0) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h1 := hsum 1
    rw [hone, Finset.sum_eq_zero (fun i _ => by rw [hcon i, mul_zero])] at h1
    exact one_ne_zero h1
  refine ⟨i, fun v => ?_⟩
  have h1 : v * (fun j => if i = j then (1 : K.Carrier) else 0) =
      v i • (fun j => if i = j then (1 : K.Carrier) else 0) := by
    funext j
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  have h2 := hmul v (fun j => if i = j then 1 else 0)
  rw [h1, hsmul] at h2
  exact (mul_right_cancel₀ hi h2).symm

/- TensorRel helpers -/
theorem T_cons {k : FieldStruct} {A : KAlg k} {E : FieldExt k} (p : A.Carrier × E.K.Carrier)
    {l1 l2 : List (A.Carrier × E.K.Carrier)} (h : TensorRel A E l1 l2) :
    TensorRel A E (p :: l1) (p :: l2) :=
  TensorRel.append_congr (TensorRel.refl [p]) h

theorem T_zero {k : FieldStruct} {A : KAlg k} {E : FieldExt k} {β : Type} (G : β → E.K.Carrier)
    (l : List β) : TensorRel A E (l.map (fun p => (A.zero, G p))) [] := by
  induction l with
  | nil => exact TensorRel.refl _
  | cons p l ih => exact TensorRel.append_congr (TensorRel.zero_left (G p)) ih

theorem T_sum {k : FieldStruct} {A : KAlg k} {E : FieldExt k} {β : Type} (f : A.Carrier)
    (G : β → E.K.Carrier) (l : List β) :
    TensorRel A E (l.map (fun p => (f, G p))) [(f, (l.map G).sum)] := by
  induction l with
  | nil => exact TensorRel.symm (TensorRel.zero_right f)
  | cons p l ih =>
    have h1 : TensorRel A E ((f, G p) :: l.map (fun p => (f, G p)))
        [(f, G p), (f, (l.map G).sum)] := T_cons _ ih
    have h2 := TensorRel.add_right (A := A) (E := E) f (G p) (l.map G).sum
    exact TensorRel.trans h1 (TensorRel.symm h2)

theorem T_smul {k : FieldStruct} {A : KAlg k} {E : FieldExt k} {β : Type} (f : A.Carrier)
    (r : β → k.Carrier) (G : β → E.K.Carrier) (l : List β) :
    TensorRel A E (l.map (fun p => (A.smul (r p) f, G p)))
      (l.map (fun p => (f, E.K.mul (E.embed (r p)) (G p)))) := by
  induction l with
  | nil => exact TensorRel.refl _
  | cons p l ih => exact TensorRel.append_congr (TensorRel.smul_mid (r p) f (G p)) ih

theorem T_add {k : FieldStruct} {A : KAlg k} {E : FieldExt k} {β : Type} (F1 F2 : β → A.Carrier)
    (G : β → E.K.Carrier) (l : List β) :
    TensorRel A E (l.map (fun p => (A.add (F1 p) (F2 p), G p)))
      (l.map (fun p => (F1 p, G p)) ++ l.map (fun p => (F2 p, G p))) := by
  induction l with
  | nil => exact TensorRel.refl _
  | cons p l ih =>
    have s1 : TensorRel A E
        ((A.add (F1 p) (F2 p), G p) :: l.map (fun p => (A.add (F1 p) (F2 p), G p)))
        ((F1 p, G p) :: (F2 p, G p) ::
          (l.map (fun p => (F1 p, G p)) ++ l.map (fun p => (F2 p, G p)))) :=
      TensorRel.append_congr (TensorRel.add_left (F1 p) (F2 p) (G p)) ih
    have s2 : TensorRel A E
        ((F2 p, G p) :: (l.map (fun p => (F1 p, G p)) ++ l.map (fun p => (F2 p, G p))))
        (l.map (fun p => (F1 p, G p)) ++ (F2 p, G p) :: l.map (fun p => (F2 p, G p))) := by
      have h := TensorRel.append_congr
        (TensorRel.append_comm (A := A) (E := E) [(F2 p, G p)] (l.map (fun p => (F1 p, G p))))
        (TensorRel.refl (l.map (fun p => (F2 p, G p))))
      simp only [List.append_assoc] at h
      exact h
    exact TensorRel.trans s1 (T_cons _ s2)

/- KAlg basics -/
theorem A_add_zero {k : FieldStruct} (A : KAlg k) (a : A.Carrier) : A.add a A.zero = a := by
  rw [A.add_comm]; exact A.zero_add a

theorem A_self {k : FieldStruct} (A : KAlg k) (a : A.Carrier) (h : A.add a a = a) :
    a = A.zero := by
  have h2 := congrArg (A.add (A.neg a)) h
  rw [← A.add_assoc, A.add_left_neg, A.zero_add] at h2
  exact h2

theorem A_smul_zero {k : FieldStruct} (A : KAlg k) (t : k.Carrier) :
    A.smul t A.zero = A.zero :=
  A_self A _ (by rw [← A.smul_add, A.zero_add])

theorem A_zero_smul {k : FieldStruct} (A : KAlg k) (a : A.Carrier) :
    A.smul k.zero a = A.zero :=
  A_self A _ (by rw [← A.add_smul, k.zero_add])

/- Galois basics -/
theorem act0 {k : FieldStruct} (E : GaloisExt k) (σ : Fin E.G.order) : E.act σ 0 = 0 :=
  E.act_zero σ

theorem actadd {k : FieldStruct} (E : GaloisExt k) (σ : Fin E.G.order) (x y : E.K.Carrier) :
    E.act σ (x + y) = E.act σ x + E.act σ y := E.act_add σ x y

theorem actmul {k : FieldStruct} (E : GaloisExt k) (σ : Fin E.G.order) (x y : E.K.Carrier) :
    E.act σ (x * y) = E.act σ x * E.act σ y := E.act_mul_val σ x y

def actRH {k : FieldStruct} (E : GaloisExt k) (σ : Fin E.G.order) :
    E.K.Carrier →+* E.K.Carrier :=
  { toFun := E.act σ
    map_one' := E.act_one_val σ
    map_mul' := E.act_mul_val σ
    map_zero' := E.act_zero σ
    map_add' := E.act_add σ }

theorem actsum {k : FieldStruct} (E : GaloisExt k) {ι : Type} (s : Finset ι)
    (σ : Fin E.G.order) (f : ι → E.K.Carrier) :
    E.act σ (∑ i ∈ s, f i) = ∑ i ∈ s, E.act σ (f i) :=
  map_sum (actRH E σ) f s

theorem actinv {k : FieldStruct} (E : GaloisExt k) (σ : Fin E.G.order) (x : E.K.Carrier) :
    E.act σ x⁻¹ = (E.act σ x)⁻¹ := map_inv₀ (actRH E σ) x

abbrev grp (G : FinGroup) : Group (Fin G.order) :=
  @Group.ofLeftAxioms (Fin G.order) ⟨G.mul⟩ ⟨G.inv⟩ ⟨G.one⟩ G.mul_assoc G.one_mul G.mul_left_inv

theorem G_right_inv (G : FinGroup) (a : Fin G.order) : G.mul a (G.inv a) = G.one :=
  @mul_inv_cancel (Fin G.order) (grp G) a

theorem G_key (G : FinGroup) (τ σ : Fin G.order) :
    G.mul (G.inv (G.mul τ σ)) τ = G.inv σ := by
  have h1 : G.mul (G.mul (G.inv (G.mul τ σ)) τ) (G.mul σ (G.inv σ)) = G.inv σ := by
    rw [← G.mul_assoc, G.mul_assoc (G.inv (G.mul τ σ)) τ σ, G.mul_left_inv, G.one_mul]
  rw [G_right_inv, G.mul_one] at h1
  exact h1

theorem G_inv_one (G : FinGroup) : G.inv G.one = G.one := by
  have h := G.mul_left_inv G.one
  rw [G.mul_one] at h
  exact h

def lmul (G : FinGroup) (τ : Fin G.order) : Fin G.order ≃ Fin G.order where
  toFun := G.mul τ
  invFun := G.mul (G.inv τ)
  left_inv := fun σ => by
    show G.mul (G.inv τ) (G.mul τ σ) = σ
    rw [← G.mul_assoc, G.mul_left_inv, G.one_mul]
  right_inv := fun σ => by
    show G.mul τ (G.mul (G.inv τ) σ) = σ
    rw [← G.mul_assoc, G_right_inv, G.one_mul]

theorem act_inv_cancel {k : FieldStruct} (E : GaloisExt k) (σ : Fin E.G.order)
    (y : E.K.Carrier) : E.act σ (E.act (E.G.inv σ) y) = y := by
  rw [← E.act_mul, G_right_inv, E.act_one]

def tr {k : FieldStruct} (E : GaloisExt k) (y : E.K.Carrier) : E.K.Carrier :=
  ∑ σ : Fin E.G.order, E.act σ y

theorem tr_fixed {k : FieldStruct} (E : GaloisExt k) (τ : Fin E.G.order) (y : E.K.Carrier) :
    E.act τ (tr E y) = tr E y := by
  unfold tr
  rw [actsum]
  exact Fintype.sum_equiv (lmul E.G τ) (fun σ => E.act τ (E.act σ y)) (fun σ => E.act σ y)
    (fun σ => (E.act_mul τ σ y).symm)

noncomputable def trk {k : FieldStruct} (E : GaloisExt k) (y : E.K.Carrier) : k.Carrier :=
  Classical.choose (E.fixed_field (tr E y) (fun σ => tr_fixed E σ y))

theorem trk_spec {k : FieldStruct} (E : GaloisExt k) (y : E.K.Carrier) :
    E.embed (trk E y) = tr E y :=
  Classical.choose_spec (E.fixed_field (tr E y) (fun σ => tr_fixed E σ y))

def embRH {k : FieldStruct} (E : GaloisExt k) : k.Carrier →+* E.K.Carrier :=
  { toFun := E.embed
    map_one' := E.embed_one
    map_mul' := E.embed_mul
    map_zero' := E.embed_zero
    map_add' := E.embed_add }

theorem emb_inj {k : FieldStruct} (E : GaloisExt k) {r r' : k.Carrier}
    (h : E.embed r = E.embed r') : r = r' := (embRH E).injective h

theorem tr_add {k : FieldStruct} (E : GaloisExt k) (u v : E.K.Carrier) :
    tr E (u + v) = tr E u + tr E v := by
  unfold tr
  simp only [actadd, Finset.sum_add_distrib]

theorem tr_zero {k : FieldStruct} (E : GaloisExt k) : tr E 0 = 0 := by
  unfold tr
  simp only [act0, Finset.sum_const_zero]

theorem tr_mul {k : FieldStruct} (E : GaloisExt k) (u v : E.K.Carrier) :
    tr E (u * v) = ∑ σ : Fin E.G.order, E.act σ u * E.act σ v := by
  unfold tr
  simp only [actmul]

theorem tr_emb {k : FieldStruct} (E : GaloisExt k) (r : k.Carrier) (u : E.K.Carrier) :
    tr E (E.embed r * u) = E.embed r * tr E u := by
  unfold tr
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [actmul, E.act_embed]

theorem trk_add {k : FieldStruct} (E : GaloisExt k) (u v : E.K.Carrier) :
    trk E (u + v) = k.add (trk E u) (trk E v) := by
  apply emb_inj E
  rw [trk_spec, tr_add, ← trk_spec E u, ← trk_spec E v]
  exact (E.embed_add _ _).symm

theorem trk_zero {k : FieldStruct} (E : GaloisExt k) : trk E 0 = k.zero := by
  apply emb_inj E
  rw [trk_spec, tr_zero]
  exact E.embed_zero.symm

theorem trk_emb {k : FieldStruct} (E : GaloisExt k) (r : k.Carrier) (u : E.K.Carrier) :
    trk E (E.embed r * u) = k.mul r (trk E u) := by
  apply emb_inj E
  rw [trk_spec, tr_emb, ← trk_spec E u]
  exact (E.embed_mul _ _).symm

theorem trk_one {k : FieldStruct} (E : GaloisExt k) {x0 : E.K.Carrier} (h : tr E x0 = 1) :
    trk E x0 = k.one := by
  apply emb_inj E
  rw [trk_spec, h]
  exact E.embed_one.symm

theorem split_spec {k : FieldStruct} (E : GaloisExt k) :
    ∃ l0 : List (E.K.Carrier × E.K.Carrier),
      ∀ w : Fin E.G.order → E.K.Carrier,
        ev E.K (fun u => ∑ σ : Fin E.G.order, w σ * E.act σ u) l0 = w E.G.one := by
  obtain ⟨z, hz⟩ := E.galois_split (fun σ => if σ = E.G.one then 1 else 0)
  obtain ⟨l0, rfl⟩ := Quot.exists_rep z
  refine ⟨l0, fun w => ?_⟩
  rw [ev_sum]
  have h : ∀ σ, ev E.K (E.act σ) l0 = if σ = E.G.one then 1 else 0 := fun σ =>
    (re_ev E.toKAlg E.toFieldExt (E.actHom σ) l0).symm.trans (hz σ)
  simp only [h, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem exists_tr_one {k : FieldStruct} (E : GaloisExt k) : ∃ x0 : E.K.Carrier, tr E x0 = 1 := by
  obtain ⟨l0, hl0⟩ := split_spec E
  have hne : ∃ x, tr E x ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h1 : ev E.K (fun u => ∑ σ : Fin E.G.order, E.act σ 1 * E.act σ u) l0 =
        E.act E.G.one 1 := hl0 (fun σ => E.act σ 1)
    have h2 : ev E.K (fun u => ∑ σ : Fin E.G.order, E.act σ 1 * E.act σ u) l0 = 0 :=
      (ev_congr E.K _ (fun _ => 0) l0 (fun u => by
        show ∑ σ : Fin E.G.order, E.act σ 1 * E.act σ u = 0
        rw [← tr_mul]; exact hcon _)).trans (ev_zero E.K l0)
    rw [h2, E.act_one] at h1
    exact zero_ne_one h1
  obtain ⟨x, hx⟩ := hne
  refine ⟨x * (tr E x)⁻¹, ?_⟩
  rw [tr_mul]
  have h3 : ∀ σ, E.act σ (tr E x)⁻¹ = (tr E x)⁻¹ := fun σ => by rw [actinv, tr_fixed]
  simp only [h3]
  rw [← Finset.sum_mul]
  exact mul_inv_cancel₀ hx

/- the trace retraction -/
noncomputable def retr {k : FieldStruct} (E : GaloisExt k) (A : KAlg k) (x0 : E.K.Carrier) :
    List (A.Carrier × E.K.Carrier) → A.Carrier
  | [] => A.zero
  | p :: l => A.add (A.smul (trk E (p.2 * x0)) p.1) (retr E A x0 l)

theorem retr_append {k : FieldStruct} (E : GaloisExt k) (A : KAlg k) (x0 : E.K.Carrier)
    (u v : List (A.Carrier × E.K.Carrier)) :
    retr E A x0 (u ++ v) = A.add (retr E A x0 u) (retr E A x0 v) := by
  induction u with
  | nil => exact (A.zero_add _).symm
  | cons p u ih =>
    show A.add (A.smul (trk E (p.2 * x0)) p.1) (retr E A x0 (u ++ v)) =
      A.add (A.add (A.smul (trk E (p.2 * x0)) p.1) (retr E A x0 u)) (retr E A x0 v)
    rw [ih, A.add_assoc]

theorem retr_rel {k : FieldStruct} (E : GaloisExt k) (A : KAlg k) (x0 : E.K.Carrier)
    {l1 l2 : List (A.Carrier × E.K.Carrier)} (h : TensorRel A E.toFieldExt l1 l2) :
    retr E A x0 l1 = retr E A x0 l2 := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | append_congr _ _ ih1 ih2 => rw [retr_append, retr_append, ih1, ih2]
  | append_comm u v => rw [retr_append, retr_append, A.add_comm]
  | add_left a1 a2 c =>
    show A.add (A.smul (trk E (c * x0)) (A.add a1 a2)) A.zero =
      A.add (A.smul (trk E (c * x0)) a1) (A.add (A.smul (trk E (c * x0)) a2) A.zero)
    rw [A.smul_add, A.add_assoc]
  | add_right a c1 c2 =>
    show A.add (A.smul (trk E ((c1 + c2) * x0)) a) A.zero =
      A.add (A.smul (trk E (c1 * x0)) a) (A.add (A.smul (trk E (c2 * x0)) a) A.zero)
    rw [add_mul, trk_add, A.add_smul, A.add_assoc]
  | zero_left c =>
    show A.add (A.smul (trk E (c * x0)) A.zero) A.zero = A.zero
    rw [A_smul_zero, A.zero_add]
  | zero_right a =>
    show A.add (A.smul (trk E (0 * x0)) a) A.zero = A.zero
    rw [zero_mul, trk_zero, A_zero_smul, A.zero_add]
  | smul_mid r a c =>
    show A.add (A.smul (trk E (c * x0)) (A.smul r a)) A.zero =
      A.add (A.smul (trk E (E.embed r * c * x0)) a) A.zero
    rw [mul_assoc, trk_emb, k.mul_comm, A.smul_mul_assoc]

theorem ev_act {k : FieldStruct} (E : GaloisExt k) (A : KAlg k) (ι : KAlgHom A E.toKAlg)
    (σ : Fin E.G.order) (l : List (A.Carrier × E.K.Carrier)) :
    ev E.K (tf ι) (rawTensorAct A E σ l) =
      E.act σ (ev E.K (tf (piAction E A (E.G.inv σ) ι)) l) := by
  induction l with
  | nil => exact (act0 E σ).symm
  | cons p l ih =>
    show E.act σ p.2 * tf ι p.1 + ev E.K (tf ι) (rawTensorAct A E σ l) =
      E.act σ (p.2 * E.act (E.G.inv σ) (tf ι p.1) + ev E.K (tf (piAction E A (E.G.inv σ) ι)) l)
    rw [actadd, actmul, act_inv_cancel, ih]

theorem retr_tf {k : FieldStruct} (E : GaloisExt k) (A : KAlg k) (x0 : E.K.Carrier)
    (ι : KAlgHom A E.toKAlg) (l : List (A.Carrier × E.K.Carrier)) :
    tf ι (retr E A x0 l) =
      ∑ σ : Fin E.G.order, E.act σ x0 * ev E.K (tf ι) (rawTensorAct A E σ l) := by
  induction l with
  | nil =>
    show tf ι A.zero = ∑ σ : Fin E.G.order, E.act σ x0 * (0 : E.K.Carrier)
    rw [tf_zero]; simp
  | cons p l ih =>
    show tf ι (A.add (A.smul (trk E (p.2 * x0)) p.1) (retr E A x0 l)) =
      ∑ σ : Fin E.G.order, E.act σ x0 *
        (E.act σ p.2 * tf ι p.1 + ev E.K (tf ι) (rawTensorAct A E σ l))
    rw [tf_add, tf_smul, trk_spec, ih, tr_mul]
    simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro σ _
    ring

/- compatibility data and the core comparison -/
structure Compat {k : FieldStruct} (E : GaloisExt k) (A : KAlg k) (n : ℕ)
    (s : BaseChangeCarrier A E.toFieldExt → Fin n → E.K.Carrier) : Prop where
  bij : Function.Bijective s
  zero : s (Quot.mk (TensorRel A E.toFieldExt) []) = fun _ => 0
  one : s (Quot.mk (TensorRel A E.toFieldExt) [(A.one, E.K.one)]) = fun _ => 1
  add : ∀ l1 l2, s (Quot.mk (TensorRel A E.toFieldExt) (l1 ++ l2)) =
    fun i => s (Quot.mk (TensorRel A E.toFieldExt) l1) i + s (Quot.mk (TensorRel A E.toFieldExt) l2) i
  mul : ∀ l1 l2, s (Quot.mk (TensorRel A E.toFieldExt) (rawTensorMul A E.toFieldExt l1 l2)) =
    fun i => s (Quot.mk (TensorRel A E.toFieldExt) l1) i * s (Quot.mk (TensorRel A E.toFieldExt) l2) i
  smul : ∀ c l, s (Quot.mk (TensorRel A E.toFieldExt) (rawTensorSmul A E.toFieldExt c l)) =
    fun i => c * s (Quot.mk (TensorRel A E.toFieldExt) l) i

theorem core {k : FieldStruct} (E : GaloisExt k) (A : KAlg k) (n : ℕ)
    (s : BaseChangeCarrier A E.toFieldExt → Fin n → E.K.Carrier) (hC : Compat E A n s) :
    ∃ χ : Fin n → KAlgHom A E.toKAlg, Function.Bijective χ ∧
      ∀ l i, rawEvalAt A E.toFieldExt (χ i) l = s (Quot.mk (TensorRel A E.toFieldExt) l) i := by
  let χ : Fin n → KAlgHom A E.toKAlg := fun i =>
    { toFun := fun a => s (Quot.mk (TensorRel A E.toFieldExt) [(a, E.K.one)]) i
      map_zero :=
        (congrArg (fun z => s z i)
          (Quot.sound (TensorRel.zero_left (A := A) (E := E.toFieldExt) E.K.one))).trans
          (congrFun hC.zero i)
      map_one := congrFun hC.one i
      map_add := fun a b =>
        (congrArg (fun z => s z i)
          (Quot.sound (TensorRel.add_left (A := A) (E := E.toFieldExt) a b E.K.one))).trans
          (congrFun (hC.add [(a, E.K.one)] [(b, E.K.one)]) i)
      map_mul := fun a b => by
        have h := congrFun (hC.mul [(a, E.K.one)] [(b, E.K.one)]) i
        have h11 : E.K.mul E.K.one E.K.one = E.K.one := E.K.one_mul _
        change s (Quot.mk _ [(A.mul a b, E.K.mul E.K.one E.K.one)]) i = _ at h
        rw [h11] at h
        exact h
      map_smul := fun r a =>
        (congrArg (fun z => s z i)
          (Quot.sound (TensorRel.smul_mid (A := A) (E := E.toFieldExt) r a E.K.one))).trans
          (congrFun (hC.smul (E.embed r) [(a, E.K.one)]) i) }
  have hχ : ∀ l i, rawEvalAt A E.toFieldExt (χ i) l =
      s (Quot.mk (TensorRel A E.toFieldExt) l) i := by
    intro l i
    induction l with
    | nil => exact (congrFun hC.zero i).symm
    | cons p l ih =>
      obtain ⟨a, c⟩ := p
      have h2 := congrFun (hC.smul c [(a, E.K.one)]) i
      change s (Quot.mk _ [(a, E.K.mul c E.K.one)]) i =
        c * s (Quot.mk _ [(a, E.K.one)]) i at h2
      rw [show E.K.mul c E.K.one = c from mul_one c] at h2
      have h3 := congrFun (hC.add [(a, c)] l) i
      change s (Quot.mk _ ((a, c) :: l)) i = s (Quot.mk _ [(a, c)]) i + s (Quot.mk _ l) i at h3
      have h4 : s (Quot.mk (TensorRel A E.toFieldExt) ((a, c) :: l)) i =
          c * s (Quot.mk (TensorRel A E.toFieldExt) [(a, E.K.one)]) i +
            rawEvalAt A E.toFieldExt (χ i) l := by
        rw [h3, h2, ih]
      exact h4.symm
  refine ⟨χ, ⟨?_, ?_⟩, hχ⟩
  · intro i j hij
    obtain ⟨z, hz⟩ := hC.bij.2 (fun m => if m = i then 1 else 0)
    obtain ⟨l, rfl⟩ := Quot.exists_rep z
    have h1 := hχ l i
    rw [hij, hχ l j, hz] at h1
    by_contra hne
    simp [Ne.symm hne] at h1
  · intro ι
    let e := Equiv.ofBijective s hC.bij
    let g : (Fin n → E.K.Carrier) → E.K.Carrier :=
      fun v => evalAtTensor A E.toFieldExt ι (e.symm v)
    have hg : ∀ l, g (s (Quot.mk (TensorRel A E.toFieldExt) l)) = ev E.K (tf ι) l := by
      intro l
      exact (congrArg (evalAtTensor A E.toFieldExt ι)
        (e.symm_apply_apply (Quot.mk (TensorRel A E.toFieldExt) l))).trans
        (re_ev A E.toFieldExt ι l)
    have hrep : ∀ v : Fin n → E.K.Carrier,
        ∃ l, s (Quot.mk (TensorRel A E.toFieldExt) l) = v := by
      intro v
      obtain ⟨z, hz⟩ := hC.bij.2 v
      obtain ⟨l, rfl⟩ := Quot.exists_rep z
      exact ⟨l, hz⟩
    obtain ⟨i, hi⟩ := proj_lemma E.K n g
      (by
        intro v w
        obtain ⟨l1, rfl⟩ := hrep v
        obtain ⟨l2, rfl⟩ := hrep w
        have h5 : s (Quot.mk (TensorRel A E.toFieldExt) l1) +
            s (Quot.mk (TensorRel A E.toFieldExt) l2) =
            s (Quot.mk (TensorRel A E.toFieldExt) (l1 ++ l2)) := (hC.add l1 l2).symm
        rw [h5, hg, hg, hg, ev_append])
      (by
        intro v w
        obtain ⟨l1, rfl⟩ := hrep v
        obtain ⟨l2, rfl⟩ := hrep w
        have h5 : s (Quot.mk (TensorRel A E.toFieldExt) l1) *
            s (Quot.mk (TensorRel A E.toFieldExt) l2) =
            s (Quot.mk (TensorRel A E.toFieldExt) (rawTensorMul A E.toFieldExt l1 l2)) :=
          (hC.mul l1 l2).symm
        rw [h5, hg, hg, hg, ev_mul A E.toFieldExt (tf ι) (tf_mul ι)])
      (by
        intro c v
        obtain ⟨l1, rfl⟩ := hrep v
        have h5 : c • s (Quot.mk (TensorRel A E.toFieldExt) l1) =
            s (Quot.mk (TensorRel A E.toFieldExt) (rawTensorSmul A E.toFieldExt c l1)) :=
          (hC.smul c l1).symm
        rw [h5, hg, hg, ev_smul])
      (by
        have h5 : (1 : Fin n → E.K.Carrier) =
            s (Quot.mk (TensorRel A E.toFieldExt) [(A.one, E.K.one)]) := hC.one.symm
        rw [h5, hg]
        show E.K.one * tf ι A.one + 0 = 1
        rw [tf_one]
        simp [fone])
    refine ⟨i, ?_⟩
    apply hom_ext
    funext a
    have h6 := hi (s (Quot.mk (TensorRel A E.toFieldExt) [(a, E.K.one)]))
    rw [hg] at h6
    show s (Quot.mk (TensorRel A E.toFieldExt) [(a, E.K.one)]) i = ι.toFun a
    rw [← h6]
    show E.K.one * ι.toFun a + 0 = ι.toFun a
    simp [fone]

/- Part 2 pieces -/
theorem phi_bij {k : FieldStruct} (E : GaloisExt k) (A : KAlg k) (n : ℕ)
    (s : BaseChangeCarrier A E.toFieldExt → Fin n → E.K.Carrier) (hs : Function.Bijective s)
    (χ : Fin n → KAlgHom A E.toKAlg) (hχb : Function.Bijective χ)
    (hχ : ∀ l i, rawEvalAt A E.toFieldExt (χ i) l = s (Quot.mk (TensorRel A E.toFieldExt) l) i) :
    IsBijective (evalComparison E A) := by
  constructor
  · intro z1 z2 h
    obtain ⟨l1, rfl⟩ := Quot.exists_rep z1
    obtain ⟨l2, rfl⟩ := Quot.exists_rep z2
    apply hs.1
    funext i
    have h1 : rawEvalAt A E.toFieldExt (χ i) l1 = rawEvalAt A E.toFieldExt (χ i) l2 :=
      congrFun h (χ i)
    rw [hχ, hχ] at h1
    exact h1
  · intro F
    obtain ⟨z, hz⟩ := hs.2 (fun i => F (χ i))
    obtain ⟨l, rfl⟩ := Quot.exists_rep z
    refine ⟨Quot.mk (TensorRel A E.toFieldExt) l, ?_⟩
    funext ι
    obtain ⟨i, rfl⟩ := hχb.2 ι
    have h1 : rawEvalAt A E.toFieldExt (χ i) l = F (χ i) := by
      rw [hχ]
      exact congrFun hz i
    exact h1

theorem phi_equiv {k : FieldStruct} (E : GaloisExt k) (A : KAlg k) (σ : Fin E.G.order)
    (l : List (A.Carrier × E.K.Carrier)) :
    evalComparison E A (Quot.mk (TensorRel A E.toFieldExt) (rawTensorAct A E σ l)) =
    semilinAction E (KAlgHom A E.toKAlg) (piAction E A) σ
      (evalComparison E A (Quot.mk (TensorRel A E.toFieldExt) l)) := by
  funext ι
  show rawEvalAt A E.toFieldExt ι (rawTensorAct A E σ l) =
    E.act σ (rawEvalAt A E.toFieldExt (piAction E A (E.G.inv σ) ι) l)
  rw [re_ev, re_ev, ev_act]

theorem phi_nat {k : FieldStruct} (E : GaloisExt k) (A B : KAlg k) (f : KAlgHom A B)
    (l : List (A.Carrier × E.K.Carrier)) (ι : KAlgHom B E.toKAlg) :
    evalComparison E B
      (Quot.mk (TensorRel B E.toFieldExt) (l.map (fun p => (f.toFun p.1, p.2)))) ι =
    evalComparison E A (Quot.mk (TensorRel A E.toFieldExt) l) (KAlgHom.comp ι f) := by
  show rawEvalAt B E.toFieldExt ι (l.map (fun p => (f.toFun p.1, p.2))) =
    rawEvalAt A E.toFieldExt (KAlgHom.comp ι f) l
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨a, c⟩ := p
    exact congrArg (E.K.add (E.K.mul c (ι.toFun (f.toFun a)))) ih

theorem recon_bij {k : FieldStruct} (E : GaloisExt k) (A : KAlg k)
    (hΦ : IsBijective (evalComparison E A)) : IsBijective (reconMap E A).toFun := by
  obtain ⟨x0, hx0⟩ := exists_tr_one E
  constructor
  · intro a b h
    have h1 : ∀ ι : KAlgHom A E.toKAlg, ι.toFun a = ι.toFun b :=
      fun ι => congrFun (congrArg Subtype.val h) ι
    have h2 : (Quot.mk (TensorRel A E.toFieldExt) [(a, E.K.one)] :
        BaseChangeCarrier A E.toFieldExt) = Quot.mk (TensorRel A E.toFieldExt) [(b, E.K.one)] := by
      apply hΦ.1
      funext ι
      show E.K.add (E.K.mul E.K.one (ι.toFun a)) E.K.zero =
        E.K.add (E.K.mul E.K.one (ι.toFun b)) E.K.zero
      rw [h1 ι]
    have h3 := congrArg (Quot.lift (retr E A x0) (fun _ _ h => retr_rel E A x0 h)) h2
    change A.add (A.smul (trk E (E.K.one * x0)) a) A.zero =
      A.add (A.smul (trk E (E.K.one * x0)) b) A.zero at h3
    rw [show E.K.one * x0 = x0 from one_mul x0, trk_one E hx0, A.smul_one, A.smul_one,
      A_add_zero, A_add_zero] at h3
    exact h3
  · intro F
    obtain ⟨F, hF⟩ := F
    obtain ⟨z, hz⟩ := hΦ.2 F
    obtain ⟨l, rfl⟩ := Quot.exists_rep z
    refine ⟨retr E A x0 l, ?_⟩
    apply Subtype.ext
    funext ι
    show tf ι (retr E A x0 l) = F ι
    rw [retr_tf]
    have h1 : ∀ σ, ev E.K (tf ι) (rawTensorAct A E σ l) = F ι := by
      intro σ
      rw [ev_act]
      have h2 : ev E.K (tf (piAction E A (E.G.inv σ) ι)) l = F (piAction E A (E.G.inv σ) ι) :=
        (re_ev A E.toFieldExt (piAction E A (E.G.inv σ) ι) l).symm.trans (congrFun hz _)
      rw [h2, hF, act_inv_cancel]
    simp only [h1]
    rw [← Finset.sum_mul]
    show tr E x0 * F ι = F ι
    rw [hx0, one_mul]

theorem compat_of_split {k : FieldStruct} (E : GaloisExt k) (S : SplitEtaleAlg E) :
    Compat E S.alg S.deg (fun z => S.splitIso.hom.toFun (S.bc.carrier_eq ▸ z)) where
  bij := by
    have h1 : Function.Bijective S.splitIso.hom.toFun :=
      ⟨fun a b h => by
          have h2 := congrArg S.splitIso.inv.toFun h
          rw [S.splitIso.inv_hom, S.splitIso.inv_hom] at h2
          exact h2,
       fun b => ⟨S.splitIso.inv.toFun b, S.splitIso.hom_inv b⟩⟩
    exact h1.comp (cast_bij S.bc.carrier_eq)
  zero := (congrArg S.splitIso.hom.toFun S.bc.zero_eq).symm.trans S.splitIso.hom.map_zero
  one := (congrArg S.splitIso.hom.toFun S.bc.one_eq).symm.trans S.splitIso.hom.map_one
  add := fun l1 l2 =>
    (congrArg S.splitIso.hom.toFun (S.bc.add_eq l1 l2)).symm.trans (S.splitIso.hom.map_add _ _)
  mul := fun l1 l2 =>
    (congrArg S.splitIso.hom.toFun (S.bc.mul_eq l1 l2)).symm.trans (S.splitIso.hom.map_mul _ _)
  smul := fun c l =>
    (congrArg S.splitIso.hom.toFun (S.bc.smul_eq c l)).symm.trans (S.splitIso.hom.map_smul _ _)

/- Part 3 pieces -/
def evX {k : FieldStruct} (E : GaloisExt k) (X : FinGSet E.G) (x : Fin X.size) :
    KAlgHom (MapGAlg E (Fin X.size) X.act) E.toKAlg :=
  { toFun := fun f => f.val x
    map_zero := rfl
    map_one := rfl
    map_add := fun _ _ => rfl
    map_mul := fun _ _ => rfl
    map_smul := fun _ _ => rfl }

def pv {k : FieldStruct} (E : GaloisExt k) (X : FinGSet E.G) (x : Fin X.size) :
    (MapGAlg E (Fin X.size) X.act).Carrier → E.K.Carrier := fun f => f.val x

def avgF {k : FieldStruct} (E : GaloisExt k) (X : FinGSet E.G) (φ : Fin X.size → E.K.Carrier)
    (u : E.K.Carrier) : (MapGAlg E (Fin X.size) X.act).Carrier :=
  ⟨fun x => ∑ σ : Fin E.G.order, E.act σ (u * φ (X.act (E.G.inv σ) x)), by
    intro τ x
    show ∑ σ : Fin E.G.order, E.act σ (u * φ (X.act (E.G.inv σ) (X.act τ x))) =
      E.act τ (∑ σ : Fin E.G.order, E.act σ (u * φ (X.act (E.G.inv σ) x)))
    rw [actsum]
    exact (Fintype.sum_equiv (lmul E.G τ)
      (fun σ => E.act τ (E.act σ (u * φ (X.act (E.G.inv σ) x))))
      (fun σ => E.act σ (u * φ (X.act (E.G.inv σ) (X.act τ x))))
      (fun σ => by
        show E.act τ (E.act σ (u * φ (X.act (E.G.inv σ) x))) =
          E.act (E.G.mul τ σ) (u * φ (X.act (E.G.inv (E.G.mul τ σ)) (X.act τ x)))
        rw [← X.act_mul, G_key, E.act_mul])).symm⟩

theorem avg_zero {k : FieldStruct} (E : GaloisExt k) (X : FinGSet E.G) :
    avgF E X (fun _ => 0) = fun _ => (MapGAlg E (Fin X.size) X.act).zero := by
  funext u
  apply Subtype.ext
  funext x
  show ∑ σ : Fin E.G.order, E.act σ (u * 0) = 0
  simp only [mul_zero, act0, Finset.sum_const_zero]

theorem avg_add {k : FieldStruct} (E : GaloisExt k) (X : FinGSet E.G)
    (φ ψ : Fin X.size → E.K.Carrier) :
    avgF E X (fun x => φ x + ψ x) =
      fun u => (MapGAlg E (Fin X.size) X.act).add (avgF E X φ u) (avgF E X ψ u) := by
  funext u
  apply Subtype.ext
  funext x
  show ∑ σ : Fin E.G.order,
      E.act σ (u * (φ (X.act (E.G.inv σ) x) + ψ (X.act (E.G.inv σ) x))) =
    (∑ σ : Fin E.G.order, E.act σ (u * φ (X.act (E.G.inv σ) x))) +
      ∑ σ : Fin E.G.order, E.act σ (u * ψ (X.act (E.G.inv σ) x))
  simp only [mul_add, actadd, Finset.sum_add_distrib]

theorem avg_smul {k : FieldStruct} (E : GaloisExt k) (X : FinGSet E.G) (c : E.K.Carrier)
    (f : (MapGAlg E (Fin X.size) X.act).Carrier) :
    avgF E X (fun x => c * pv E X x f) =
      fun u => (MapGAlg E (Fin X.size) X.act).smul (trk E (u * c)) f := by
  funext u
  apply Subtype.ext
  funext x
  show ∑ σ : Fin E.G.order, E.act σ (u * (c * f.val (X.act (E.G.inv σ) x))) =
    E.embed (trk E (u * c)) * f.val x
  rw [trk_spec]
  unfold tr
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro σ _
  rw [← mul_assoc, actmul, ← f.property σ, ← X.act_mul, G_right_inv, X.act_one]

theorem psi_avg {k : FieldStruct} (E : GaloisExt k) (X : FinGSet E.G)
    (l0 : List (E.K.Carrier × E.K.Carrier))
    (hl0 : ∀ w : Fin E.G.order → E.K.Carrier,
      ev E.K (fun u => ∑ σ : Fin E.G.order, w σ * E.act σ u) l0 = w E.G.one)
    (φ : Fin X.size → E.K.Carrier) (x : Fin X.size) :
    ev E.K (pv E X x) (l0.map (fun p => (avgF E X φ p.1, p.2))) = φ x := by
  rw [ev_map E.K (pv E X x) (avgF E X φ) l0]
  have h : ev E.K (fun u => ∑ σ : Fin E.G.order,
      E.act σ (φ (X.act (E.G.inv σ) x)) * E.act σ u) l0 =
      E.act E.G.one (φ (X.act (E.G.inv E.G.one) x)) :=
    hl0 (fun σ => E.act σ (φ (X.act (E.G.inv σ) x)))
  rw [G_inv_one, X.act_one, E.act_one] at h
  refine Eq.trans ?_ h
  apply ev_congr
  intro u
  show ∑ σ : Fin E.G.order, E.act σ (u * φ (X.act (E.G.inv σ) x)) =
    ∑ σ : Fin E.G.order, E.act σ (φ (X.act (E.G.inv σ) x)) * E.act σ u
  apply Finset.sum_congr rfl
  intro σ _
  rw [actmul]
  exact mul_comm _ _

theorem tensor_norm {k : FieldStruct} (E : GaloisExt k) (X : FinGSet E.G)
    (l0 : List (E.K.Carrier × E.K.Carrier))
    (hl0 : ∀ w : Fin E.G.order → E.K.Carrier,
      ev E.K (fun u => ∑ σ : Fin E.G.order, w σ * E.act σ u) l0 = w E.G.one)
    (l : List ((MapGAlg E (Fin X.size) X.act).Carrier × E.K.Carrier)) :
    TensorRel (MapGAlg E (Fin X.size) X.act) E.toFieldExt l
      (l0.map (fun p => (avgF E X (fun x => ev E.K (pv E X x) l) p.1, p.2))) := by
  induction l with
  | nil =>
    show TensorRel (MapGAlg E (Fin X.size) X.act) E.toFieldExt []
      (l0.map (fun p => (avgF E X (fun _ => 0) p.1, p.2)))
    rw [avg_zero]
    exact TensorRel.symm (T_zero (fun p => p.2) l0)
  | cons q l ih =>
    obtain ⟨f, c⟩ := q
    show TensorRel (MapGAlg E (Fin X.size) X.act) E.toFieldExt ((f, c) :: l)
      (l0.map (fun p =>
        (avgF E X (fun x => c * pv E X x f + ev E.K (pv E X x) l) p.1, p.2)))
    rw [avg_add E X (fun x => c * pv E X x f) (fun x => ev E.K (pv E X x) l)]
    have h1 : TensorRel (MapGAlg E (Fin X.size) X.act) E.toFieldExt [(f, c)]
        (l0.map (fun p => (avgF E X (fun x => c * pv E X x f) p.1, p.2))) := by
      rw [avg_smul]
      have s1 := T_smul (A := MapGAlg E (Fin X.size) X.act) (E := E.toFieldExt) f
        (fun p : E.K.Carrier × E.K.Carrier => trk E (p.1 * c)) (fun p => p.2) l0
      have s2 := T_sum (A := MapGAlg E (Fin X.size) X.act) (E := E.toFieldExt) f
        (fun p : E.K.Carrier × E.K.Carrier => E.K.mul (E.embed (trk E (p.1 * c))) p.2) l0
      have h5 : (l0.map (fun p : E.K.Carrier × E.K.Carrier =>
          E.K.mul (E.embed (trk E (p.1 * c))) p.2)).sum =
          ev E.K (fun u => E.embed (trk E (u * c))) l0 :=
        ev_sum_form E.K (fun u => E.embed (trk E (u * c))) l0
      have h6 : ev E.K (fun u => E.embed (trk E (u * c))) l0 =
          ev E.K (fun u => ∑ σ : Fin E.G.order, E.act σ c * E.act σ u) l0 :=
        ev_congr E.K _ _ l0 (fun u => by
          show E.embed (trk E (u * c)) = ∑ σ : Fin E.G.order, E.act σ c * E.act σ u
          rw [trk_spec, tr_mul]
          exact Finset.sum_congr rfl (fun σ _ => mul_comm _ _))
      have h7 : ev E.K (fun u => ∑ σ : Fin E.G.order, E.act σ c * E.act σ u) l0 =
          E.act E.G.one c := hl0 (fun σ => E.act σ c)
      rw [E.act_one] at h7
      rw [h5, h6, h7] at s2
      exact TensorRel.symm (TensorRel.trans s1 s2)
    exact TensorRel.trans (TensorRel.append_congr h1 ih)
      (TensorRel.symm (T_add
        (fun p : E.K.Carrier × E.K.Carrier => avgF E X (fun x => c * pv E X x f) p.1)
        (fun p : E.K.Carrier × E.K.Carrier => avgF E X (fun x => ev E.K (pv E X x) l) p.1)
        (fun p => p.2) l0))

theorem psi_compat {k : FieldStruct} (E : GaloisExt k) (X : FinGSet E.G) :
    Compat E (MapGAlg E (Fin X.size) X.act) X.size (descentComparison E X) := by
  obtain ⟨l0, hl0⟩ := split_spec E
  have hmk : ∀ (l : List ((MapGAlg E (Fin X.size) X.act).Carrier × E.K.Carrier))
      (x : Fin X.size),
      descentComparison E X (Quot.mk (TensorRel (MapGAlg E (Fin X.size) X.act) E.toFieldExt) l) x =
        ev E.K (pv E X x) l :=
    fun l x => re_ev (MapGAlg E (Fin X.size) X.act) E.toFieldExt (evX E X x) l
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro z1 z2 h
    obtain ⟨l1, rfl⟩ := Quot.exists_rep z1
    obtain ⟨l2, rfl⟩ := Quot.exists_rep z2
    have h1 := tensor_norm E X l0 hl0 l1
    have h2 := tensor_norm E X l0 hl0 l2
    have h3 : (fun x => ev E.K (pv E X x) l1) = (fun x => ev E.K (pv E X x) l2) := by
      funext x
      exact (hmk l1 x).symm.trans ((congrFun h x).trans (hmk l2 x))
    rw [h3] at h1
    exact (Quot.sound h1).trans (Quot.sound h2).symm
  · intro φ
    refine ⟨Quot.mk (TensorRel (MapGAlg E (Fin X.size) X.act) E.toFieldExt)
      (l0.map (fun p => (avgF E X φ p.1, p.2))), ?_⟩
    funext x
    exact (hmk _ x).trans (psi_avg E X l0 hl0 φ x)
  · funext x
    rfl
  · funext x
    refine (hmk _ x).trans ?_
    show E.K.one * (1 : E.K.Carrier) + 0 = 1
    simp [fone]
  · intro l1 l2
    funext x
    refine (hmk _ x).trans ?_
    show ev E.K (pv E X x) (l1 ++ l2) = descentComparison E X (Quot.mk _ l1) x +
      descentComparison E X (Quot.mk _ l2) x
    rw [hmk, hmk, ev_append]
  · intro l1 l2
    funext x
    refine (hmk _ x).trans ?_
    show ev E.K (pv E X x) (rawTensorMul _ _ l1 l2) = descentComparison E X (Quot.mk _ l1) x *
      descentComparison E X (Quot.mk _ l2) x
    rw [hmk, hmk]
    exact ev_mul _ E.toFieldExt (pv E X x) (fun _ _ => rfl) l1 l2
  · intro c l
    funext x
    refine (hmk _ x).trans ?_
    show ev E.K (pv E X x) (rawTensorSmul _ _ c l) = c * descentComparison E X (Quot.mk _ l) x
    rw [hmk]
    exact ev_smul _ E.toFieldExt (pv E X x) c l

/- transport of structure: the split algebra -/
noncomputable def tAlg {K : FieldStruct} (P : KAlg K) {Q : Type} (e : Q ≃ P.Carrier) :
    KAlg K where
  Carrier := Q
  zero := e.symm P.zero
  one := e.symm P.one
  add := fun a b => e.symm (P.add (e a) (e b))
  neg := fun a => e.symm (P.neg (e a))
  mul := fun a b => e.symm (P.mul (e a) (e b))
  smul := fun c a => e.symm (P.smul c (e a))
  add_assoc := fun a b c => by
    simp only [Equiv.apply_symm_apply]
    exact congrArg e.symm (P.add_assoc (e a) (e b) (e c))
  add_comm := fun a b => congrArg e.symm (P.add_comm (e a) (e b))
  zero_add := fun a => by
    simp only [Equiv.apply_symm_apply]
    exact (congrArg e.symm (P.zero_add (e a))).trans (e.symm_apply_apply a)
  add_left_neg := fun a => by
    simp only [Equiv.apply_symm_apply]
    exact congrArg e.symm (P.add_left_neg (e a))
  mul_assoc := fun a b c => by
    simp only [Equiv.apply_symm_apply]
    exact congrArg e.symm (P.mul_assoc (e a) (e b) (e c))
  mul_comm := fun a b => congrArg e.symm (P.mul_comm (e a) (e b))
  one_mul := fun a => by
    simp only [Equiv.apply_symm_apply]
    exact (congrArg e.symm (P.one_mul (e a))).trans (e.symm_apply_apply a)
  left_distrib := fun a b c => by
    simp only [Equiv.apply_symm_apply]
    exact congrArg e.symm (P.left_distrib (e a) (e b) (e c))
  smul_one := fun a =>
    (congrArg e.symm (P.smul_one (e a))).trans (e.symm_apply_apply a)
  smul_mul_assoc := fun r s a => by
    simp only [Equiv.apply_symm_apply]
    exact congrArg e.symm (P.smul_mul_assoc r s (e a))
  smul_add := fun r a b => by
    simp only [Equiv.apply_symm_apply]
    exact congrArg e.symm (P.smul_add r (e a) (e b))
  add_smul := fun r s a => by
    simp only [Equiv.apply_symm_apply]
    exact congrArg e.symm (P.add_smul r s (e a))
  smul_mul_left := fun r a b => by
    simp only [Equiv.apply_symm_apply]
    exact congrArg e.symm (P.smul_mul_left r (e a) (e b))

theorem mkSplit {k : FieldStruct} (E : GaloisExt k) (A : KAlg k) (n : ℕ)
    (s : BaseChangeCarrier A E.toFieldExt → Fin n → E.K.Carrier) (hC : Compat E A n s) :
    ∃ S : SplitEtaleAlg E, S.alg = A ∧ S.deg = n := by
  let e : BaseChangeCarrier A E.toFieldExt ≃ (ProdKAlg E.K n).Carrier :=
    Equiv.ofBijective s hC.bij
  have hneg : ∀ l, (fun i => E.K.neg (s (Quot.mk (TensorRel A E.toFieldExt) l) i)) =
      s (Quot.mk (TensorRel A E.toFieldExt) (rawTensorNeg A E.toFieldExt l)) := by
    intro l
    have h1 : rawTensorNeg A E.toFieldExt l = rawTensorSmul A E.toFieldExt (-1) l := by
      unfold rawTensorNeg rawTensorSmul
      apply List.map_congr_left
      intro p _
      exact congrArg (Prod.mk p.1) (neg_one_mul p.2).symm
    rw [h1, hC.smul]
    funext i
    exact (neg_one_mul _).symm
  refine ⟨{ alg := A
            deg := n
            bc := { alg := tAlg (ProdKAlg E.K n) e
                    carrier_eq := rfl
                    zero_eq := e.symm_apply_eq.mpr hC.zero.symm
                    one_eq := e.symm_apply_eq.mpr hC.one.symm
                    add_eq := fun l1 l2 => e.symm_apply_eq.mpr (hC.add l1 l2).symm
                    neg_eq := fun l => e.symm_apply_eq.mpr (hneg l)
                    mul_eq := fun l1 l2 => e.symm_apply_eq.mpr (hC.mul l1 l2).symm
                    smul_eq := fun c l => e.symm_apply_eq.mpr (hC.smul c l).symm }
            splitIso :=
              { hom := { toFun := fun z => e z
                         map_zero := e.apply_symm_apply _
                         map_one := e.apply_symm_apply _
                         map_add := fun _ _ => e.apply_symm_apply _
                         map_mul := fun _ _ => e.apply_symm_apply _
                         map_smul := fun _ _ => e.apply_symm_apply _ }
                inv := { toFun := fun v => e.symm v
                         map_zero := rfl
                         map_one := rfl
                         map_add := fun a b =>
                           (congrArg e.symm (congrArg₂ (ProdKAlg E.K n).add
                             (e.apply_symm_apply a) (e.apply_symm_apply b))).symm
                         map_mul := fun a b =>
                           (congrArg e.symm (congrArg₂ (ProdKAlg E.K n).mul
                             (e.apply_symm_apply a) (e.apply_symm_apply b))).symm
                         map_smul := fun r a =>
                           (congrArg e.symm (congrArg ((ProdKAlg E.K n).smul r)
                             (e.apply_symm_apply a))).symm }
                hom_inv := fun b => e.apply_symm_apply b
                inv_hom := fun a => e.symm_apply_apply a } }, rfl, rfl⟩

/- Part 4: the concrete instance F4 over F2 -/
abbrev F2 : FieldStruct where
  Carrier := Bool
  decEq := inferInstance
  zero := false
  one := true
  add := fun a b => a != b
  neg := fun a => a
  mul := fun a b => a && b
  inv := fun a => a
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_left_neg := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  left_distrib := by decide
  zero_ne_one := by decide
  mul_inv_cancel := by decide
  inv_zero := rfl

abbrev F4 : FieldStruct where
  Carrier := Bool × Bool
  decEq := inferInstance
  zero := (false, false)
  one := (true, false)
  add := fun a b => (a.1 != b.1, a.2 != b.2)
  neg := fun a => a
  mul := fun a b =>
    ((a.1 && b.1) != (a.2 && b.2), ((a.1 && b.2) != (a.2 && b.1)) != (a.2 && b.2))
  inv := fun a => (a.1 != a.2, a.2)
  add_assoc := by
    rintro ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩
    revert a1 a2 b1 b2 c1 c2
    decide
  add_comm := by
    rintro ⟨a1, a2⟩ ⟨b1, b2⟩
    revert a1 a2 b1 b2
    decide
  zero_add := by
    rintro ⟨a1, a2⟩
    revert a1 a2
    decide
  add_left_neg := by
    rintro ⟨a1, a2⟩
    revert a1 a2
    decide
  mul_assoc := by
    rintro ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩
    revert a1 a2 b1 b2 c1 c2
    decide
  mul_comm := by
    rintro ⟨a1, a2⟩ ⟨b1, b2⟩
    revert a1 a2 b1 b2
    decide
  one_mul := by
    rintro ⟨a1, a2⟩
    revert a1 a2
    decide
  left_distrib := by
    rintro ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩
    revert a1 a2 b1 b2 c1 c2
    decide
  zero_ne_one := by decide
  mul_inv_cancel := by
    rintro ⟨a1, a2⟩
    revert a1 a2
    decide
  inv_zero := rfl

abbrev C2 : FinGroup where
  order := 2
  pos := by decide
  one := 0
  mul := fun a b => a + b
  inv := fun a => a
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  mul_left_inv := by decide

def frob (σ : Fin 2) (a : Bool × Bool) : Bool × Bool :=
  if σ = 0 then a else (a.1 != a.2, a.2)

abbrev FE4 : FieldExt F2 where
  K := F4
  embed := fun r => (r, false)
  embed_zero := rfl
  embed_one := rfl
  embed_add := by decide
  embed_mul := by decide

theorem frob_split (u v : Bool × Bool) (σ : Fin 2) :
    F4.add (F4.mul (F4.add u (F4.mul (F4.add u v) (false, true))) (frob σ F4.one))
      (F4.add (F4.mul (F4.add u v) (frob σ (false, true))) F4.zero) =
      if σ = 0 then u else v := by
  obtain ⟨u1, u2⟩ := u
  obtain ⟨v1, v2⟩ := v
  revert u1 u2 v1 v2 σ
  decide

noncomputable def E4 : GaloisExt F2 where
  toFieldExt := FE4
  G := C2
  act := frob
  act_one := fun _ => rfl
  act_mul := by
    rintro σ τ ⟨a1, a2⟩
    revert σ τ a1 a2
    decide
  act_zero := by decide
  act_one_val := by decide
  act_add := by
    rintro σ ⟨a1, a2⟩ ⟨b1, b2⟩
    revert σ a1 a2 b1 b2
    decide
  act_mul_val := by
    rintro σ ⟨a1, a2⟩ ⟨b1, b2⟩
    revert σ a1 a2 b1 b2
    decide
  act_embed := by decide
  fixed_field := by
    rintro ⟨a1, a2⟩
    revert a1 a2
    decide
  galois_split := by
    intro φ
    refine ⟨Quot.mk _
      [(F4.one, F4.add (φ (0 : Fin 2)) (F4.mul (F4.add (φ (0 : Fin 2)) (φ (1 : Fin 2))) (false, true))),
       ((false, true), F4.add (φ (0 : Fin 2)) (φ (1 : Fin 2)))], ?_⟩
    intro σ
    refine (frob_split (φ (0 : Fin 2)) (φ (1 : Fin 2)) σ).trans ?_
    have h2 : ∀ τ : Fin 2, τ = 0 ∨ τ = 1 := by decide
    rcases h2 σ with h | h
    · rw [if_pos h, h]
    · rw [if_neg (by rw [h]; decide), h]

def X2 : FinGSet E4.G where
  size := 2
  act := fun _ x => x
  act_one := fun _ => rfl
  act_mul := fun _ _ _ => rfl

theorem part4 : ∃ (k : FieldStruct) (E : GaloisExt k) (A : SplitEtaleAlg E),
       E.G.order = 2 ∧ A.deg = 2 ∧
       ∃ ι1 ι2 : KAlgHom A.alg E.toKAlg, ∃ a : A.alg.Carrier, ι1.toFun a ≠ ι2.toFun a := by
  have hC := psi_compat E4 X2
  obtain ⟨S, hS, hdeg⟩ := mkSplit E4 _ X2.size _ hC
  obtain ⟨χ, hχb, hχ⟩ := core E4 _ X2.size _ hC
  refine ⟨F2, E4, S, rfl, hdeg, ?_⟩
  rw [hS]
  have hne : χ ⟨0, by decide⟩ ≠ χ ⟨1, by decide⟩ :=
    fun h => Nat.zero_ne_one (congrArg Fin.val (hχb.1 h))
  by_contra hcon
  apply hne
  apply hom_ext
  funext a
  by_contra h2
  exact hcon ⟨χ ⟨0, by decide⟩, χ ⟨1, by decide⟩, a, h2⟩

end OMA.P_mo_320766

open OMA.P_mo_320766

theorem OMA.solution : type_of% @OMA.S_mo_320766.main := by
  refine ⟨part1a, part1b, ?_, ?_, part4⟩
  · intro k E A
    have hC := compat_of_split E A
    obtain ⟨χ, hχb, hχ⟩ := core E A.alg A.deg _ hC
    have hΦ := phi_bij E A.alg A.deg _ hC.bij χ hχb hχ
    refine ⟨?_, hΦ, phi_equiv E A.alg, fun B f l ι => phi_nat E A.alg B.alg f l ι,
      recon_bij E A.alg hΦ⟩
    exact ⟨χ, (Equiv.ofBijective χ hχb).symm,
      fun i => (Equiv.ofBijective χ hχb).symm_apply_apply i,
      fun ι => (Equiv.ofBijective χ hχb).apply_symm_apply ι⟩
  · intro k E X
    have hC := psi_compat E X
    refine ⟨⟨fun x y h => hC.bij.1 h, hC.bij.2⟩, mkSplit E _ X.size _ hC, ?_⟩
    obtain ⟨χ, hχb, hχ⟩ := core E _ X.size _ hC
    have hev : χ = evX E X := by
      funext x
      apply hom_ext
      funext f
      have h := hχ [(f, E.K.one)] x
      change E.K.add (E.K.mul E.K.one ((χ x).toFun f)) E.K.zero =
        E.K.add (E.K.mul E.K.one (f.val x)) E.K.zero at h
      rw [E.K.one_mul, E.K.one_mul, F_add_zero, F_add_zero] at h
      exact h
    subst hev
    refine ⟨evX E X, fun x f => rfl, ⟨fun x y h => hχb.1 h, hχb.2⟩, ?_⟩
    intro σ x
    apply hom_ext
    funext f
    exact f.property σ x
