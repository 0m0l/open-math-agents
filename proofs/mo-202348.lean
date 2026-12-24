import OMAStatements.S_mo_202348

open OMA.S_mo_202348
namespace OMA

abbrev sd (E : Semigrp) (G : GrpCat) (a : G →* MulAut E) := semidirectSemigroup E G a
abbrev Divides (S T : Semigrp) := ∃ U : Subsemigroup T, ∃ f : U →ₙ* S, Function.Surjective f

def incl {T : Semigrp} (U : Subsemigroup T) : U →ₙ* T := ⟨Subtype.val, fun _ _ => rfl⟩

lemma dv_surj {S T : Semigrp} (f : T →ₙ* S) (hf : Function.Surjective f) : Divides S T := by
  refine ⟨⊤, f.comp (incl ⊤), ?_⟩
  intro s
  rcases hf s with ⟨t, ht⟩
  exact ⟨⟨t, trivial⟩, ht⟩

lemma dv_of_inj {S T : Semigrp} (f : S →ₙ* T) (hf : Function.Injective f) : Divides S T := by
  classical
  let U : Subsemigroup T := f.srange
  have hs : ∀ x : U, ∃ s : S, f s = x := fun x => x.property
  let g : U → S := fun x => (hs x).choose
  have hg (x : U) : f (g x) = x := (hs x).choose_spec
  refine ⟨U, ⟨g, fun x y => hf ?_⟩, fun s => ⟨⟨f s, ⟨s, rfl⟩⟩, hf (hg _)⟩⟩
  rw [hg, map_mul, hg, hg]
  rfl

lemma dv_trans {R S T : Semigrp} (h : Divides R S) (k : Divides S T) : Divides R T := by
  classical
  rcases h with ⟨V, f, hf⟩
  rcases k with ⟨U, g, hg⟩
  let W : Subsemigroup T := (V.comap g).map (incl U)
  have hw (x : W) : ∃ u : U, g u ∈ V ∧ (u : T) = x := x.property
  let l (x : W) : U := (hw x).choose
  have hl (x : W) : g (l x) ∈ V ∧ (l x : T) = x := (hw x).choose_spec
  let m : W →ₙ* V :=
    { toFun := fun x => ⟨g (l x), (hl x).1⟩
      map_mul' := by
        intro x y
        have hxy : l (x * y) = l x * l y := by
          apply Subtype.ext
          exact (hl (x * y)).2.trans (congrArg₂ (· * ·) (hl x).2 (hl y).2).symm
        apply Subtype.ext
        change g (l (x * y)) = g (l x) * g (l y)
        rw [hxy, map_mul] }
  refine ⟨W, f.comp m, hf.comp ?_⟩
  intro v
  obtain ⟨u, hu⟩ := hg v
  have huv : g u ∈ V := hu ▸ v.property
  let x : W := ⟨u, ⟨u, huv, rfl⟩⟩
  have hux : l x = u := Subtype.ext (hl x).2
  exact ⟨x, Subtype.ext ((congrArg g hux).trans hu)⟩

lemma dv_pi {ι : Type} (S T : ι → Semigrp) (h : ∀ i, Divides (S i) (T i)) :
    Divides (Semigrp.of ((i : ι) → S i)) (Semigrp.of ((i : ι) → T i)) := by
  classical
  choose U f hf using h
  let V : Subsemigroup ((i : ι) → T i) :=
    { carrier := {x | ∀ i, x i ∈ U i}
      mul_mem' := fun hx hy i => (U i).mul_mem (hx i) (hy i) }
  refine ⟨V, ⟨fun x i => f i ⟨x.val i, x.property i⟩, ?_⟩, ?_⟩
  · intro x y
    funext i
    exact map_mul (f i) ⟨x.val i, x.property i⟩ ⟨y.val i, y.property i⟩
  · intro s
    choose x hx using fun i => hf i (s i)
    exact ⟨⟨fun i => (x i).val, fun i => (x i).property⟩, funext hx⟩

@[local simp] lemma act_mul {E : Semigrp} {G : GrpCat} (a : G →* MulAut E) (g h : G) (x : E) :
    a (g*h) x = a g (a h x) := by rw [map_mul]; rfl

@[local simp] lemma act_one {E : Semigrp} {G : GrpCat} (a : G →* MulAut E) (x : E) :
    a 1 x = x := by simp

def tilde (r : ℕ) : SemigroupClass :=
  {S | Nonempty S ∧ ∃ (E : Semigrp) (G : GrpCat), E ∈ Sl ∧ Finite G ∧ ¬ r ∣ Nat.card G ∧
    ∃ a : G →* MulAut E, Divides S (sd E G a)}

def coordAct {ι : Type} (E : ι → Semigrp) (G : ι → GrpCat) (a : ∀ i, G i →* MulAut (E i)) :
    ((i : ι) → G i) →* MulAut ((i : ι) → E i) where
  toFun g :=
    { toFun := fun x i => a i (g i) (x i)
      invFun := fun x i => (a i (g i)).symm (x i)
      left_inv := fun x => funext fun i => (a i (g i)).symm_apply_apply _
      right_inv := fun x => funext fun i => (a i (g i)).apply_symm_apply _
      map_mul' := fun x y => funext fun i => map_mul (a i (g i)) (x i) (y i) }
  map_one' := by ext x i; change a i 1 (x i) = x i; simp
  map_mul' g h := by ext x i; change a i (g i * h i) (x i) = a i (g i) (a i (h i) (x i)); exact act_mul _ _ _ _

lemma sl_pi {ι : Type} [Finite ι] (A : ι → Semigrp) (h : ∀ i, A i ∈ Sl) :
    Semigrp.of ((i : ι) → A i) ∈ Sl := by
  classical
  let (i : ι) : Finite (A i) := (h i).1.1
  refine ⟨⟨inferInstance, ⟨fun i => (h i).1.2.some⟩⟩, ⟨⟨?_⟩⟩, ?_⟩
  · intro x y
    funext i
    obtain ⟨⟨hc⟩⟩ := (h i).2.1
    exact hc (x i) (y i)
  · intro x
    exact funext fun i => (h i).2.2 (x i)

lemma tilde_pv (r : ℕ) (hr : r.Prime) : IsPseudovariety (tilde r) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro S h
    obtain ⟨hs,E,G,hE,hG,_,a,U,f,hf⟩ := h
    let : Finite E := hE.1.1
    have : Finite (sd E G a) := inferInstanceAs (Finite (E × G))
    exact ⟨Finite.of_surjective f hf, hs⟩
  · rintro S T ⟨_, E,G,hE,hG,hcard,a,hdiv⟩ hs h
    exact ⟨hs,E,G,hE,hG,hcard,a,dv_trans h hdiv⟩
  · intro n A h
    choose hs E G hE hG hcard a hdiv using h
    let (i : Fin n) : Finite (G i) := hG i
    let P := GrpCat.of ((i : Fin n) → G i)
    let F := Semigrp.of ((i : Fin n) → E i)
    let b : P →* MulAut F := coordAct E G a
    refine ⟨⟨fun i => (hs i).some⟩, F,P,sl_pi E hE,inferInstance,?_,b,?_⟩
    · change ¬ r ∣ Nat.card ((i : Fin n) → G i)
      rw [Nat.card_pi]
      intro h
      obtain ⟨i,_,hi⟩ := (hr.prime.dvd_finsetProd_iff _).mp h
      exact hcard i hi
    · let f : sd F P b →ₙ* Semigrp.of ((i : Fin n) → sd (E i) (G i) (a i)) :=
        ⟨fun x i => (x.1 i,x.2 i), fun _ _ => rfl⟩
      exact dv_trans (dv_pi A _ hdiv) (dv_surj f (fun x => ⟨(fun i => (x i).1, fun i => (x i).2), funext fun i => Prod.eta _⟩))

lemma p_excludes {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hpr : r ≠ p) (G : GrpCat) (h : G ∈ Gp p) :
    ¬ r ∣ Nat.card G := by
  let : Fact p.Prime := ⟨hp⟩
  let : Finite G := h.1
  obtain ⟨n, hn⟩ := h.2.exists_card_eq
  rw [hn]
  intro hh
  exact hpr ((Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow hh))

lemma inner_cov {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hpr : r ≠ p) {S : Semigrp}
    (hs : S ∈ semidirect Sl (Gp p)) : S ∈ tilde r := by
  apply hs (tilde r) (tilde_pv r hr)
  rintro T ⟨E,G,hE,hG,a,rfl⟩
  obtain ⟨e⟩ := hE.1.2
  exact ⟨⟨(e,1)⟩,E,G,hE,hG.1,p_excludes hp hr hpr G hG,a,dv_surj (MulHom.id _) Function.surjective_id⟩

def shift (E : Semigrp) (Q : GrpCat) : Q →* MulAut (Q → E) where
  toFun g :=
    { toFun := fun x i => x (g⁻¹ * i)
      invFun := fun x i => x (g * i)
      left_inv := by intro x; funext i; simp [← mul_assoc]
      right_inv := by intro x; funext i; simp [← mul_assoc]
      map_mul' := fun _ _ => rfl }
  map_one' := by ext x i; change x ((1 : Q)⁻¹ * i) = x i; simp
  map_mul' g h := by ext x i; change x ((g*h)⁻¹ * i) = x (h⁻¹ * (g⁻¹ * i)); simp [mul_assoc]

lemma dv_wreath {S T : Semigrp} (h : Divides S T) (Q : GrpCat) :
    Divides (sd (Semigrp.of (Q → S)) Q (shift S Q)) (sd (Semigrp.of (Q → T)) Q (shift T Q)) := by
  classical
  rcases h with ⟨U, f, hf⟩
  let V : Subsemigroup (sd (Semigrp.of (Q → T)) Q (shift T Q)) :=
    { carrier := {x | ∀ i, x.1 i ∈ U}
      mul_mem' := fun {x y} hx hy i => U.mul_mem (hx i) (hy (x.2⁻¹ * i)) }
  refine ⟨V, ⟨fun x => (fun i => f ⟨x.val.1 i, x.property i⟩, x.val.2), ?_⟩, ?_⟩
  · intro x y
    apply Prod.ext
    · funext i
      exact map_mul f ⟨x.val.1 i, x.property i⟩ ⟨y.val.1 (x.val.2⁻¹ * i), y.property _⟩
    · rfl
  · intro s
    choose x hx using fun i => hf (s.1 i)
    exact ⟨⟨(fun i => (x i).val, s.2), fun i => (x i).property⟩, Prod.ext (funext hx) rfl⟩

def wr_emb (S : Semigrp) (Q : GrpCat) (b : Q →* MulAut S) :
    sd S Q b →ₙ* sd (Semigrp.of (Q → S)) Q (shift S Q) where
  toFun x := (fun i => b i⁻¹ x.1, x.2)
  map_mul' x y := by
    apply Prod.ext
    · funext i
      change b i⁻¹ (x.1 * b x.2 y.1) = b i⁻¹ x.1 * b (x.2⁻¹ * i)⁻¹ y.1
      simp
    · rfl

lemma wr_inj (S : Semigrp) (Q : GrpCat) (b : Q →* MulAut S) : Function.Injective (wr_emb S Q b) := by
  intro x y h
  apply Prod.ext
  · have k := congrArg (fun z : (Q → S) × Q => z.1 1) h
    change b ((1 : Q)⁻¹) x.1 = b ((1 : Q)⁻¹) y.1 at k
    simpa using k
  · exact congrArg (fun z : (Q → S) × Q => z.2) h

abbrev GP (P Q : GrpCat) := SemidirectProduct (φ := shift (Semigrp.of P) Q)

def wreathAct (E : Semigrp) (P Q : GrpCat) (a : P →* MulAut E) : GP P Q →* MulAut (Q → E) where
  toFun g :=
    { toFun := fun x i => a (g.left i) (x (g.right⁻¹ * i))
      invFun := fun x i => (a (g.left (g.right * i))).symm (x (g.right * i))
      left_inv := by intro x; funext i; simp [← mul_assoc]
      right_inv := by intro x; funext i; simp [← mul_assoc]
      map_mul' := fun x y => funext fun i => map_mul (a (g.left i)) _ _ }
  map_one' := by ext x i; change a 1 (x ((1 : Q)⁻¹ * i)) = x i; simp
  map_mul' g h := by
    ext x i
    change a (g.left i * h.left (g.right⁻¹ * i)) (x ((g.right * h.right)⁻¹ * i)) = _
    simp only [act_mul, mul_inv_rev, mul_assoc]
    rfl

def wr_flat (E : Semigrp) (P Q : GrpCat) (a : P →* MulAut E) :
    sd (Semigrp.of (Q → sd E P a)) Q (shift (sd E P a) Q) ≃*
    sd (Semigrp.of (Q → E)) (GrpCat.of (GP P Q)) (wreathAct E P Q a) where
  toFun x := (fun i => (x.1 i).1, ⟨fun i => (x.1 i).2, x.2⟩)
  invFun x := (fun i => (x.1 i, x.2.left i), x.2.right)
  left_inv := by intro x; exact Prod.ext (funext fun i => Prod.eta _) rfl
  right_inv := by intro x; cases x; rfl
  map_mul' := fun _ _ => rfl

lemma wr_card (P Q : GrpCat) [Finite P] [Finite Q] :
    Nat.card (GP P Q) = Nat.card P ^ Nat.card Q * Nat.card Q := by
  rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod, Nat.card_fun]

lemma outer_cov {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpr : r ≠ p) (hqr : r ≠ q)
    {S : Semigrp} (hs : S ∈ semidirect (semidirect Sl (Gp p)) (Gp q)) : S ∈ tilde r := by
  apply hs (tilde r) (tilde_pv r hr)
  rintro T ⟨S,Q,hS,hQ,b,rfl⟩
  obtain ⟨⟨s⟩, E,P,hE,hP,hc,a,hd⟩ := inner_cov hp hr hpr hS
  let : Finite Q := hQ.1
  let : Finite (GP P Q) := Finite.of_equiv ((Q → P) × Q) SemidirectProduct.equivProd.symm
  refine ⟨⟨(s,1)⟩, Semigrp.of (Q → E), GrpCat.of (GP P Q), sl_pi _ (fun _ => hE), inferInstance, ?_, wreathAct E P Q a, ?_⟩
  · change ¬ r ∣ Nat.card (GP P Q)
    rw [wr_card]
    exact fun h => (hr.dvd_mul.mp h).elim (fun h => hc (hr.dvd_of_dvd_pow h)) (p_excludes hq hr hqr Q hQ)
  · exact dv_trans (dv_of_inj (wr_emb S Q b) (wr_inj S Q b))
      (dv_trans (dv_wreath hd Q) (dv_surj (wr_flat E P Q a).symm.toMulHom (wr_flat E P Q a).symm.surjective))

section
variable {E : Semigrp} [hE : Fact (E ∈ Sl)]
lemma ec (x y : E) : x * y = y * x := by
  obtain ⟨⟨h⟩⟩ := hE.out.2.1
  exact h x y
instance : PartialOrder E where
  le x y := x * y = x
  le_refl := hE.out.2.2
  le_trans x y z h k := by
    change x * y = x at h
    change y * z = y at k
    calc
      x * z = (x*y)*z := congrArg (· * z) h.symm
      _ = x*(y*z) := mul_assoc ..
      _ = x*y := congrArg (x * ·) k
      _ = x := h
  le_antisymm x y h k := by
    change x * y = x at h
    change y * x = y at k
    exact h.symm.trans ((ec x y).trans k)
variable {G : GrpCat} (a : G →* MulAut E)
lemma elel (x y : E) : x * y ≤ x := by
  change (x * y) * x = x * y
  rw [ec x y, mul_assoc, hE.out.2.2 x, ec y x]
lemma eler (x y : E) : x * y ≤ y := by
  change (x * y) * y = x * y
  rw [mul_assoc, hE.out.2.2 y]
lemma emono (g : G) {x y : E} (h : x ≤ y) : a g x ≤ a g y := by
  change x * y = x at h
  change a g x * a g y = a g x
  rw [← map_mul, h]
lemma ecyc [Finite G] (g : G) (x : E) (h : x ≤ a g x) : a g x = x := by
  have hstep (k : ℕ) : a (g^k) x ≤ a (g^(k+1)) x := by
    rw [pow_succ g k, act_mul]
    exact emono a _ h
  have hh (n : ℕ) : a g x ≤ a (g ^ (n+1)) x := by
    induction n with
    | zero => simp
    | succ n ih => exact ih.trans (hstep (n+1))
  have hn : 0 < Nat.card G := Nat.card_pos
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  change Nat.card G = n+1 at hn
  have k := hh n
  rw [← hn, pow_card_eq_one', act_one] at k
  exact le_antisymm k h
variable [Finite G] {S : Semigrp} {U : Subsemigroup (sd E G a)} (f : U →ₙ* S)
lemma idem_lower (u : U) (hu : IsIdempotentElem (f u)) :
    ∃ v : U, v.val.2 = 1 ∧ f v = f u ∧ v.val.1 ≤ u.val.1 := by
  let w : ℕ → U := fun n => Nat.rec u (fun _ x => u * x) n
  have hw (n : ℕ) : (w n).val.2 = u.val.2 ^ (n+1) ∧ f (w n) = f u ∧ (w n).val.1 ≤ u.val.1 := by
    induction n with
    | zero => exact ⟨(pow_one _).symm, rfl, le_rfl⟩
    | succ n ih =>
      change u.val.2 * (w n).val.2 = _ ∧ f (u * w n) = _ ∧ u.val.1 * a u.val.2 (w n).val.1 ≤ _
      rw [ih.1, ← pow_succ', map_mul, ih.2.1]
      exact ⟨rfl, hu, elel _ _⟩
  have hn : 0 < Nat.card G := Nat.card_pos
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  change Nat.card G = n+1 at hn
  refine ⟨w n, ?_, (hw n).2⟩
  rw [(hw n).1, ← hn, pow_card_eq_one']
lemma idem_least (hf : Function.Surjective f) (s : S) (hs : IsIdempotentElem s) :
    ∃ v : U, v.val.2 = 1 ∧ f v = s ∧ ∀ u : U, f u = s → v.val.1 ≤ u.val.1 := by
  let : Finite E := hE.out.1.1
  let D : Set E := {x | ∃ u : U, u.val.1 = x ∧ u.val.2 = 1 ∧ f u = s}
  have hD : D.Nonempty := by
    obtain ⟨u, hu⟩ := hf s
    obtain ⟨v, hv, hvs, _⟩ := idem_lower a f u (hu ▸ hs)
    exact ⟨v.val.1, v, rfl, hv, hvs.trans hu⟩
  obtain ⟨x, hx, hmin⟩ := (Set.toFinite D).exists_minimal hD
  obtain ⟨v, hvx, hv, hvs⟩ := hx
  refine ⟨v, hv, hvs, fun u hu => ?_⟩
  obtain ⟨w, hw, hwu, hwle⟩ := idem_lower a f u (hu ▸ hs)
  have hprod : (v*w).val.1 = v.val.1 * w.val.1 := by
    change v.val.1 * a v.val.2 w.val.1 = _
    rw [hv, act_one]
  have hmem : (v*w).val.1 ∈ D := by
    refine ⟨v*w, rfl, ?_, ?_⟩
    · change v.val.2 * w.val.2 = 1
      simp [hv, hw]
    · rw [map_mul, hvs, hwu, hu]
      exact hs
  have hc : x ≤ (v*w).val.1 := hmin hmem (hvx ▸ (hprod.symm ▸ elel v.val.1 w.val.1))
  exact (hvx ▸ hc).trans (hprod.symm ▸ (eler v.val.1 w.val.1).trans hwle)
end

abbrev Pt (r : ℕ) := Bool × ZMod r
inductive Bad (r : ℕ)
  | nil
  | pt (i j : Pt r)
  | edge (b : Bool)
lemma bad_finite (r : ℕ) [NeZero r] : Finite (Bad r) := by
  let f : Bad r → Option ((Pt r × Pt r) ⊕ Bool) := fun x => match x with
    | .nil => none
    | .pt i j => some (.inl (i,j))
    | .edge b => some (.inr b)
  exact Finite.of_injective f (by intro x y h; cases x <;> cases y <;> simp_all [f])
def delta (r : ℕ) (b : Bool) : ZMod r := if b then 1 else 0
def bmul {r : ℕ} : Bad r → Bad r → Bad r
  | .nil, _ => .nil
  | .pt _ _, .nil => .nil
  | .pt i j, .pt k l => if j = k then .pt i l else .nil
  | .pt i j, .edge b => if j.1 = false then .pt i (true, j.2 + delta r b) else .nil
  | .edge _, .nil => .nil
  | .edge b, .pt i j => if i.1 = true then .pt (false, i.2 - delta r b) j else .nil
  | .edge _, .edge _ => .nil
set_option maxHeartbeats 500000 in
instance (r : ℕ) : Semigroup (Bad r) where
  mul := bmul
  mul_assoc x y z := by
    change bmul (bmul x y) z = bmul x (bmul y z)
    cases x <;> cases y <;> cases z <;> simp [bmul] <;>
      split_ifs <;> simp_all [bmul] <;>
      (try split_ifs) <;> simp_all [bmul, Prod.ext_iff, sub_eq_iff_eq_add] <;> grind
abbrev BS (r : ℕ) := Semigrp.of (Bad r)
@[local simp] lemma pt_pt {r : ℕ} (i j k l : Pt r) : Bad.pt i j * Bad.pt k l = if j = k then Bad.pt i l else .nil := rfl
@[local simp] lemma pt_ed {r : ℕ} (i j : Pt r) (b : Bool) : Bad.pt i j * Bad.edge b = if j.1 = false then Bad.pt i (true, j.2 + delta r b) else .nil := rfl

set_option maxHeartbeats 1000000 in
lemma bad_dvd_card (r : ℕ) {E : Semigrp} [Fact (E ∈ Sl)] {G : GrpCat} [Finite G]
    (a : G →* MulAut E) {U : Subsemigroup (sd E G a)} (f : U →ₙ* BS r) (hf : Function.Surjective f) :
    r ∣ Nat.card G := by
  classical
  have he (i : Pt r) : IsIdempotentElem (Bad.pt i i) := by
    change Bad.pt i i * Bad.pt i i = Bad.pt i i
    simp
  choose e e1 ef emin using fun i => idem_least a f hf (Bad.pt i i) (he i)
  have ei : Function.Injective (fun i => (e i).val.1) := by
    intro i j h
    have hh : e i = e j := Subtype.ext (Prod.ext h ((e1 i).trans (e1 j).symm))
    have hj := congrArg f hh
    rw [ef, ef] at hj
    exact (Bad.pt.inj hj).1
  have lift_le (i j : Pt r) (x : U) (hx : Bad.pt i i * f x * Bad.pt j j = Bad.pt i j) :
      (e i).val.1 ≤ a x.val.2 (e j).val.1 := by
    obtain ⟨y,hy⟩ := hf (Bad.pt j i)
    let v := e i * x * e j * y
    have hv : f v = Bad.pt i i := by
      dsimp [v]
      rw [map_mul, map_mul, map_mul, ef, ef, hx, hy]
      simp
    apply (emin i v hv).trans
    change ((e i).val.1 * a (e i).val.2 x.val.1 * a ((e i).val.2 * x.val.2) (e j).val.1) * _ ≤ _
    rw [e1 i, one_mul]
    exact (elel _ _).trans (eler _ _)
  have lift_eq (i j : Pt r) (x : U) (hx : Bad.pt i i * f x * Bad.pt j j = Bad.pt i j) :
      a x.val.2 (e j).val.1 = (e i).val.1 := by
    obtain ⟨y,hy⟩ := hf (Bad.pt j i)
    have h₁ := lift_le i j x hx
    have h₂ := lift_le j i y (by rw [hy]; simp)
    have h₃ : a x.val.2 (e j).val.1 ≤ a (x.val.2 * y.val.2) (e i).val.1 := by
      rw [act_mul]
      exact emono a _ h₂
    have h₄ := ecyc a _ _ (h₁.trans h₃)
    exact le_antisymm (h₄ ▸ h₃) h₁
  choose b hb using fun c => hf (Bad.edge c)
  have hmove (c : Bool) (i : ZMod r) :
      a (b c).val.2 (e (true, i + delta r c)).val.1 = (e (false,i)).val.1 := by
    apply lift_eq
    rw [hb]
    simp
  let t := (b false).val.2 * (b true).val.2⁻¹
  have hrot (i : ZMod r) : a t (e (false,i)).val.1 = (e (false,i+1)).val.1 := by
    have h0 := hmove false (i+1)
    have h1 := hmove true i
    simp [delta] at h0 h1
    change a ((b false).val.2 * (b true).val.2⁻¹) (e (false,i)).val.1 = _
    conv_lhs => rw [← h1]
    rw [act_mul, ← act_mul a ((b true).val.2⁻¹), inv_mul_cancel, act_one, h0]
  have hall (n : ℕ) : a (t^n) (e (false,0)).val.1 = (e (false,(n : ZMod r))).val.1 := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', act_mul, ih, hrot, Nat.cast_succ]
  have hk := hall (Nat.card G)
  rw [pow_card_eq_one', act_one] at hk
  exact (ZMod.natCast_eq_zero_iff (Nat.card G) r).mp (congrArg Prod.snd (ei hk)).symm

abbrev Cy (q : ℕ) := GrpCat.of (Multiplicative (ZMod q))
def lvl (q : ℕ) (b : Bool) : ZMod q := if b then 1 else 0
def grade (r q : ℕ) : Bad r → ZMod q
  | .nil => 0
  | .pt i j => lvl q j.1 - lvl q i.1
  | .edge _ => 1
def br (r q : ℕ) : Subsemigroup (Bad r × Cy q) where
  carrier := {x | x.1 = Bad.nil ∨ @Multiplicative.toAdd (ZMod q) x.2 = grade r q x.1}
  mul_mem' := by
    intro x y hx hy
    rcases x with ⟨x,g⟩
    rcases y with ⟨y,h⟩
    change x = Bad.nil ∨ @Multiplicative.toAdd (ZMod q) g = grade r q x at hx
    change y = Bad.nil ∨ @Multiplicative.toAdd (ZMod q) h = grade r q y at hy
    change bmul x y = Bad.nil ∨ @Multiplicative.toAdd (ZMod q) g + @Multiplicative.toAdd (ZMod q) h = grade r q (bmul x y)
    cases x <;> cases y <;> simp_all [bmul, grade] <;>
      split_ifs <;> simp_all [lvl, grade] <;> abel
abbrev BI (r q : ℕ) := identityFiber (BS r) (Cy q) (br r q)
abbrev BF (r q : ℕ) := Semigrp.of ↥(BI r q)
lemma bf_iff (r q : ℕ) [Nontrivial (ZMod q)] (x : Bad r) :
    x ∈ BI r q ↔ x = Bad.nil ∨ ∃ i j : Pt r, i.1 = j.1 ∧ x = Bad.pt i j := by
  change x = Bad.nil ∨ (0 : ZMod q) = grade r q x ↔ _
  cases x with
  | nil => simp
  | edge b => simp [grade, zero_ne_one]
  | pt i j =>
    simp only [Bad.pt.injEq, reduceCtorEq, false_or, grade]
    have h : (0 : ZMod q) = lvl q j.1 - lvl q i.1 ↔ i.1 = j.1 := by
      cases hi : i.1 <;> cases hj : j.1 <;> simp [lvl, zero_ne_one]
    exact ⟨fun hx => ⟨i,j,h.mp hx,rfl,rfl⟩, by rintro ⟨_,_,hh,rfl,rfl⟩; exact h.mpr hh⟩
lemma cy_gp (q : ℕ) (hq : q.Prime) : Cy q ∈ Gp q := by
  let : Fact q.Prime := ⟨hq⟩
  exact ⟨inferInstance, IsPGroup.iff_card.mpr ⟨1, by simp [Nat.card_eq_fintype_card, ZMod.card]⟩⟩
abbrev KGrp (r p : ℕ) := GrpCat.of (Multiplicative (ZMod r → ZMod p))
lemma k_gp (r p : ℕ) [NeZero r] [NeZero p] : KGrp r p ∈ Gp p := by
  refine ⟨inferInstance, fun x => ⟨1, ?_⟩⟩
  rw [pow_one]
  change Multiplicative.ofAdd (p • @Multiplicative.toAdd (ZMod r → ZMod p) x) = Multiplicative.ofAdd 0
  congr 1
  funext i
  change p • (@Multiplicative.toAdd (ZMod r → ZMod p) x i) = (0 : ZMod p)
  simp [nsmul_eq_mul]
def enc (r p : ℕ) (i : ZMod r) : KGrp r p := Multiplicative.ofAdd (fun j => if i = j then 1 else 0)
lemma enc_inj (r p : ℕ) [Nontrivial (ZMod p)] : Function.Injective (enc r p) := by
  intro i j h
  by_contra hn
  have hv := congrArg (fun z : KGrp r p => @Multiplicative.toAdd (ZMod r → ZMod p) z i) h
  change (if i = i then (1 : ZMod p) else 0) = (if j = i then 1 else 0) at hv
  simp [Ne.symm hn] at hv
abbrev Space (r p : ℕ) := Bool × KGrp r p
def meetOpt (K : Type) [DecidableEq K] (x y : Option K) : Option K := if x = y then x else none
def Flat (K : Type) [DecidableEq K] : Semigrp := @Semigrp.of (Option K)
  { mul := meetOpt K
    mul_assoc := by
      intro x y z
      change meetOpt K (meetOpt K x y) z = meetOpt K x (meetOpt K y z)
      unfold meetOpt
      split_ifs <;> simp_all }
lemma flat_sl (K : Type) [DecidableEq K] [Finite K] : Flat K ∈ Sl := by
  refine ⟨⟨inferInstanceAs (Finite (Option K)), ⟨(none : Option K)⟩⟩, ⟨⟨?_⟩⟩, ?_⟩
  · change ∀ x y : Option K, meetOpt K x y = meetOpt K y x
    intro x y
    by_cases h : x = y
    · subst y; rfl
    · simp [meetOpt, h, Ne.symm h]
  · change ∀ x : Option K, meetOpt K x x = x
    intro x
    simp [meetOpt]
def move {r p : ℕ} (g : KGrp r p) (s : Space r p) : Space r p := (s.1, g * s.2)
lemma move_inv {r p : ℕ} (g : KGrp r p) (s : Space r p) : move g⁻¹ (move g s) = s := by
  cases s
  simp [move]
lemma om_inv {r p : ℕ} (g : KGrp r p) (x : Option (Space r p)) :
    Option.map (move g⁻¹) (Option.map (move g) x) = x := by
  cases x with
  | none => rfl
  | some x => exact congrArg some (move_inv g x)
def factOpt (r p : ℕ) [DecidableEq (Space r p)] : KGrp r p →* MulAut (Flat (Space r p)) where
  toFun g :=
    { toFun := Option.map (move g)
      invFun := Option.map (move g⁻¹)
      left_inv := om_inv g
      right_inv := fun x => by change Option.map (move g) (Option.map (move g⁻¹) x) = x; cases (x : Option (Space r p)) <;> simp [move]
      map_mul' := by
        change ∀ x y : Option (Space r p), Option.map (move g) (meetOpt _ x y) = meetOpt _ (Option.map (move g) x) (Option.map (move g) y)
        intro x y
        have hi : Function.Injective (Option.map (move g)) := Function.LeftInverse.injective (om_inv g)
        by_cases h : x = y <;> simp [meetOpt, h, hi.eq_iff] }
  map_one' := by
    ext x
    change Option.map (move (1 : KGrp r p)) x = x
    cases (x : Option (Space r p)) <;> simp [move]
  map_mul' g h := by
    ext x
    change Option.map (move (g*h)) x = Option.map (move g) (Option.map (move h) x)
    cases (x : Option (Space r p)) <;> simp [move, mul_assoc]
abbrev Proto (r p : ℕ) [DecidableEq (Space r p)] := sd (Flat (Space r p)) (KGrp r p) (factOpt r p)
def encode {r p : ℕ} (i : Pt r) : Space r p := (i.1, enc r p i.2)
lemma encode_inj (r p : ℕ) [Nontrivial (ZMod p)] : Function.Injective (@encode r p) := by
  intro i j h
  exact Prod.ext (congrArg (fun z : Space r p => z.1) h) (enc_inj r p (congrArg (fun z : Space r p => z.2) h))
def mat {r p : ℕ} [DecidableEq (Space r p)] (i j : Pt r) : Proto r p :=
  (some (encode i), enc r p i.2 * (enc r p j.2)⁻¹)
def lab {r p : ℕ} [DecidableEq (Space r p)] : Bad r → Proto r p → Prop
  | .nil, z => (z.1 : Option (Space r p)) = none
  | .pt i j, z => i.1 = j.1 ∧ z = mat i j
  | .edge _, _ => False
lemma lab_uniq {r p : ℕ} [DecidableEq (Space r p)] [Nontrivial (ZMod p)] {x y : Bad r} {z : Proto r p}
    (hx : lab x z) (hy : lab y z) : x = y := by
  cases x <;> cases y <;> simp only [lab] at hx hy <;> try contradiction
  · rfl
  · obtain ⟨_,rfl⟩ := hy
    cases hx
  · obtain ⟨_,rfl⟩ := hx
    cases hy
  · rename_i i j k l
    have heq : mat (p := p) i j = mat k l := hx.2.symm.trans hy.2
    have hi : i = k := encode_inj r p (Option.some.inj (congrArg (fun z : Proto r p => z.1) heq))
    subst k
    have hj : j = l := by
      apply Prod.ext (hx.1.symm.trans hy.1)
      apply enc_inj r p
      have hg := congrArg (fun z : Proto r p => z.2) heq
      change enc r p i.2 * (enc r p j.2)⁻¹ = enc r p i.2 * (enc r p l.2)⁻¹ at hg
      simpa using hg
    simp [hj]
lemma lab_mul {r p : ℕ} [DecidableEq (Space r p)] [Nontrivial (ZMod p)] {x y : Bad r} {u v : Proto r p}
    (hu : lab x u) (hv : lab y v) : lab (x*y) (u*v) := by
  have hm (u v : Proto r p) : ((u*v).1 : Option (Space r p)) = meetOpt _ u.1 (Option.map (move u.2) v.1) := rfl
  cases x with
  | nil =>
    change (u.1 : Option (Space r p)) = none at hu
    change ((u*v).1 : Option (Space r p)) = none
    rw [hm, hu]
    simp [meetOpt] <;> rfl
  | edge => exact False.elim hu
  | pt i j =>
    cases y with
    | nil =>
      change (v.1 : Option (Space r p)) = none at hv
      change ((u*v).1 : Option (Space r p)) = none
      rw [hm, hv]
      cases (u.1 : Option (Space r p)) <;> simp [meetOpt] <;> rfl
    | edge => exact False.elim hv
    | pt k l =>
      obtain ⟨hij,rfl⟩ := hu
      obtain ⟨hkl,rfl⟩ := hv
      have he : encode (p := p) i = move ((mat (p := p) i j).2) (encode k) ↔ j = k := by
        change (i.1, enc r p i.2) = (k.1, (enc r p i.2 * (enc r p j.2)⁻¹) * enc r p k.2) ↔ _
        have hh : (enc r p j.2)⁻¹ * enc r p k.2 = 1 ↔ j.2 = k.2 := by
          constructor
          · intro hh
            apply enc_inj r p
            have h' := congrArg (fun z : KGrp r p => enc r p j.2 * z) hh
            simpa [← mul_assoc] using h'.symm
          · intro h
            rw [h, inv_mul_cancel]
        simp [hij, mul_assoc, Prod.ext_iff, hh]
      change lab (if j = k then Bad.pt i l else Bad.nil) _
      by_cases hjk : j = k
      · subst k
        rw [if_pos rfl]
        refine ⟨hij.trans hkl, Prod.ext ?_ ?_⟩
        · change meetOpt _ (some (encode (p := p) i)) (some (move ((mat (p := p) i j).2) (encode j))) = some (encode i)
          simp [meetOpt, he.mpr rfl]
        · change (enc r p i.2 * (enc r p j.2)⁻¹) * (enc r p j.2 * (enc r p l.2)⁻¹) = _
          simp [mat, mul_assoc]
      · rw [if_neg hjk]
        change meetOpt _ (some (encode (p := p) i)) (some (move ((mat (p := p) i j).2) (encode k))) = none
        simp [meetOpt, he, hjk]
set_option maxHeartbeats 500000 in
lemma bf_mem (r p q : ℕ) [NeZero r] (hp : p.Prime) (hq : q.Prime) : BF r q ∈ semidirect Sl (Gp p) := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero q := ⟨hq.ne_zero⟩
  have lab_mem {x : Bad r} {z : Proto r p} (h : lab x z) : x ∈ BI r q := by
    apply (bf_iff r q x).2
    cases x with
    | nil => exact Or.inl rfl
    | pt i j => exact Or.inr ⟨i,j,h.1,rfl⟩
    | edge => exact False.elim h
  let U : Subsemigroup (Proto r p) :=
    { carrier := {z | ∃ x, lab x z}
      mul_mem' := by rintro u v ⟨x,hx⟩ ⟨y,hy⟩; exact ⟨x*y,lab_mul hx hy⟩ }
  have hU (z : U) : ∃ x : Bad r, lab x z.val := z.property
  let f : U →ₙ* BF r q :=
    { toFun := fun z => ⟨(hU z).choose, lab_mem (hU z).choose_spec⟩
      map_mul' := fun u v => Subtype.ext (lab_uniq (hU (u*v)).choose_spec (lab_mul (hU u).choose_spec (hU v).choose_spec)) }
  have hnil : (Bad.nil : Bad r) ∈ BI r q := (bf_iff r q _).2 (Or.inl rfl)
  intro V hV hgen
  apply hV.2.1 (BF r q) (Proto r p) (hgen ⟨Flat (Space r p), KGrp r p, flat_sl _, k_gp r p, factOpt r p, rfl⟩) ⟨⟨Bad.nil,hnil⟩⟩
  refine ⟨U,f,?_⟩
  intro x
  have hs : ∃ z : Proto r p, lab x.val z := by
    rcases (bf_iff r q _).1 x.property with h | ⟨i,j,h,hx⟩
    · rw [h]; exact ⟨(none,1),rfl⟩
    · rw [hx]; exact ⟨mat i j,h,rfl⟩
  obtain ⟨z,hz⟩ := hs
  exact ⟨⟨z,⟨x.val,hz⟩⟩, Subtype.ext (lab_uniq (hU ⟨z,⟨x.val,hz⟩⟩).choose_spec hz)⟩
lemma bad_mal (r p q : ℕ) [NeZero r] (hp : p.Prime) (hq : q.Prime) :
    BS r ∈ malcev (semidirect Sl (Gp p)) (Gp q) := by
  refine ⟨⟨bad_finite r, ⟨Bad.nil⟩⟩, Cy q, cy_gp q hq, br r q, ?_, bf_mem r p q hp hq⟩
  exact fun x => ⟨Multiplicative.ofAdd (grade r q x), Or.inr rfl⟩

end OMA

open OMA in
theorem OMA.solution : type_of% @OMA.S_mo_202348.main := by
  intro p q hp hq _ heq
  obtain ⟨r, hle, hr⟩ := Nat.exists_infinite_primes (max p q + 1)
  let : NeZero r := ⟨hr.ne_zero⟩
  have hm := bad_mal r p q hp hq
  rw [← heq] at hm
  obtain ⟨_, E,G,hE,hG,hn,a,U,f,hf⟩ := outer_cov hp hq hr (by omega) (by omega) hm
  let : Fact (E ∈ Sl) := ⟨hE⟩
  exact hn (bad_dvd_card r a f hf)
