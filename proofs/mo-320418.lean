import OMAStatements.S_mo_320418
import Mathlib

-- Credit: @pankajarm

namespace OMA.S_mo_320418

section Gen
variable {α : Type} {R : List (Signed α) → List (Signed α) → Prop}

theorem pmk_append (u v : List (Signed α)) :
    (pmk (u ++ v) : PresentGroup α R) = pmk u * pmk v := rfl

theorem pmk_nil : (pmk [] : PresentGroup α R) = 1 := rfl

theorem pmk_inv (u : List (Signed α)) : (pmk (invWord u) : PresentGroup α R) = (pmk u)⁻¹ := rfl

theorem pmk_comm (u v : List (Signed α)) :
    (pmk (commWord u v) : PresentGroup α R) = gcomm (pmk u) (pmk v) := rfl

theorem pmk_cons_true (a : α) (t : List (Signed α)) :
    (pmk ((a, true) :: t) : PresentGroup α R) = pgen a * pmk t := rfl

theorem pmk_cons_false (a : α) (t : List (Signed α)) :
    (pmk ((a, false) :: t) : PresentGroup α R) = (pgen a)⁻¹ * pmk t := rfl

theorem pres_hom_ext {G : Type*} [Group G] (φ ψ : PresentGroup α R →* G)
    (h : ∀ a, φ (pgen a) = ψ (pgen a)) (x : PresentGroup α R) : φ x = ψ x := by
  induction x using Quot.ind with
  | mk w =>
    show φ (pmk w) = ψ (pmk w)
    induction w with
    | nil => rw [pmk_nil, map_one, map_one]
    | cons x t ih =>
      rcases x with ⟨a, b⟩
      cases b
      · rw [pmk_cons_false, map_mul, map_mul, map_inv, map_inv, h, ih]
      · rw [pmk_cons_true, map_mul, map_mul, h, ih]

theorem presentLift_pgen {G : Type*} [Group G] (f : α → G)
    (hR : ∀ u v, R u v → evalWord f u = evalWord f v) (a : α) :
    presentLift f hR (pgen a) = f a := by
  show f a * 1 = f a
  exact mul_one _

theorem presentMapOpt_pgen_some {β : Type} {R₂ : List (Signed β) → List (Signed β) → Prop}
    (f : α → Option β)
    (hR : ∀ u v, R u v → GroupRel R₂ (mapWordOpt f u) (mapWordOpt f v)) (a : α) (b : β)
    (h : f a = some b) : presentMapOpt f hR (pgen a) = pgen b := by
  unfold presentMapOpt
  rw [presentLift_pgen]
  simp only [h]

theorem presentMapOpt_pgen_none {β : Type} {R₂ : List (Signed β) → List (Signed β) → Prop}
    (f : α → Option β)
    (hR : ∀ u v, R u v → GroupRel R₂ (mapWordOpt f u) (mapWordOpt f v)) (a : α)
    (h : f a = none) : presentMapOpt f hR (pgen a) = 1 := by
  unfold presentMapOpt
  rw [presentLift_pgen]
  simp only [h]

theorem evalWord_pmk {G : Type*} [Group G] (φ : PresentGroup α R →* G) (w : List (Signed α)) :
    evalWord (fun a => φ (pgen a)) w = φ (pmk w) := by
  induction w with
  | nil => rw [pmk_nil, map_one]; rfl
  | cons x t ih =>
    rcases x with ⟨a, b⟩
    cases b
    · rw [pmk_cons_false, map_mul, map_inv, ← ih]; rfl
    · rw [pmk_cons_true, map_mul, ← ih]; rfl

theorem evalWord_append {G : Type*} [Group G] (f : α → G) (u v : List (Signed α)) :
    evalWord f (u ++ v) = evalWord f u * evalWord f v := by
  induction u with
  | nil => simp [evalWord]
  | cons x t ih =>
    rcases x with ⟨a, b⟩
    cases b <;> simp [evalWord, ih, mul_assoc]

theorem evalWord_inv {G : Type*} [Group G] (f : α → G) (u : List (Signed α)) :
    evalWord f (invWord u) = (evalWord f u)⁻¹ := by
  induction u with
  | nil => simp [evalWord, invWord]
  | cons x t ih =>
    rcases x with ⟨a, b⟩
    cases b <;> simp [evalWord, invWord, evalWord_append, ih]

theorem evalWord_comm {G : Type*} [Group G] (f : α → G) (u v : List (Signed α)) :
    evalWord f (commWord u v) = gcomm (evalWord f u) (evalWord f v) := by
  simp [commWord, gcomm, evalWord_append, evalWord_inv, mul_assoc]

end Gen

/-! The auxiliary class-two group. -/

structure EE (k l : ℕ) where
  a : Grid k l → ℤ
  q : Grid k l → Grid k l → ℤ

def mm {k l : ℕ} (x y : Grid k l) : ℤ := if x.2.val < y.2.val ∧ x.1 ≠ y.1 then 1 else 0

theorem EE.ext' {k l : ℕ} {X Y : EE k l} (h1 : X.a = Y.a) (h2 : X.q = Y.q) : X = Y := by
  cases X; cases Y; simp only at h1 h2; subst h1; subst h2; rfl

instance instGroupEE (k l : ℕ) : Group (EE k l) where
  mul X Y := ⟨X.a + Y.a, fun x y => X.q x y + Y.q x y + mm x y * X.a x * Y.a y⟩
  one := ⟨0, 0⟩
  inv X := ⟨-X.a, fun x y => -X.q x y + mm x y * X.a x * X.a y⟩
  mul_assoc X Y Z := by
    apply EE.ext'
    · show X.a + Y.a + Z.a = X.a + (Y.a + Z.a); ring
    · funext x y
      show X.q x y + Y.q x y + mm x y * X.a x * Y.a y + Z.q x y + mm x y * (X.a x + Y.a x) * Z.a y
        = X.q x y + (Y.q x y + Z.q x y + mm x y * Y.a x * Z.a y) + mm x y * X.a x * (Y.a y + Z.a y)
      ring
  one_mul X := by
    apply EE.ext'
    · show 0 + X.a = X.a; simp
    · funext x y; show 0 + X.q x y + mm x y * 0 * X.a y = X.q x y; ring
  mul_one X := by
    apply EE.ext'
    · show X.a + 0 = X.a; simp
    · funext x y; show X.q x y + 0 + mm x y * X.a x * 0 = X.q x y; ring
  inv_mul_cancel X := by
    apply EE.ext'
    · show -X.a + X.a = 0; simp
    · funext x y
      show -X.q x y + mm x y * X.a x * X.a y + X.q x y + mm x y * (-X.a x) * X.a y = 0
      ring

section EEs
variable {k l : ℕ}

theorem EE.mul_a (X Y : EE k l) : (X * Y).a = X.a + Y.a := rfl
theorem EE.mul_q (X Y : EE k l) (x y : Grid k l) :
    (X * Y).q x y = X.q x y + Y.q x y + mm x y * X.a x * Y.a y := rfl
theorem EE.inv_a (X : EE k l) : (X⁻¹).a = -X.a := rfl
theorem EE.inv_q (X : EE k l) (x y : Grid k l) :
    (X⁻¹).q x y = -X.q x y + mm x y * X.a x * X.a y := rfl
theorem EE.one_a : (1 : EE k l).a = 0 := rfl
theorem EE.one_q : (1 : EE k l).q = 0 := rfl

theorem EE.central {X : EE k l} (hX : X.a = 0) (Y : EE k l) : X * Y = Y * X := by
  apply EE.ext'
  · rw [EE.mul_a, EE.mul_a, hX]; simp
  · funext x y
    rw [EE.mul_q, EE.mul_q, hX]; simp; ring

theorem EE.gcomm_a (X Y : EE k l) : (gcomm X Y).a = 0 := by
  simp only [gcomm, EE.mul_a, EE.inv_a]; abel

theorem EE.gcomm_central {X : EE k l} (hX : X.a = 0) (Y : EE k l) : gcomm X Y = 1 := by
  simp only [gcomm]
  rw [EE.central hX Y]; group

def gE (x : Grid k l) : EE k l := ⟨fun y => if y = x then 1 else 0, 0⟩

theorem gE_comm (x y : Grid k l) : gcomm (gE x) (gE y) =
    ⟨0, fun s t => mm s t * ((if s = x then 1 else 0) * (if t = y then 1 else 0) -
      (if s = y then 1 else 0) * (if t = x then 1 else 0))⟩ := by
  apply EE.ext'
  · exact EE.gcomm_a _ _
  · funext s t
    simp only [gcomm, EE.mul_q, EE.mul_a, EE.inv_q, EE.inv_a, gE, Pi.add_apply, Pi.neg_apply,
      Pi.zero_apply]
    ring

end EEs

section Main1
variable {d : Option ℕ} {k l : ℕ}

theorem canon_pgen (x : Grid k l) : canonMap d k l (pgen x) = pgen x :=
  presentMapOpt_pgen_some _ _ x x rfl

theorem gcomm_map {G H : Type*} [Group G] [Group H] (φ : G →* H) (a b : G) :
    φ (gcomm a b) = gcomm (φ a) (φ b) := by simp [gcomm]

theorem gcomm_inv' {G : Type*} [Group G] (a b : G) : gcomm a b = (gcomm b a)⁻¹ := by
  simp [gcomm, mul_assoc]

theorem gcomm_one_right {G : Type*} [Group G] (a : G) : gcomm a 1 = 1 := by simp [gcomm]
theorem gcomm_one_left {G : Type*} [Group G] (a : G) : gcomm 1 a = 1 := by simp [gcomm]

theorem ker_of_gen {g : SrcGroup d k l} (h : InOffDiagNormGen d k l g) :
    canonMap d k l g = 1 := by
  induction h with
  | one => exact map_one _
  | gen_conj g i₁ i₂ hi j₁ j₂ hj =>
    have := (offDiagCommKer d k l i₁ i₂ hi j₁ j₂).property
    change canonMap d k l (gcomm (srcGen d k l i₁ j₁) (srcGen d k l i₂ j₂)) = 1 at this
    rw [map_mul, map_mul, map_inv, this]; group
  | mul _ _ iha ihb => rw [map_mul, iha, ihb, one_mul]
  | inv _ ih => rw [map_inv, ih, inv_one]

def NG (d : Option ℕ) (k l : ℕ) : Subgroup (SrcGroup d k l) where
  carrier := {g | InOffDiagNormGen d k l g}
  one_mem' := InOffDiagNormGen.one
  mul_mem' := InOffDiagNormGen.mul
  inv_mem' := InOffDiagNormGen.inv

theorem NG_conj (x : SrcGroup d k l) (h : InOffDiagNormGen d k l x) (g : SrcGroup d k l) :
    InOffDiagNormGen d k l (g * x * g⁻¹) := by
  induction h with
  | one => simpa using InOffDiagNormGen.one (d := d) (k := k) (l := l)
  | gen_conj h i₁ i₂ hi j₁ j₂ hj =>
    have := InOffDiagNormGen.gen_conj (g * h) i₁ i₂ hi j₁ j₂ hj
    convert this using 1; group
  | mul ha hb iha ihb =>
    have := InOffDiagNormGen.mul iha ihb
    convert this using 1; group
  | inv ha ih =>
    have := InOffDiagNormGen.inv ih
    convert this using 1; group

instance NG_normal : (NG d k l).Normal := ⟨fun n hn g => NG_conj n hn g⟩

theorem gen_comm_mem (i₁ i₂ : Fin k) (hi : i₁ ≠ i₂) (j₁ j₂ : Fin l) :
    InOffDiagNormGen d k l (gcomm (srcGen d k l i₁ j₁) (srcGen d k l i₂ j₂)) := by
  rcases lt_trichotomy j₁.val j₂.val with h | h | h
  · have := InOffDiagNormGen.gen_conj (d := d) 1 i₁ i₂ hi j₁ j₂ h
    simpa using this
  · have hj : j₁ = j₂ := Fin.ext h
    subst hj
    have : gcomm (srcGen d k l i₁ j₁) (srcGen d k l i₂ j₁) = 1 := by
      show (pmk (commWord [((i₁, j₁), true)] [((i₂, j₁), true)]) : SrcGroup d k l) = pmk []
      exact Quot.sound (GroupRel.of_rel (Or.inl ⟨i₁, i₂, j₁, rfl, rfl⟩))
    rw [this]; exact InOffDiagNormGen.one
  · rw [gcomm_inv']
    have := InOffDiagNormGen.gen_conj (d := d) 1 i₂ i₁ (Ne.symm hi) j₂ j₁ h
    simp only [one_mul, inv_one, mul_one] at this
    exact InOffDiagNormGen.inv this

theorem gen_of_ker {g : SrcGroup d k l} (h : canonMap d k l g = 1) :
    InOffDiagNormGen d k l g := by
  let L : TgtGroup d k l →* SrcGroup d k l ⧸ NG d k l :=
    presentLift (fun x => (QuotientGroup.mk (pgen x) : SrcGroup d k l ⧸ NG d k l)) (by
      intro u v huv
      have e : ∀ w, evalWord (fun x => (QuotientGroup.mk (pgen x) : SrcGroup d k l ⧸ NG d k l)) w
          = (QuotientGroup.mk (pmk w : SrcGroup d k l)) :=
        fun w => evalWord_pmk (QuotientGroup.mk' (NG d k l)) w
      rw [e, e]
      rcases huv with ⟨i₁, i₂, j₁, j₂, hi, rfl, rfl⟩ | hn
      · show (QuotientGroup.mk (gcomm (srcGen d k l i₁ j₁) (srcGen d k l i₂ j₂)) :
          SrcGroup d k l ⧸ NG d k l) = QuotientGroup.mk 1
        rw [QuotientGroup.mk_one]
        exact (QuotientGroup.eq_one_iff _).mpr (gen_comm_mem i₁ i₂ hi j₁ j₂)
      · have : (pmk u : SrcGroup d k l) = pmk v := Quot.sound (GroupRel.of_rel (Or.inr hn))
        rw [this])
  have key : ∀ x, (L.comp (canonMap d k l)) x = (QuotientGroup.mk' (NG d k l)) x :=
    fun x => pres_hom_ext _ _ (fun a => by
      simp only [MonoidHom.comp_apply, canon_pgen, QuotientGroup.mk'_apply]
      exact presentLift_pgen _ _ a) x
  have := key g
  simp only [MonoidHom.comp_apply, h, map_one, QuotientGroup.mk'_apply] at this
  exact (QuotientGroup.eq_one_iff g).mp this.symm

theorem ker_iff_gen (g : SrcGroup d k l) : canonMap d k l g = 1 ↔ InOffDiagNormGen d k l g :=
  ⟨gen_of_ker, ker_of_gen⟩

theorem eval_nilp_EE (m : ℕ) (hm : 2 ≤ m) (f : Fin (m + 1) → List (Signed (Grid k l))) :
    evalWord gE (nilpCommWord m f) = 1 := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  obtain ⟨m'', rfl⟩ : ∃ m'', m' = m'' + 1 := ⟨m' - 1, by omega⟩
  simp only [nilpCommWord, evalWord_comm]
  exact EE.gcomm_central (EE.gcomm_a _ _) _

def Phi (d : Option ℕ) (hd : ValidVariety d) (k l : ℕ) : SrcGroup d k l →* EE k l :=
  presentLift gE (by
    intro u v h
    rcases h with ⟨i₁, i₂, j, rfl, rfl⟩ | hn
    · rw [evalWord_comm]
      simp only [evalWord, mul_one]
      rw [gE_comm]
      apply EE.ext'
      · rfl
      · funext s t
        show _ = (0 : ℤ)
        dsimp only
        unfold mm
        split_ifs <;> simp_all
    · cases d with
      | none => exact hn.elim
      | some m =>
        obtain ⟨f, rfl, rfl⟩ := hn
        rw [eval_nilp_EE m hd f]; rfl)

theorem Phi_pgen (hd : ValidVariety d) (x : Grid k l) : Phi d hd k l (pgen x) = gE x :=
  presentLift_pgen _ _ x

end Main1

section Main2
variable {d : Option ℕ} (hd : ValidVariety d) {k l : ℕ}

theorem Phi_gen_a {g : SrcGroup d k l} (hg : InOffDiagNormGen d k l g) :
    (Phi d hd k l g).a = 0 := by
  induction hg with
  | one => rw [map_one]; rfl
  | gen_conj g i₁ i₂ hi j₁ j₂ hj =>
    rw [map_mul, map_mul, map_inv, EE.mul_a, EE.mul_a, EE.inv_a, gcomm_map, EE.gcomm_a]; abel
  | mul _ _ iha ihb => rw [map_mul, EE.mul_a, iha, ihb]; simp
  | inv _ ih => rw [map_inv, EE.inv_a, ih]; simp

theorem Phi_ker_a {g : SrcGroup d k l} (h : canonMap d k l g = 1) :
    (Phi d hd k l g).a = 0 := Phi_gen_a hd (gen_of_ker h)

def thr (z : SrcGroup d k l) : FreeKer k l :=
  fun p q => (Phi d hd k l z).q (q.1.1, p.1.1) (q.1.2, p.1.2)

theorem thr_mul {u : SrcGroup d k l} (hu : (Phi d hd k l u).a = 0) (v : SrcGroup d k l) :
    thr hd (u * v) = thr hd u + thr hd v := by
  funext p q
  simp only [thr, map_mul, EE.mul_q, hu, Pi.add_apply, Pi.zero_apply]; ring

theorem thr_inv {u : SrcGroup d k l} (hu : (Phi d hd k l u).a = 0) :
    thr hd u⁻¹ = -thr hd u := by
  funext p q
  simp only [thr, map_inv, EE.inv_q, hu, Pi.neg_apply, Pi.zero_apply]; ring

theorem thr_one : thr hd (1 : SrcGroup d k l) = 0 := by
  funext p q
  simp only [thr, map_one]; rfl

theorem Phi_conj {c : SrcGroup d k l} (hc : (Phi d hd k l c).a = 0) (g : SrcGroup d k l) :
    Phi d hd k l (g * c * g⁻¹) = Phi d hd k l c := by
  rw [map_mul, map_mul, map_inv, ← EE.central hc]; group

theorem thr_gen (i₁ i₂ : Fin k) (hi : i₁ ≠ i₂) (j₁ j₂ : Fin l) (hj : j₁.val < j₂.val) :
    thr hd (gcomm (srcGen d k l i₁ j₁) (srcGen d k l i₂ j₂)) = freeKerBasis j₁ j₂ i₁ i₂ := by
  funext p q
  simp only [thr, gcomm_map, srcGen, Phi_pgen, gE_comm, freeKerBasis]
  obtain ⟨⟨pa, pb⟩, hp⟩ := p
  obtain ⟨⟨qa, qb⟩, hq⟩ := q
  simp only at hp hq ⊢
  unfold mm
  simp only [Prod.mk.injEq]
  split_ifs <;> simp_all <;> omega

theorem Phi_commGN {x : SrcGroup d k l} (hx : InCommGN d k l x) : Phi d hd k l x = 1 := by
  induction hx with
  | one => exact map_one _
  | comm g z =>
    rw [gcomm_map, gcomm_inv', EE.gcomm_central (Phi_ker_a hd z.property), inv_one]
  | mul _ _ iha ihb => rw [map_mul, iha, ihb, one_mul]
  | inv _ ih => rw [map_inv, ih, inv_one]

def theta (d : Option ℕ) (hd : ValidVariety d) (k l : ℕ) : KerCoinv d k l → FreeKer k l :=
  Quot.lift (fun z => thr hd z.val) (fun u v h => by
    have := Phi_commGN hd h
    rw [map_mul, map_inv, mul_inv_eq_one] at this
    show thr hd u.val = thr hd v.val
    unfold thr; rw [this])

theorem theta_mk (z : KerCanon d k l) : theta d hd k l (kerToCoinv d k l z) = thr hd z.val := rfl

def HC (d : Option ℕ) (k l : ℕ) : Subgroup (SrcGroup d k l) where
  carrier := {g | InCommGN d k l g}
  one_mem' := InCommGN.one
  mul_mem' := InCommGN.mul
  inv_mem' := InCommGN.inv

theorem HC_conj (x : SrcGroup d k l) (h : InCommGN d k l x) (g : SrcGroup d k l) :
    InCommGN d k l (g * x * g⁻¹) := by
  induction h with
  | one => simpa using InCommGN.one (d := d) (k := k) (l := l)
  | comm h z =>
    have := InCommGN.comm (g * h * g⁻¹) ⟨g * z.val * g⁻¹, by simp [z.property]⟩
    convert this using 1; simp only [gcomm]; group
  | mul ha hb iha ihb =>
    have := InCommGN.mul iha ihb
    convert this using 1; group
  | inv ha ih =>
    have := InCommGN.inv ih
    convert this using 1; group

instance HC_normal : (HC d k l).Normal := ⟨fun n hn g => HC_conj n hn g⟩

theorem mk_central {z : SrcGroup d k l} (hz : canonMap d k l z = 1) :
    (QuotientGroup.mk z : SrcGroup d k l ⧸ HC d k l) ∈ Subgroup.center (SrcGroup d k l ⧸ HC d k l) := by
  rw [Subgroup.mem_center_iff]
  intro y
  induction y using QuotientGroup.induction_on with
  | H g =>
    have h1 : (QuotientGroup.mk (gcomm g z) : SrcGroup d k l ⧸ HC d k l) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (InCommGN.comm g ⟨z, hz⟩)
    simp only [gcomm, QuotientGroup.mk_mul, QuotientGroup.mk_inv] at h1
    have e : (QuotientGroup.mk g : SrcGroup d k l ⧸ HC d k l) * QuotientGroup.mk z =
        ((QuotientGroup.mk g : SrcGroup d k l ⧸ HC d k l) * QuotientGroup.mk z *
          (QuotientGroup.mk g)⁻¹ * (QuotientGroup.mk z)⁻¹) * QuotientGroup.mk z *
          QuotientGroup.mk g := by group
    rw [e, h1, one_mul]

instance cenCG : CommGroup (Subgroup.center (SrcGroup d k l ⧸ HC d k l)) :=
  { (Subgroup.center (SrcGroup d k l ⧸ HC d k l)).toGroup with
    mul_comm := fun a b => Subtype.ext (Subgroup.mem_center_iff.mp b.2 a.1) }

def cz (b : StrictPair l × OffDiagPair k) : Subgroup.center (SrcGroup d k l ⧸ HC d k l) :=
  ⟨QuotientGroup.mk (gcomm (srcGen d k l b.2.1.1 b.1.1.1) (srcGen d k l b.2.1.2 b.1.1.2)),
    mk_central (ker_of_gen (gen_comm_mem _ _ b.2.2 _ _))⟩

def Pc (ω : FreeKer k l) : Subgroup.center (SrcGroup d k l ⧸ HC d k l) :=
  ∏ b : StrictPair l × OffDiagPair k, (cz (d := d) b) ^ (ω b.1 b.2)

theorem mk_eq_Pc {g : SrcGroup d k l} (hg : InOffDiagNormGen d k l g) :
    (QuotientGroup.mk g : SrcGroup d k l ⧸ HC d k l) = (Pc (d := d) (thr hd g) : _) := by
  induction hg with
  | one =>
    rw [thr_one]
    simp [Pc]
  | gen_conj g i₁ i₂ hi j₁ j₂ hj =>
    have hc := ker_of_gen (gen_comm_mem (d := d) i₁ i₂ hi j₁ j₂)
    have ha := Phi_ker_a hd hc
    have e1 : thr hd (g * gcomm (srcGen d k l i₁ j₁) (srcGen d k l i₂ j₂) * g⁻¹) =
        freeKerBasis j₁ j₂ i₁ i₂ := by
      rw [← thr_gen hd i₁ i₂ hi j₁ j₂ hj]
      unfold thr; rw [Phi_conj hd ha]
    rw [e1]
    let b0 : StrictPair l × OffDiagPair k := (⟨(j₁, j₂), hj⟩, ⟨(i₁, i₂), hi⟩)
    have e2 : Pc (d := d) (freeKerBasis j₁ j₂ i₁ i₂) = cz b0 := by
      unfold Pc
      rw [Finset.prod_eq_single b0]
      · simp [freeKerBasis, b0]
      · intro b _ hb
        rw [freeKerBasis, if_neg, zpow_zero]
        rintro ⟨h1, h2⟩
        apply hb
        exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
      · simp
    rw [e2]
    show _ = QuotientGroup.mk (gcomm (srcGen d k l i₁ j₁) (srcGen d k l i₂ j₂))
    have hcen := mk_central hc
    rw [Subgroup.mem_center_iff] at hcen
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, hcen (QuotientGroup.mk g), mul_assoc,
      ← QuotientGroup.mk_mul, mul_inv_cancel, QuotientGroup.mk_one, mul_one]
  | mul ha hb iha ihb =>
    rw [thr_mul hd (Phi_gen_a hd ha), QuotientGroup.mk_mul, iha, ihb]
    simp only [Pc, Pi.add_apply, zpow_add, Finset.prod_mul_distrib, Subgroup.coe_mul]
  | inv ha ih =>
    rw [thr_inv hd (Phi_gen_a hd ha), QuotientGroup.mk_inv, ih]
    simp only [Pc, Pi.neg_apply, zpow_neg, Finset.prod_inv_distrib, Subgroup.coe_inv]

end Main2

section Main3
variable {d : Option ℕ} (hd : ValidVariety d) {k l : ℕ}

theorem theta_inj : Function.Injective (theta d hd k l) := by
  intro x y hxy
  induction x using Quot.ind with
  | mk u =>
  induction y using Quot.ind with
  | mk v =>
  have h1 : thr hd u.val = thr hd v.val := hxy
  have hu := mk_eq_Pc hd (gen_of_ker u.property)
  have hv := mk_eq_Pc hd (gen_of_ker v.property)
  rw [h1, ← hv] at hu
  have := (QuotientGroup.eq_iff_div_mem).mp hu
  rw [div_eq_mul_inv] at this
  exact Quot.sound this

theorem theta_surj : Function.Surjective (theta d hd k l) := by
  let S : AddSubgroup (FreeKer k l) :=
    { carrier := {ω | ∃ z : KerCanon d k l, thr hd z.val = ω}
      zero_mem' := ⟨⟨1, map_one _⟩, thr_one hd⟩
      add_mem' := by
        rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
        exact ⟨⟨u.val * v.val, by rw [map_mul, u.property, v.property, one_mul]⟩,
          thr_mul hd (Phi_ker_a hd u.property) _⟩
      neg_mem' := by
        rintro _ ⟨u, rfl⟩
        exact ⟨⟨u.val⁻¹, by rw [map_inv, u.property, inv_one]⟩,
          thr_inv hd (Phi_ker_a hd u.property)⟩ }
  have hb : ∀ (p : StrictPair l) (q : OffDiagPair k),
      freeKerBasis p.1.1 p.1.2 q.1.1 q.1.2 ∈ S := by
    intro p q
    exact ⟨⟨_, ker_of_gen (gen_comm_mem q.1.1 q.1.2 q.2 p.1.1 p.1.2)⟩,
      thr_gen hd _ _ q.2 _ _ p.2⟩
  intro ω
  have hω : ω = ∑ p : StrictPair l, ∑ q : OffDiagPair k,
      ω p q • freeKerBasis p.1.1 p.1.2 q.1.1 q.1.2 := by
    funext p' q'
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, freeKerBasis]
    rw [Finset.sum_eq_single p', Finset.sum_eq_single q']
    · simp
    · intro q _ hq
      rw [if_neg]
      · simp
      rintro ⟨-, h⟩; exact hq (Subtype.ext h.symm)
    · simp
    · intro p _ hp
      refine Finset.sum_eq_zero fun q _ => ?_
      rw [if_neg]
      · simp
      rintro ⟨h, -⟩; exact hp (Subtype.ext h.symm)
    · simp
  have : ω ∈ S := by
    rw [hω]
    exact AddSubgroup.sum_mem _ fun p _ => AddSubgroup.sum_mem _ fun q _ =>
      AddSubgroup.zsmul_mem _ (hb p q) _
  obtain ⟨z, hz⟩ := this
  exact ⟨kerToCoinv d k l z, hz⟩

theorem T_eq_aux (T : KerCoinv d k l → FreeKer k l)
    (hadd : ∀ u v : KerCanon d k l, ∀ h : canonMap d k l (u.val * v.val) = 1,
      T (kerToCoinv d k l ⟨u.val * v.val, h⟩) =
        freeKerAdd (T (kerToCoinv d k l u)) (T (kerToCoinv d k l v)))
    (h1 : T (kerToCoinv d k l ⟨1, map_one _⟩) = freeKerZero)
    (hgen : ∀ (i₁ i₂ : Fin k) (hi : i₁ ≠ i₂) (j₁ j₂ : Fin l), j₁.val < j₂.val →
      T (kerCoinvGen d k l i₁ i₂ hi j₁ j₂) = freeKerBasis j₁ j₂ i₁ i₂)
    (g : SrcGroup d k l) (hg : InOffDiagNormGen d k l g) :
    ∀ h : canonMap d k l g = 1, T (kerToCoinv d k l ⟨g, h⟩) = thr hd g := by
  induction hg with
  | one => intro h; rw [thr_one]; exact h1
  | gen_conj g i₁ i₂ hi j₁ j₂ hj =>
    intro h
    have hc := ker_of_gen (gen_comm_mem (d := d) i₁ i₂ hi j₁ j₂)
    have e : kerToCoinv d k l ⟨_, h⟩ = kerCoinvGen d k l i₁ i₂ hi j₁ j₂ :=
      Quot.sound (InCommGN.comm g ⟨_, hc⟩)
    rw [e, hgen _ _ hi _ _ hj, ← thr_gen hd i₁ i₂ hi j₁ j₂ hj]
    unfold thr; rw [Phi_conj hd (Phi_ker_a hd hc)]
  | mul ha hb iha ihb =>
    intro h
    rw [hadd ⟨_, ker_of_gen ha⟩ ⟨_, ker_of_gen hb⟩ h, iha, ihb, thr_mul hd (Phi_gen_a hd ha)]
    rfl
  | @inv a ha ih =>
    intro h
    have e := hadd ⟨a, ker_of_gen ha⟩ ⟨a⁻¹, h⟩ (by rw [mul_inv_cancel]; exact map_one _)
    have e1 : ∀ hh : canonMap d k l (a * a⁻¹) = 1,
        kerToCoinv d k l ⟨a * a⁻¹, hh⟩ = kerToCoinv d k l ⟨1, map_one _⟩ := by
      intro hh; congr 1; exact Subtype.ext (mul_inv_cancel a)
    dsimp only at e
    rw [e1, h1, ih] at e
    rw [thr_inv hd (Phi_gen_a hd ha)]
    funext p q
    have := congrFun (congrFun e p) q
    simp only [freeKerZero, freeKerAdd] at this
    simp only [Pi.neg_apply]
    linarith

theorem T_eq (T : KerCoinv d k l → FreeKer k l)
    (hadd : ∀ u v : KerCanon d k l, ∀ h : canonMap d k l (u.val * v.val) = 1,
      T (kerToCoinv d k l ⟨u.val * v.val, h⟩) =
        freeKerAdd (T (kerToCoinv d k l u)) (T (kerToCoinv d k l v)))
    (h1 : T (kerToCoinv d k l ⟨1, map_one _⟩) = freeKerZero)
    (hgen : ∀ (i₁ i₂ : Fin k) (hi : i₁ ≠ i₂) (j₁ j₂ : Fin l), j₁.val < j₂.val →
      T (kerCoinvGen d k l i₁ i₂ hi j₁ j₂) = freeKerBasis j₁ j₂ i₁ i₂) :
    T = theta d hd k l := by
  funext x
  induction x using Quot.ind with
  | mk z =>
  exact T_eq_aux hd T hadd h1 hgen z.val (gen_of_ker z.property) z.property

theorem theta_add (u v : KerCanon d k l) (h : canonMap d k l (u.val * v.val) = 1) :
    theta d hd k l (kerToCoinv d k l ⟨u.val * v.val, h⟩) =
      freeKerAdd (theta d hd k l (kerToCoinv d k l u)) (theta d hd k l (kerToCoinv d k l v)) :=
  thr_mul hd (Phi_ker_a hd u.property) _

theorem theta_one : theta d hd k l (kerToCoinv d k l ⟨1, map_one _⟩) = freeKerZero :=
  thr_one hd

theorem theta_gen (i₁ i₂ : Fin k) (hi : i₁ ≠ i₂) (j₁ j₂ : Fin l) (hj : j₁.val < j₂.val) :
    theta d hd k l (kerCoinvGen d k l i₁ i₂ hi j₁ j₂) = freeKerBasis j₁ j₂ i₁ i₂ :=
  thr_gen hd i₁ i₂ hi j₁ j₂ hj

theorem gen_triv (hkl : k ≤ 1 ∨ l ≤ 1) {g : SrcGroup d k l} (hg : InOffDiagNormGen d k l g) :
    g = 1 := by
  induction hg with
  | one => rfl
  | gen_conj g i₁ i₂ hi j₁ j₂ hj =>
    exfalso
    rcases hkl with h | h
    · exact hi (Fin.ext (by have := i₁.isLt; have := i₂.isLt; omega))
    · have := j₂.isLt; omega
  | mul _ _ iha ihb => rw [iha, ihb, one_mul]
  | inv _ ih => rw [ih, inv_one]

end Main3

section Rows
variable {d : Option ℕ} {k₁ k₂ l : ℕ}

theorem gen_pres {k l k' l' : ℕ} (ψ : SrcGroup d k l →* SrcGroup d k' l')
    (h : ∀ (i₁ i₂ : Fin k) (hi : i₁ ≠ i₂) (j₁ j₂ : Fin l), j₁.val < j₂.val →
      InOffDiagNormGen d k' l' (ψ (gcomm (srcGen d k l i₁ j₁) (srcGen d k l i₂ j₂))))
    {g : SrcGroup d k l} (hg : InOffDiagNormGen d k l g) : InOffDiagNormGen d k' l' (ψ g) := by
  induction hg with
  | one => rw [map_one]; exact InOffDiagNormGen.one
  | gen_conj g i₁ i₂ hi j₁ j₂ hj =>
    rw [map_mul, map_mul, map_inv]; exact NG_conj _ (h i₁ i₂ hi j₁ j₂ hj) _
  | mul _ _ iha ihb => rw [map_mul]; exact InOffDiagNormGen.mul iha ihb
  | inv _ ih => rw [map_inv]; exact InOffDiagNormGen.inv ih

theorem rowAdd_pgen (f : Fin k₁ → Fin k₂) (x : Grid k₁ l) :
    rowAddSrc d f (pgen x) = pgen (f x.1, x.2) :=
  presentMapOpt_pgen_some _ _ _ _ rfl

theorem rowDel_pgen_some (f : Fin k₁ → Fin k₂) (hf : Function.Injective f) (x : Grid k₂ l)
    (a : Fin k₁) (ha : f a = x.1) : rowDelSrc d f (pgen x) = pgen (a, x.2) := by
  have h : ∃ i, f i = x.1 := ⟨a, ha⟩
  refine presentMapOpt_pgen_some _ _ _ _ ?_
  show (if h : ∃ i, f i = x.1 then some (h.choose, x.2) else none) = some (a, x.2)
  rw [dif_pos h, hf (h.choose_spec.trans ha.symm)]

theorem rowDel_pgen_none (f : Fin k₁ → Fin k₂) (x : Grid k₂ l)
    (h : ¬ ∃ i, f i = x.1) : rowDelSrc d f (pgen x) = 1 := by
  refine presentMapOpt_pgen_none _ _ _ ?_
  show (if h : ∃ i, f i = x.1 then some (h.choose, x.2) else none) = none
  rw [dif_neg h]

theorem mm_row (f : Fin k₁ → Fin k₂) (hf : Function.Injective f) (x y : Grid k₁ l) :
    mm ((f x.1, x.2) : Grid k₂ l) (f y.1, y.2) = mm x y := by
  unfold mm
  have : (f x.1 ≠ f y.1) ↔ (x.1 ≠ y.1) := hf.ne_iff
  simp only [this]

noncomputable def RA (f : Fin k₁ → Fin k₂) (hf : Function.Injective f) : EE k₁ l →* EE k₂ l :=
  MonoidHom.mk' (fun X => ⟨fun x => if h : ∃ a, f a = x.1 then X.a (h.choose, x.2) else 0,
    fun x y => if h1 : ∃ a, f a = x.1 then if h2 : ∃ b, f b = y.1 then
      X.q (h1.choose, x.2) (h2.choose, y.2) else 0 else 0⟩) (by
    intro X Y
    apply EE.ext'
    · funext x
      simp only [EE.mul_a, Pi.add_apply]
      split_ifs <;> simp
    · funext x y
      simp only [EE.mul_q, EE.mul_a]
      by_cases h1 : ∃ a, f a = x.1
      · by_cases h2 : ∃ b, f b = y.1
        · simp only [dif_pos h1, dif_pos h2]
          have e : mm x y = mm ((h1.choose, x.2) : Grid k₁ l) (h2.choose, y.2) := by
            rw [← mm_row f hf]; simp only [h1.choose_spec, h2.choose_spec]
          rw [e]
        · simp only [dif_pos h1, dif_neg h2]; ring
      · simp only [dif_neg h1]; ring)

theorem RA_gE (f : Fin k₁ → Fin k₂) (hf : Function.Injective f) (x : Grid k₁ l) :
    RA f hf (gE x) = gE (f x.1, x.2) := by
  apply EE.ext'
  · funext y
    show (if h : ∃ a, f a = y.1 then (if ((h.choose, y.2) : Grid k₁ l) = x then (1 : ℤ) else 0)
      else 0) = if y = (f x.1, x.2) then 1 else 0
    by_cases h : ∃ a, f a = y.1
    · rw [dif_pos h]
      have hc := h.choose_spec
      obtain ⟨y1, y2⟩ := y
      obtain ⟨x1, x2⟩ := x
      simp only [Prod.mk.injEq] at hc ⊢
      by_cases e1 : h.choose = x1
      · rw [e1] at hc; subst hc; simp [e1]
      · have : y1 ≠ f x1 := by rw [← hc]; exact fun e => e1 (hf e)
        simp [e1, this]
    · rw [dif_neg h]
      have : y ≠ (f x.1, x.2) := by rintro rfl; exact h ⟨x.1, rfl⟩
      rw [if_neg this]
  · funext s t
    show (if h1 : ∃ a, f a = s.1 then if h2 : ∃ b, f b = t.1 then (0 : ℤ) else 0 else 0) = 0
    split_ifs <;> rfl

def RD (f : Fin k₁ → Fin k₂) (hf : Function.Injective f) : EE k₂ l →* EE k₁ l :=
  MonoidHom.mk' (fun X => ⟨fun x => X.a (f x.1, x.2),
    fun x y => X.q (f x.1, x.2) (f y.1, y.2)⟩) (by
    intro X Y
    apply EE.ext'
    · rfl
    · funext x y
      show _ = _ + _ + mm x y * _ * _
      rw [← mm_row f hf]; rfl)

theorem RD_gE (f : Fin k₁ → Fin k₂) (hf : Function.Injective f) (x : Grid k₂ l) :
    RD f hf (gE x) = if h : ∃ a, f a = x.1 then gE (h.choose, x.2) else 1 := by
  by_cases h : ∃ a, f a = x.1
  · rw [dif_pos h]
    apply EE.ext'
    · funext y
      show (if ((f y.1, y.2) : Grid k₂ l) = x then (1 : ℤ) else 0) =
        if y = (h.choose, x.2) then 1 else 0
      have hc := h.choose_spec
      obtain ⟨y1, y2⟩ := y
      obtain ⟨x1, x2⟩ := x
      simp only [Prod.mk.injEq] at hc ⊢
      have : (f y1 = x1) ↔ (y1 = h.choose) := by
        constructor
        · intro e; exact hf (e.trans hc.symm)
        · intro e; rw [e, hc]
      simp only [this]
    · rfl
  · rw [dif_neg h]
    apply EE.ext'
    · funext y
      show (if ((f y.1, y.2) : Grid k₂ l) = x then (1 : ℤ) else 0) = 0
      rw [if_neg]
      rintro rfl; exact h ⟨y.1, rfl⟩
    · rfl

theorem rowDel_add (f : Fin k₁ → Fin k₂) (hf : Function.Injective f) (x : SrcGroup d k₁ l) :
    rowDelSrc d f (rowAddSrc d f x) = x := by
  have := pres_hom_ext ((rowDelSrc d f).comp (rowAddSrc d f)) (MonoidHom.id _) (fun a => by
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply, rowAdd_pgen]
    exact rowDel_pgen_some f hf _ a.1 rfl) x
  exact this

variable (hd : ValidVariety d)

theorem Phi_rowAdd (f : Fin k₁ → Fin k₂) (hf : Function.Injective f) (x : SrcGroup d k₁ l) :
    Phi d hd k₂ l (rowAddSrc d f x) = RA f hf (Phi d hd k₁ l x) :=
  pres_hom_ext ((Phi d hd k₂ l).comp (rowAddSrc d f)) ((RA f hf).comp (Phi d hd k₁ l))
    (fun a => by
      simp only [MonoidHom.comp_apply, rowAdd_pgen, Phi_pgen, RA_gE]) x

theorem Phi_rowDel (f : Fin k₁ → Fin k₂) (hf : Function.Injective f) (x : SrcGroup d k₂ l) :
    Phi d hd k₁ l (rowDelSrc d f x) = RD f hf (Phi d hd k₂ l x) :=
  pres_hom_ext ((Phi d hd k₁ l).comp (rowDelSrc d f)) ((RD f hf).comp (Phi d hd k₂ l))
    (fun a => by
      simp only [MonoidHom.comp_apply, Phi_pgen, RD_gE]
      by_cases h : ∃ i, f i = a.1
      · rw [dif_pos h, rowDel_pgen_some f hf a h.choose h.choose_spec, Phi_pgen]
      · rw [dif_neg h, rowDel_pgen_none f a h, map_one]) x

theorem rowAdd_ker (f : Fin k₁ → Fin k₂) (hf : Function.Injective f) (z : KerCanon d k₁ l) :
    canonMap d k₂ l (rowAddSrc d f z.val) = 1 := by
  refine ker_of_gen (gen_pres _ (fun i₁ i₂ hi j₁ j₂ _ => ?_) (gen_of_ker z.property))
  rw [gcomm_map]
  simp only [srcGen, rowAdd_pgen]
  exact gen_comm_mem (f i₁) (f i₂) (hf.ne hi) j₁ j₂

theorem rowDel_ker (f : Fin k₁ → Fin k₂) (hf : Function.Injective f) (z : KerCanon d k₂ l) :
    canonMap d k₁ l (rowDelSrc d f z.val) = 1 := by
  refine ker_of_gen (gen_pres _ (fun i₁ i₂ hi j₁ j₂ _ => ?_) (gen_of_ker z.property))
  rw [gcomm_map]
  simp only [srcGen]
  by_cases h1 : ∃ a, f a = i₁
  · by_cases h2 : ∃ b, f b = i₂
    · rw [rowDel_pgen_some f hf (i₁, j₁) h1.choose h1.choose_spec,
        rowDel_pgen_some f hf (i₂, j₂) h2.choose h2.choose_spec]
      refine gen_comm_mem h1.choose h2.choose ?_ j₁ j₂
      intro e; apply hi; rw [← h1.choose_spec, ← h2.choose_spec, e]
    · rw [rowDel_pgen_none f (i₂, j₂) h2, gcomm_one_right]; exact InOffDiagNormGen.one
  · rw [rowDel_pgen_none f (i₁, j₁) h1, gcomm_one_left]; exact InOffDiagNormGen.one

theorem rows_part (f : Fin k₁ → Fin k₂) (hf : Function.Injective f) :
    (∀ x : SrcGroup d k₁ l, rowDelSrc d f (rowAddSrc d f x) = x) ∧
    (∀ z : KerCanon d k₁ l,
      ∃ hz : canonMap d k₂ l (rowAddSrc d f z.val) = 1,
        theta d hd k₂ l (kerToCoinv d k₂ l ⟨rowAddSrc d f z.val, hz⟩) =
        freeKerRowPush f (theta d hd k₁ l (kerToCoinv d k₁ l z))) ∧
    (∀ z : KerCanon d k₂ l,
      ∃ hz : canonMap d k₁ l (rowDelSrc d f z.val) = 1,
        theta d hd k₁ l (kerToCoinv d k₁ l ⟨rowDelSrc d f z.val, hz⟩) =
        freeKerRowPull f hf (theta d hd k₂ l (kerToCoinv d k₂ l z))) := by
  refine ⟨rowDel_add f hf, fun z => ⟨rowAdd_ker f hf z, ?_⟩, fun z => ⟨rowDel_ker f hf z, ?_⟩⟩
  · rw [theta_mk, theta_mk]
    funext p q
    simp only [thr, Phi_rowAdd hd f hf]
    rfl
  · rw [theta_mk, theta_mk]
    funext p q
    simp only [thr, Phi_rowDel hd f hf]
    rfl

end Rows

section Cols
variable {d : Option ℕ} {k l₁ l₂ : ℕ}

theorem mono_lt_iff (g : Fin l₁ → Fin l₂)
    (hg : ∀ a b : Fin l₁, a.val < b.val → (g a).val < (g b).val) (a b : Fin l₁) :
    (g a).val < (g b).val ↔ a.val < b.val := by
  constructor
  · intro h
    by_contra h'
    rcases Nat.lt_or_ge b.val a.val with h2 | h2
    · have := hg b a h2; omega
    · have : a = b := Fin.ext (by omega)
      subst this; omega
  · exact hg a b

theorem mono_inj (g : Fin l₁ → Fin l₂)
    (hg : ∀ a b : Fin l₁, a.val < b.val → (g a).val < (g b).val) : Function.Injective g := by
  intro a b h
  rcases lt_trichotomy a.val b.val with h1 | h1 | h1
  · have := hg a b h1; rw [h] at this; omega
  · exact Fin.ext h1
  · have := hg b a h1; rw [h] at this; omega

theorem colAdd_pgen (g : Fin l₁ → Fin l₂) (x : Grid k l₁) :
    colAddSrc d g (pgen x) = pgen (x.1, g x.2) :=
  presentMapOpt_pgen_some _ _ _ _ rfl

theorem colDel_pgen_some (g : Fin l₁ → Fin l₂) (hgi : Function.Injective g) (x : Grid k l₂)
    (a : Fin l₁) (ha : g a = x.2) : colDelSrc d g (pgen x) = pgen (x.1, a) := by
  have h : ∃ j, g j = x.2 := ⟨a, ha⟩
  refine presentMapOpt_pgen_some _ _ _ _ ?_
  show (if h : ∃ j, g j = x.2 then some (x.1, h.choose) else none) = some (x.1, a)
  rw [dif_pos h, hgi (h.choose_spec.trans ha.symm)]

theorem colDel_pgen_none (g : Fin l₁ → Fin l₂) (x : Grid k l₂)
    (h : ¬ ∃ j, g j = x.2) : colDelSrc d g (pgen x) = 1 := by
  refine presentMapOpt_pgen_none _ _ _ ?_
  show (if h : ∃ j, g j = x.2 then some (x.1, h.choose) else none) = none
  rw [dif_neg h]

variable (g : Fin l₁ → Fin l₂) (hg : ∀ a b : Fin l₁, a.val < b.val → (g a).val < (g b).val)
include hg

theorem mm_col (x y : Grid k l₁) :
    mm ((x.1, g x.2) : Grid k l₂) (y.1, g y.2) = mm x y := by
  unfold mm
  simp only [mono_lt_iff g hg]

noncomputable def CA : EE k l₁ →* EE k l₂ :=
  MonoidHom.mk' (fun X => ⟨fun x => if h : ∃ b, g b = x.2 then X.a (x.1, h.choose) else 0,
    fun x y => if h1 : ∃ a, g a = x.2 then if h2 : ∃ b, g b = y.2 then
      if hlt : h1.choose.val < h2.choose.val then
      X.q (x.1, h1.choose) (y.1, h2.choose) else 0 else 0 else 0⟩) (by
    intro X Y
    apply EE.ext'
    · funext x
      simp only [EE.mul_a, Pi.add_apply]
      split_ifs <;> simp
    · funext x y
      simp only [EE.mul_q]
      by_cases h1 : ∃ a, g a = x.2
      · by_cases h2 : ∃ b, g b = y.2
        · simp only [dif_pos h1, dif_pos h2]
          have e : mm x y = mm ((x.1, h1.choose) : Grid k l₁) (y.1, h2.choose) := by
            rw [← mm_col g hg]; simp only [h1.choose_spec, h2.choose_spec]
          by_cases hlt : h1.choose.val < h2.choose.val
          · simp only [dif_pos hlt]; rw [e]
          · simp only [dif_neg hlt]
            have : mm x y = 0 := by
              rw [e]; unfold mm; rw [if_neg]; rintro ⟨h, -⟩; exact hlt h
            rw [this]; ring
        · simp only [dif_pos h1, dif_neg h2]; ring
      · simp only [dif_neg h1]; ring)

theorem CA_gE (x : Grid k l₁) : CA g hg (gE x) = gE (x.1, g x.2) := by
  have hgi := mono_inj g hg
  apply EE.ext'
  · funext y
    show (if h : ∃ b, g b = y.2 then (if ((y.1, h.choose) : Grid k l₁) = x then (1 : ℤ) else 0)
      else 0) = if y = (x.1, g x.2) then 1 else 0
    by_cases h : ∃ b, g b = y.2
    · rw [dif_pos h]
      have hc := h.choose_spec
      obtain ⟨y1, y2⟩ := y
      obtain ⟨x1, x2⟩ := x
      simp only [Prod.mk.injEq] at hc ⊢
      by_cases e1 : h.choose = x2
      · rw [e1] at hc; subst hc; simp [e1]
      · have : y2 ≠ g x2 := by rw [← hc]; exact fun e => e1 (hgi e)
        simp [e1, this]
    · rw [dif_neg h]
      have : y ≠ (x.1, g x.2) := by rintro rfl; exact h ⟨x.2, rfl⟩
      rw [if_neg this]
  · funext s t
    show (if h1 : ∃ a, g a = s.2 then if h2 : ∃ b, g b = t.2 then
      if hlt : h1.choose.val < h2.choose.val then (0 : ℤ) else 0 else 0 else 0) = 0
    split_ifs <;> rfl

def CD : EE k l₂ →* EE k l₁ :=
  MonoidHom.mk' (fun X => ⟨fun x => X.a (x.1, g x.2),
    fun x y => X.q (x.1, g x.2) (y.1, g y.2)⟩) (by
    intro X Y
    apply EE.ext'
    · rfl
    · funext x y
      show _ = _ + _ + mm x y * _ * _
      rw [← mm_col g hg]; rfl)

theorem CD_gE (x : Grid k l₂) :
    CD g hg (gE x) = if h : ∃ a, g a = x.2 then gE (x.1, h.choose) else 1 := by
  have hgi := mono_inj g hg
  by_cases h : ∃ a, g a = x.2
  · rw [dif_pos h]
    apply EE.ext'
    · funext y
      show (if ((y.1, g y.2) : Grid k l₂) = x then (1 : ℤ) else 0) =
        if y = (x.1, h.choose) then 1 else 0
      have hc := h.choose_spec
      obtain ⟨y1, y2⟩ := y
      obtain ⟨x1, x2⟩ := x
      simp only [Prod.mk.injEq] at hc ⊢
      have : (g y2 = x2) ↔ (y2 = h.choose) := by
        constructor
        · intro e; exact hgi (e.trans hc.symm)
        · intro e; rw [e, hc]
      simp only [this]
    · rfl
  · rw [dif_neg h]
    apply EE.ext'
    · funext y
      show (if ((y.1, g y.2) : Grid k l₂) = x then (1 : ℤ) else 0) = 0
      rw [if_neg]
      rintro rfl; exact h ⟨y.2, rfl⟩
    · rfl

theorem colDel_add (x : SrcGroup d k l₁) : colDelSrc d g (colAddSrc d g x) = x := by
  have := pres_hom_ext ((colDelSrc d g).comp (colAddSrc d g)) (MonoidHom.id _) (fun a => by
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply, colAdd_pgen]
    exact colDel_pgen_some g (mono_inj g hg) _ a.2 rfl) x
  exact this

variable (hd : ValidVariety d)

theorem Phi_colAdd (x : SrcGroup d k l₁) :
    Phi d hd k l₂ (colAddSrc d g x) = CA g hg (Phi d hd k l₁ x) :=
  pres_hom_ext ((Phi d hd k l₂).comp (colAddSrc d g)) ((CA g hg).comp (Phi d hd k l₁))
    (fun a => by
      simp only [MonoidHom.comp_apply, colAdd_pgen, Phi_pgen, CA_gE]) x

theorem Phi_colDel (x : SrcGroup d k l₂) :
    Phi d hd k l₁ (colDelSrc d g x) = CD g hg (Phi d hd k l₂ x) :=
  pres_hom_ext ((Phi d hd k l₁).comp (colDelSrc d g)) ((CD g hg).comp (Phi d hd k l₂))
    (fun a => by
      simp only [MonoidHom.comp_apply, Phi_pgen, CD_gE]
      by_cases h : ∃ j, g j = a.2
      · rw [dif_pos h, colDel_pgen_some g (mono_inj g hg) a h.choose h.choose_spec, Phi_pgen]
      · rw [dif_neg h, colDel_pgen_none g a h, map_one]) x

theorem colAdd_ker (z : KerCanon d k l₁) :
    canonMap d k l₂ (colAddSrc d g z.val) = 1 := by
  refine ker_of_gen (gen_pres _ (fun i₁ i₂ hi j₁ j₂ _ => ?_) (gen_of_ker z.property))
  rw [gcomm_map]
  simp only [srcGen, colAdd_pgen]
  exact gen_comm_mem i₁ i₂ hi (g j₁) (g j₂)

theorem colDel_ker (z : KerCanon d k l₂) :
    canonMap d k l₁ (colDelSrc d g z.val) = 1 := by
  have hgi := mono_inj g hg
  refine ker_of_gen (gen_pres _ (fun i₁ i₂ hi j₁ j₂ _ => ?_) (gen_of_ker z.property))
  rw [gcomm_map]
  simp only [srcGen]
  by_cases h1 : ∃ a, g a = j₁
  · by_cases h2 : ∃ b, g b = j₂
    · rw [colDel_pgen_some g hgi (i₁, j₁) h1.choose h1.choose_spec,
        colDel_pgen_some g hgi (i₂, j₂) h2.choose h2.choose_spec]
      exact gen_comm_mem i₁ i₂ hi h1.choose h2.choose
    · rw [colDel_pgen_none g (i₂, j₂) h2, gcomm_one_right]; exact InOffDiagNormGen.one
  · rw [colDel_pgen_none g (i₁, j₁) h1, gcomm_one_left]; exact InOffDiagNormGen.one

theorem cols_part :
    (∀ x : SrcGroup d k l₁, colDelSrc d g (colAddSrc d g x) = x) ∧
    (∀ z : KerCanon d k l₁,
      ∃ hz : canonMap d k l₂ (colAddSrc d g z.val) = 1,
        theta d hd k l₂ (kerToCoinv d k l₂ ⟨colAddSrc d g z.val, hz⟩) =
        freeKerColPush g (theta d hd k l₁ (kerToCoinv d k l₁ z))) ∧
    (∀ z : KerCanon d k l₂,
      ∃ hz : canonMap d k l₁ (colDelSrc d g z.val) = 1,
        theta d hd k l₁ (kerToCoinv d k l₁ ⟨colDelSrc d g z.val, hz⟩) =
        freeKerColPull g hg (theta d hd k l₂ (kerToCoinv d k l₂ z))) := by
  refine ⟨colDel_add g hg, fun z => ⟨colAdd_ker g hg z, ?_⟩, fun z => ⟨colDel_ker g hg z, ?_⟩⟩
  · rw [theta_mk, theta_mk]
    funext p q
    simp only [thr, Phi_colAdd g hg hd]
    rfl
  · rw [theta_mk, theta_mk]
    funext p q
    simp only [thr, Phi_colDel g hg hd]
    rfl

end Cols

section Two
variable {k l : ℕ}

theorem comm_of_gcomm {G : Type*} [Group G] {X g : G} (h : gcomm X g = 1) : X * g = g * X := by
  calc X * g = (X * g * X⁻¹ * g⁻¹) * g * X := by group
    _ = g * X := by rw [show X * g * X⁻¹ * g⁻¹ = gcomm X g from rfl, h, one_mul]

theorem comm_central2 (a b c : SrcGroup (some 2) k l) : gcomm (gcomm a b) c = 1 := by
  induction a using Quot.ind with
  | mk u =>
  induction b using Quot.ind with
  | mk v =>
  induction c using Quot.ind with
  | mk w =>
  have : (pmk (nilpCommWord 2 ![u, v, w]) : SrcGroup (some 2) k l) = pmk [] :=
    Quot.sound (GroupRel.of_rel (Or.inr ⟨![u, v, w], rfl, rfl⟩))
  exact this

theorem central2 {z : SrcGroup (some 2) k l} (hz : InOffDiagNormGen (some 2) k l z)
    (g : SrcGroup (some 2) k l) : z * g = g * z := by
  induction hz generalizing g with
  | one => simp
  | gen_conj h i₁ i₂ hi j₁ j₂ hj =>
    have hc : ∀ y, gcomm (srcGen (some 2) k l i₁ j₁) (srcGen (some 2) k l i₂ j₂) * y =
        y * gcomm (srcGen (some 2) k l i₁ j₁) (srcGen (some 2) k l i₂ j₂) :=
      fun y => comm_of_gcomm (comm_central2 _ _ y)
    have e : h * gcomm (srcGen (some 2) k l i₁ j₁) (srcGen (some 2) k l i₂ j₂) * h⁻¹ =
        gcomm (srcGen (some 2) k l i₁ j₁) (srcGen (some 2) k l i₂ j₂) := by
      rw [← hc h, mul_assoc, mul_inv_cancel, mul_one]
    rw [e]; exact hc g
  | mul _ _ iha ihb => rw [mul_assoc, ihb, ← mul_assoc, iha, mul_assoc]
  | inv _ ih =>
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ih g, mul_assoc, mul_inv_cancel, mul_one]

theorem commGN_triv2 {x : SrcGroup (some 2) k l} (hx : InCommGN (some 2) k l x) : x = 1 := by
  induction hx with
  | one => rfl
  | comm g z =>
    show g * z.val * g⁻¹ * z.val⁻¹ = 1
    rw [mul_assoc g, central2 (gen_of_ker z.property) g⁻¹, ← mul_assoc, mul_inv_cancel, one_mul,
      mul_inv_cancel]
  | mul _ _ iha ihb => rw [iha, ihb, one_mul]
  | inv _ ih => rw [ih, inv_one]

theorem part_two :
    (∀ g z : SrcGroup (some 2) k l, canonMap (some 2) k l z = 1 → g * z * g⁻¹ = z) ∧
    Function.Bijective (kerToCoinv (some 2) k l) := by
  refine ⟨fun g z hz => ?_, ?_, ?_⟩
  · rw [← central2 (gen_of_ker hz) g, mul_assoc, mul_inv_cancel, mul_one]
  · intro u v h
    have := Quot.eqvGen_exact h
    clear h
    induction this with
    | rel a b hab =>
      exact Subtype.ext (mul_inv_eq_one.mp (commGN_triv2 hab))
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  · intro x
    obtain ⟨a, ha⟩ := Quot.exists_rep x
    exact ⟨a, ha⟩

end Two

theorem canon_surj (d : Option ℕ) (k l : ℕ) : Function.Surjective (canonMap d k l) := by
  intro y
  induction y using Quot.ind with
  | mk w =>
  show ∃ x, canonMap d k l x = pmk w
  induction w with
  | nil => exact ⟨1, map_one _⟩
  | cons x t ih =>
    obtain ⟨z, hz⟩ := ih
    rcases x with ⟨a, b⟩
    cases b
    · refine ⟨(pgen a)⁻¹ * z, ?_⟩
      rw [map_mul, map_inv, canon_pgen, hz]; rfl
    · refine ⟨pgen a * z, ?_⟩
      rw [map_mul, canon_pgen, hz]; rfl

end OMA.S_mo_320418

theorem OMA.solution : type_of% @OMA.S_mo_320418.main := by
  refine ⟨fun d hd => ⟨fun k l => ⟨OMA.S_mo_320418.canon_surj d k l,
      fun g => OMA.S_mo_320418.ker_iff_gen g⟩,
    ⟨OMA.S_mo_320418.theta d hd, fun k l => ⟨⟨OMA.S_mo_320418.theta_inj hd,
      OMA.S_mo_320418.theta_surj hd⟩, fun u v => OMA.S_mo_320418.theta_add hd u v _,
      OMA.S_mo_320418.theta_one hd,
      fun i₁ i₂ hi j₁ j₂ hj => OMA.S_mo_320418.theta_gen hd i₁ i₂ hi j₁ j₂ hj⟩,
      fun θ' hadd h1 hgen => funext fun k => funext fun l =>
        OMA.S_mo_320418.T_eq hd (θ' k l) (fun u v _ => hadd k l u v) (h1 k l) (hgen k l),
      fun f hf => OMA.S_mo_320418.rows_part hd f hf,
      fun g hg => OMA.S_mo_320418.cols_part g hg hd⟩, ?_, ?_⟩,
    fun k l => OMA.S_mo_320418.part_two⟩
  · intro k l hk hl h
    have := congrArg (OMA.S_mo_320418.theta d hd k l) h
    rw [OMA.S_mo_320418.theta_gen hd _ _ _ _ _ (by simp), OMA.S_mo_320418.theta_one] at this
    have := congrFun (congrFun this ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩)
      ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩
    simp [OMA.S_mo_320418.freeKerBasis, OMA.S_mo_320418.freeKerZero] at this
  · intro k l hkl
    exact (injective_iff_map_eq_one _).mpr fun g h =>
      OMA.S_mo_320418.gen_triv hkl (OMA.S_mo_320418.gen_of_ker h)
