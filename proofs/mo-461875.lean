import OMAStatements.S_mo_461875

-- Counterexample of Jónsson and Herrmann: glue the subspace lattices over F₂ and F₃.
-- Credit: @apullin

namespace OMA.Mo461875

open OMA.S_mo_461875

private theorem commute_join {X : Type} {s t : Setoid X} (h : Commutes s t)
    (x z : X) : (s ⊔ t) x z ↔ ∃ y, s x y ∧ t y z := by
  have swap : ∀ {a b c}, t a b → s b c → ∃ d, s a d ∧ t d c := by
    intro a b c hab hbc
    obtain ⟨d, hcd, hda⟩ := h c b a (s.symm' hbc) (t.symm' hab)
    exact ⟨d, s.symm' hda, t.symm' hcd⟩
  let u : Setoid X := ⟨fun a c => ∃ b, s a b ∧ t b c, by
    constructor
    · intro a
      exact ⟨a, s.refl' a, t.refl' a⟩
    · rintro a c ⟨b, hab, hbc⟩
      exact swap (t.symm' hbc) (s.symm' hab)
    · rintro a c e ⟨b, hab, hbc⟩ ⟨d, hcd, hde⟩
      obtain ⟨k, hbk, hkd⟩ := swap hbc hcd
      exact ⟨k, s.trans' hab hbk, t.trans' hkd hde⟩⟩
  have hs : s ≤ u := fun _ y hxy => ⟨y, hxy, t.refl' y⟩
  have ht : t ≤ u := fun x _ hxy => ⟨x, s.refl' x, hxy⟩
  exact ⟨(sup_le hs ht ·), fun ⟨y, hxy, hyz⟩ =>
    (s ⊔ t).trans' ((le_sup_left : s ≤ s ⊔ t) hxy) ((le_sup_right : t ≤ s ⊔ t) hyz)⟩

/-- A realization of the meet and join as intersection and relational product.
Injectivity is separate, because restriction to a block need not preserve it. -/
structure Model (L X : Type) [Lattice L] where
  R : L → Setoid X
  meet : ∀ a b x y, R (a ⊓ b) x y ↔ R a x y ∧ R b x y
  join : ∀ a b x z, R (a ⊔ b) x z ↔ ∃ y, R a x y ∧ R b y z

namespace Model

variable {L X : Type} [Lattice L]

private def ofRep {f : L → Setoid X} (h : IsLinearRep f) : Model L X where
  R := f
  meet a b x y := by rw [h.2.2.1]; rfl
  join a b x z := by rw [h.2.1]; exact commute_join (h.2.2.2 a b) x z

private theorem mono (A : Model L X) : Monotone A.R := by
  intro a b hab x y h
  exact (A.join a b x y).2 ⟨y, h, (A.R b).refl' y⟩ |> (sup_of_le_right hab ▸ ·)

private theorem comm (A : Model L X) (a b : L) : Commutes (A.R a) (A.R b) := by
  intro x y z hx hy
  apply (A.join b a x z).1
  rw [sup_comm]
  exact (A.join a b x z).2 ⟨y, hx, hy⟩

private def hom (A : Model L X) : LatticeHom L (Setoid X) where
  toFun := A.R
  map_inf' a b := Setoid.ext (A.meet a b)
  map_sup' a b := Setoid.ext fun x y => (A.join a b x y).trans (commute_join (A.comm a b) x y).symm

private def comp {K : Type} [Lattice K] (A : Model L X) (f : LatticeHom K L) : Model K X where
  R := A.R ∘ f
  meet a b x y := by change A.R (f (a ⊓ b)) x y ↔ _; rw [map_inf]; exact A.meet _ _ _ _
  join a b x z := by change A.R (f (a ⊔ b)) x z ↔ _; rw [map_sup]; exact A.join _ _ _ _

private def pull {Y : Type} (A : Model L X) (f : Y → X) (hf : Function.Surjective f) : Model L Y where
  R a := (A.R a).comap f
  meet a b x y := A.meet a b (f x) (f y)
  join a b x y := (A.join a b (f x) (f y)).trans ⟨by
    rintro ⟨z, h₁, h₂⟩
    obtain ⟨w, rfl⟩ := hf z
    exact ⟨w, h₁, h₂⟩, fun ⟨w, h₁, h₂⟩ => ⟨f w, h₁, h₂⟩⟩

private def copies (A : Model L X) (Y : Type) : Model L (X × Y) where
  R a := (A.R a).prod ⊥
  meet a b x y := by
    change (A.R (a ⊓ b) x.1 y.1 ∧ x.2 = y.2) ↔
      (A.R a x.1 y.1 ∧ x.2 = y.2) ∧ (A.R b x.1 y.1 ∧ x.2 = y.2)
    rw [A.meet]
    tauto
  join a b x y := by
    change (A.R (a ⊔ b) x.1 y.1 ∧ x.2 = y.2) ↔
      ∃ z : X × Y, (A.R a x.1 z.1 ∧ x.2 = z.2) ∧ (A.R b z.1 y.1 ∧ z.2 = y.2)
    rw [A.join]
    constructor
    · rintro ⟨⟨z, hz₁, hz₂⟩, h⟩
      exact ⟨(z, x.2), ⟨hz₁, rfl⟩, ⟨hz₂, h⟩⟩
    · rintro ⟨z, ⟨hz₁, h₁⟩, ⟨hz₂, h₂⟩⟩
      exact ⟨⟨z.1, hz₁, hz₂⟩, h₁.trans h₂⟩

private abbrev Block (A : Model L X) (b : L) (o : X) := {x : X // A.R b o x}
private abbrev res (A : Model L X) (b : L) (o : X) (a : L) : Setoid (A.Block b o) :=
  (A.R a).comap Subtype.val
private abbrev Fiber (A : Model L X) (a b : L) (o : X) := Quotient (A.res b o a)

variable [OrderBot L] [OrderTop L]

private def normalR (A : Model L X) (o : X) (a : L) : Setoid (A.Fiber ⊥ ⊤ o) :=
  (A.res ⊤ o ⊥).correspondence ⟨A.res ⊤ o a, fun _ _ h => A.mono bot_le h⟩

private theorem normalR_mk (A : Model L X) (o : X) (a : L) (x y : A.Block ⊤ o) :
    A.normalR o a (Quotient.mk _ x) (Quotient.mk _ y) ↔ A.R a x.1 y.1 := Iff.rfl

private def normalize (A : Model L X) (o : X) : Model L (A.Fiber ⊥ ⊤ o) where
  R := A.normalR o
  meet a b x y := Quotient.inductionOn₂ x y fun u v => A.meet a b u.1 v.1
  join a b x z := Quotient.inductionOn₂ x z fun u v => by
    change A.R (a ⊔ b) u.1 v.1 ↔ _
    rw [A.join]
    constructor
    · rintro ⟨w, huw, hwv⟩
      have hw : A.R ⊤ o w := (A.R ⊤).trans' u.2 (A.mono le_top huw)
      exact ⟨Quotient.mk _ ⟨w, hw⟩, huw, hwv⟩
    · rintro ⟨w, hw⟩
      revert hw
      refine Quotient.inductionOn w ?_
      exact fun w ⟨h₁, h₂⟩ => ⟨w.1, h₁, h₂⟩

private theorem normalize_bot (A : Model L X) (o : X) {x y : A.Fiber ⊥ ⊤ o} :
    (A.normalize o).R ⊥ x y ↔ x = y :=
  Quotient.inductionOn₂ x y fun u v => (@Quotient.eq _ (A.res ⊤ o ⊥) u v).symm

private theorem normalize_top (A : Model L X) (o : X) (x y : A.Fiber ⊥ ⊤ o) :
    (A.normalize o).R ⊤ x y :=
  Quotient.inductionOn₂ x y fun u v => (A.R ⊤).trans' ((A.R ⊤).symm' u.2) v.2

private def origin (A : Model L X) (o : X) : A.Fiber ⊥ ⊤ o := Quotient.mk _ ⟨o, (A.R ⊤).refl' o⟩

private noncomputable def normQuot (A : Model L X) (o : X) (a : L) :
    Quotient ((A.normalize o).R a) ≃ A.Fiber a ⊤ o := by
  let h : A.res ⊤ o ⊥ ≤ A.res ⊤ o a := fun _ _ h => A.mono bot_le h
  refine (Quotient.congrRight ?_).trans (Setoid.quotientQuotientEquivQuotient _ _ h)
  intro x y
  refine Quotient.inductionOn₂ x y fun u v => ?_
  exact (@Quotient.eq _ (A.res ⊤ o a) u v).symm

private noncomputable def normBlock (A : Model L X) (o : X) (b : L) :
    (A.normalize o).Block b (A.origin o) ≃ A.Fiber ⊥ b o := by
  let f : A.Block b o → A.Block ⊤ o := fun x => ⟨x.1, A.mono le_top x.2⟩
  let g : A.Fiber ⊥ b o → (A.normalize o).Block b (A.origin o) :=
    Quotient.lift (fun x : A.Block b o => ⟨Quotient.mk _ (f x), x.2⟩) (fun x y h =>
      Subtype.ext (Quotient.sound h))
  refine (Equiv.ofBijective g ⟨?_, ?_⟩).symm
  · intro x y
    refine Quotient.inductionOn₂ x y fun u v h => ?_
    have hh : Quotient.mk (A.res ⊤ o ⊥) (f u) = Quotient.mk _ (f v) := congrArg Subtype.val h
    apply Quotient.sound
    exact (Quotient.exact hh : A.res ⊤ o ⊥ (f u) (f v))
  · rintro ⟨x, hx⟩
    revert hx
    refine Quotient.inductionOn x fun u hu => ?_
    exact ⟨Quotient.mk _ (⟨u.1, hu⟩ : A.Block b o), rfl⟩

end Model

section Geometry

variable {K : Type} [Field K]

private abbrev Vec (K : Type) := K × K × K
private abbrev Plane (K : Type) [Field K] := Submodule K (Vec K)

private def proj0 : Vec K →ₗ[K] K := LinearMap.fst K K (K × K)
private def proj1 : Vec K →ₗ[K] K := (LinearMap.fst K K K).comp (LinearMap.snd K K (K × K))
private def proj2 : Vec K →ₗ[K] K := (LinearMap.snd K K K).comp (LinearMap.snd K K (K × K))
private def H0 : Plane K := LinearMap.ker proj0
private def H1 : Plane K := LinearMap.ker proj1
private def H2 : Plane K := LinearMap.ker proj2
private def S : Plane K := LinearMap.ker (proj0 + proj1 + proj2)
private abbrev E0 : Plane K := H1 ⊓ H2
private abbrev E1 : Plane K := H0 ⊓ H2
private abbrev E2 : Plane K := H0 ⊓ H1

@[local simp] private theorem h0mem (v : Vec K) : v ∈ H0 ↔ v.1 = 0 := Iff.rfl
@[local simp] private theorem h1mem (v : Vec K) : v ∈ H1 ↔ v.2.1 = 0 := Iff.rfl
@[local simp] private theorem h2mem (v : Vec K) : v ∈ H2 ↔ v.2.2 = 0 := Iff.rfl
@[local simp] private theorem smem (v : Vec K) : v ∈ S ↔ v.1 + v.2.1 + v.2.2 = 0 := Iff.rfl

private theorem splitH01 : (H0 : Plane K) ⊔ H1 = ⊤ := by
  apply top_unique
  rintro ⟨a,b,c⟩ -
  exact Submodule.mem_sup.mpr ⟨(0,b,c), rfl, (a,0,0), rfl, by simp⟩

private theorem splitH2 : (E2 : Plane K) ⊔ H2 = ⊤ := by
  apply top_unique
  rintro ⟨a,b,c⟩ -
  exact Submodule.mem_sup.mpr ⟨(0,0,c), ⟨rfl, rfl⟩, (a,b,0), rfl, by simp⟩

private theorem cutH : (E2 : Plane K) ⊓ H2 = ⊥ := by
  apply le_antisymm _ bot_le
  rintro ⟨a,b,c⟩ ⟨⟨ha : a = 0, hb : b = 0⟩, hc : c = 0⟩
  simp [ha,hb,hc]

private theorem cutH0 : (E0 : Plane K) ⊓ H0 = ⊥ := by
  rw [inf_comm, ← inf_assoc, cutH]

private theorem cutH1 : (E1 : Plane K) ⊓ H1 = ⊥ := by
  rw [inf_right_comm, cutH]

private theorem splitH0 : (E0 : Plane K) ⊔ H0 = ⊤ := by
  apply top_unique
  rintro ⟨a,b,c⟩ -
  exact Submodule.mem_sup.mpr ⟨(a,0,0), ⟨rfl,rfl⟩, (0,b,c), rfl, by simp⟩

private theorem coatH0 : IsCoatom (H0 : Plane K) :=
  LinearMap.isCoatom_ker_of_surjective (f := proj0 (K := K)) fun a => ⟨(a,0,0), rfl⟩

private theorem atomE0 : IsAtom (E0 : Plane K) := by
  have h : IsCompl (E0 : Plane K) H0 := ⟨disjoint_iff.mpr cutH0, codisjoint_iff.mpr splitH0⟩
  exact h.isAtom_iff_isCoatom.mpr coatH0

private theorem splitS0 : (E0 : Plane K) ⊔ S = ⊤ := by
  apply top_unique
  rintro ⟨a,b,c⟩ -
  refine Submodule.mem_sup.mpr ⟨(a+b+c,0,0), ⟨rfl,rfl⟩, (-b-c,b,c), ?_, ?_⟩
  · simp; ring
  · simp

private theorem splitS1 : (E1 : Plane K) ⊔ S = ⊤ := by
  apply top_unique
  rintro ⟨a,b,c⟩ -
  refine Submodule.mem_sup.mpr ⟨(0,a+b+c,0), ⟨rfl,rfl⟩, (a,-a-c,c), ?_, ?_⟩
  · simp; ring
  · simp

private theorem splitS2 : (E2 : Plane K) ⊔ S = ⊤ := by
  apply top_unique
  rintro ⟨a,b,c⟩ -
  refine Submodule.mem_sup.mpr ⟨(0,0,a+b+c), ⟨rfl,rfl⟩, (a,b,-a-b), ?_, ?_⟩
  · simp
  · simp; ring

private theorem cutS1 : (E1 : Plane K) ⊓ S = ⊥ := by
  apply le_antisymm _ bot_le
  rintro ⟨a,b,c⟩ ⟨⟨ha : a = 0, hc : c = 0⟩, hs : a + b + c = 0⟩
  simp_all

private theorem cutS0 : (E0 : Plane K) ⊓ S = ⊥ := by
  apply le_antisymm _ bot_le
  rintro ⟨a,b,c⟩ ⟨⟨hb : b = 0, hc : c = 0⟩, hs : a + b + c = 0⟩
  simp_all

/-- The projection onto the first two coordinates of the line `(a,a,-a)`. -/
private abbrev D : Plane K :=
  ((((S ⊓ H1) ⊔ E1) ⊓ ((S ⊓ H0) ⊔ E0)) ⊔ E2) ⊓ H2

private theorem diagCoords {v : Vec K} (h : v ∈ D) : v.1 = v.2.1 ∧ v.2.2 = 0 := by
  obtain ⟨h, hz⟩ := (Submodule.mem_inf.mp h)
  obtain ⟨w, hw, z, hz', he⟩ := Submodule.mem_sup.mp h
  obtain ⟨ha, hb⟩ := Submodule.mem_inf.mp hw
  obtain ⟨u, ⟨huS, huH⟩, a, ⟨ha0, ha2⟩, ea⟩ := Submodule.mem_sup.mp ha
  obtain ⟨t, ⟨htS, htH⟩, b, ⟨hb1, hb2⟩, eb⟩ := Submodule.mem_sup.mp hb
  have hz0 : z.1 = 0 := hz'.1
  have hz1 : z.2.1 = 0 := hz'.2
  refine ⟨?_, hz⟩
  have p0 : w.1 = v.1 := by simpa [hz0] using congrArg Prod.fst he
  have p1 : w.2.1 = v.2.1 := by simpa [hz1] using congrArg (fun x : Vec K => x.2.1) he
  have pa : u.1 + u.2.2 = w.1 + w.2.2 := by
    simpa [(h0mem a).mp ha0, (h2mem a).mp ha2] using
      congrArg (fun x : Vec K => x.1 + x.2.2) ea
  have pb : t.2.1 + t.2.2 = w.2.1 + w.2.2 := by
    have hz2 : b.2.2 = 0 := hb2
    have hz1 : b.2.1 = 0 := hb1
    simpa [hz1,hz2] using congrArg (fun x : Vec K => x.2.1 + x.2.2) eb
  have qa : u.1 + u.2.2 = 0 := by simpa [(h1mem u).mp huH] using (smem u).mp huS
  have qb : t.2.1 + t.2.2 = 0 := by simpa [(h0mem t).mp htH] using (smem t).mp htS
  linear_combination qa - qb - pa + pb - p0 + p1

private theorem diagCharTwo (h : (2 : K) = 0) : (D : Plane K) ≤ S := by
  intro v hv
  obtain ⟨hab,hc⟩ := diagCoords hv
  rw [smem, ← hab, hc, add_zero, ← two_mul, h, zero_mul]

private theorem diagCharOther (h : (2 : K) ≠ 0) : (D : Plane K) ⊓ S = ⊥ := by
  apply le_antisymm _ bot_le
  rintro ⟨a,b,c⟩ ⟨hD,hS⟩
  obtain ⟨hab : a = b, hc : c = 0⟩ := diagCoords hD
  have he : 2 * a = 0 := by simpa [← hab, hc, two_mul] using (smem (a,b,c)).mp hS
  have ha : a = 0 := (mul_eq_zero.mp he).resolve_left h
  simp [ha, ← hab, hc]

end Geometry

/-- A projective-plane model on one top block, with the bottom collapsed. -/
private structure Grid (K X : Type) [Field K] where
  A : Model (Plane K) X
  o : X
  bot : ∀ {x y}, A.R ⊥ x y → x = y
  top : ∀ x y, A.R ⊤ x y

namespace Grid

variable {K X : Type} [Field K] (G : Grid K X)

private abbrev C0 := Quotient (G.A.R H0)
private abbrev C1 := Quotient (G.A.R H1)
private abbrev C2 := Quotient (G.A.R H2)
private abbrev q0 (x : X) : G.C0 := Quotient.mk _ x
private abbrev q1 (x : X) : G.C1 := Quotient.mk _ x
private abbrev q2 (x : X) : G.C2 := Quotient.mk _ x
private abbrev o0 := G.q0 G.o
private abbrev o1 := G.q1 G.o
private abbrev o2 := G.q2 G.o

private theorem inter {a b : Plane K} (h : a ⊔ b = ⊤) (x z : X) :
    ∃ y, G.A.R a x y ∧ G.A.R b y z :=
  (G.A.join a b x z).mp (h ▸ G.top x z)

private noncomputable def chart : X ≃ G.C0 × G.C1 × G.C2 := by
  refine Equiv.ofBijective (fun x => (G.q0 x, G.q1 x, G.q2 x)) ⟨?_, ?_⟩
  · intro x y h
    have h0 : G.q0 x = G.q0 y := congrArg Prod.fst h
    have h1 : G.q1 x = G.q1 y := congrArg (fun z => z.2.1) h
    have h2 : G.q2 x = G.q2 y := congrArg (fun z => z.2.2) h
    apply G.bot
    rw [← cutH, G.A.meet, G.A.meet]
    exact ⟨⟨Quotient.exact h0, Quotient.exact h1⟩, Quotient.exact h2⟩
  · rintro ⟨a,b,c⟩
    obtain ⟨z, hz0, hz1⟩ := G.inter splitH01 a.out b.out
    obtain ⟨w, hw, hw2⟩ := G.inter splitH2 z c.out
    obtain ⟨hw0, hw1⟩ := (G.A.meet H0 H1 z w).mp hw
    refine ⟨w, Prod.ext ?_ (Prod.ext ?_ ?_)⟩
    · exact (Quotient.sound ((G.A.R H0).symm' ((G.A.R H0).trans' hz0 hw0))).trans a.out_eq
    · exact (Quotient.sound ((G.A.R H1).trans' ((G.A.R H1).symm' hw1) hz1)).trans b.out_eq
    · exact (Quotient.sound hw2).trans c.out_eq

private noncomputable def pt (a : G.C0) (b : G.C1) (c : G.C2) : X := G.chart.symm (a,b,c)

private theorem chart_pt (a : G.C0) (b : G.C1) (c : G.C2) :
    (G.q0 (G.pt a b c), G.q1 (G.pt a b c), G.q2 (G.pt a b c)) = (a,b,c) :=
  G.chart.apply_symm_apply _

@[local simp] private theorem q0_pt (a : G.C0) (b : G.C1) (c : G.C2) : G.q0 (G.pt a b c) = a :=
  congrArg Prod.fst (G.chart_pt a b c)
@[local simp] private theorem q1_pt (a : G.C0) (b : G.C1) (c : G.C2) : G.q1 (G.pt a b c) = b :=
  congrArg (fun p => p.2.1) (G.chart_pt a b c)
@[local simp] private theorem q2_pt (a : G.C0) (b : G.C1) (c : G.C2) : G.q2 (G.pt a b c) = c :=
  congrArg (fun p => p.2.2) (G.chart_pt a b c)

@[local simp] private theorem pt_eta (x : X) : G.pt (G.q0 x) (G.q1 x) (G.q2 x) = x :=
  G.chart.symm_apply_apply x

@[local simp] private theorem ptH0 {a a' : G.C0} {b b' : G.C1} {c c' : G.C2} :
    G.A.R H0 (G.pt a b c) (G.pt a' b' c') ↔ a = a' := by
  have h : G.A.R H0 (G.pt a b c) (G.pt a' b' c') ↔
      G.q0 (G.pt a b c) = G.q0 (G.pt a' b' c') := (@Quotient.eq X (G.A.R H0) _ _).symm
  simpa only [q0_pt] using h

@[local simp] private theorem ptH1 {a a' : G.C0} {b b' : G.C1} {c c' : G.C2} :
    G.A.R H1 (G.pt a b c) (G.pt a' b' c') ↔ b = b' := by
  have h : G.A.R H1 (G.pt a b c) (G.pt a' b' c') ↔
      G.q1 (G.pt a b c) = G.q1 (G.pt a' b' c') := (@Quotient.eq X (G.A.R H1) _ _).symm
  simpa only [q1_pt] using h

@[local simp] private theorem ptH2 {a a' : G.C0} {b b' : G.C1} {c c' : G.C2} :
    G.A.R H2 (G.pt a b c) (G.pt a' b' c') ↔ c = c' := by
  have h : G.A.R H2 (G.pt a b c) (G.pt a' b' c') ↔
      G.q2 (G.pt a b c) = G.q2 (G.pt a' b' c') := (@Quotient.eq X (G.A.R H2) _ _).symm
  simpa only [q2_pt] using h

@[local simp] private theorem ptE0 {a a' : G.C0} {b b' : G.C1} {c c' : G.C2} :
    G.A.R E0 (G.pt a b c) (G.pt a' b' c') ↔ b = b' ∧ c = c' := by
  rw [G.A.meet, ptH1, ptH2]
@[local simp] private theorem ptE1 {a a' : G.C0} {b b' : G.C1} {c c' : G.C2} :
    G.A.R E1 (G.pt a b c) (G.pt a' b' c') ↔ a = a' ∧ c = c' := by
  rw [G.A.meet, ptH0, ptH2]
@[local simp] private theorem ptE2 {a a' : G.C0} {b b' : G.C1} {c c' : G.C2} :
    G.A.R E2 (G.pt a b c) (G.pt a' b' c') ↔ a = a' ∧ b = b' := by
  rw [G.A.meet, ptH0, ptH1]

private noncomputable def axisEquiv : G.C0 ≃ G.A.Block E0 G.o where
  toFun a := ⟨G.pt a G.o1 G.o2, by
    have h : G.A.R E0 (G.pt G.o0 G.o1 G.o2) (G.pt a G.o1 G.o2) := G.ptE0.2 ⟨rfl, rfl⟩
    simpa only [pt_eta] using h⟩
  invFun x := G.q0 x.1
  left_inv a := G.q0_pt a G.o1 G.o2
  right_inv x := by
    obtain ⟨h1,h2⟩ := (G.A.meet H1 H2 G.o x.val).mp x.property
    have h1' : G.o1 = G.q1 x.val := Quotient.sound h1
    have h2' : G.o2 = G.q2 x.val := Quotient.sound h2
    apply Subtype.ext
    change G.pt (G.q0 x.val) G.o1 G.o2 = x.val
    rw [h1', h2', pt_eta]

private theorem move {h e : Plane K} (hc : e ⊓ h = ⊥) {a b a' b' : X}
    (hs : G.A.R S a b) (hh : G.A.R h a b) (ha : G.A.R e a' a) (hb : G.A.R e b b')
    (hh' : G.A.R h a' b') : G.A.R S a' b' := by
  let d : Plane K := (S ⊓ h) ⊔ e
  have h₁ : G.A.R d a' a := G.A.mono (le_sup_right : e ≤ d) ha
  have h₂ : G.A.R d a b := G.A.mono (le_sup_left : S ⊓ h ≤ d) ((G.A.meet _ _ _ _).mpr ⟨hs,hh⟩)
  have h₃ : G.A.R d b b' := G.A.mono (le_sup_right : e ≤ d) hb
  have h₄ := (G.A.meet d h a' b').mpr ⟨(G.A.R d).trans' h₁ ((G.A.R d).trans' h₂ h₃), hh'⟩
  have heq : d ⊓ h = S ⊓ h := by
    dsimp [d]
    rw [sup_inf_assoc_of_le e inf_le_right, hc, sup_bot_eq]
  rw [heq] at h₄
  exact G.A.mono inf_le_left h₄

private theorem solvePoint {e : Plane K} (hj : e ⊔ S = ⊤) (hm : e ⊓ S = ⊥) (p x : X) :
    ∃! y, G.A.R e p y ∧ G.A.R S y x := by
  obtain ⟨y, hy₁, hy₂⟩ := G.inter hj p x
  refine ⟨y, ⟨hy₁,hy₂⟩, ?_⟩
  rintro z ⟨hz₁,hz₂⟩
  apply G.bot
  rw [← hm, G.A.meet]
  exact ⟨(G.A.R e).trans' ((G.A.R e).symm' hz₁) hy₁,
    (G.A.R S).trans' hz₂ ((G.A.R S).symm' hy₂)⟩

private theorem solve0 (x : X) (b : G.C1) (c : G.C2) : ∃! a, G.A.R S (G.pt a b c) x := by
  obtain ⟨y, ⟨hy,hS⟩, hu⟩ := G.solvePoint splitS0 cutS0 (G.pt G.o0 b c) x
  obtain ⟨h1,h2⟩ := (G.A.meet _ _ _ _).mp hy
  have hb : G.q1 y = b := (Quotient.sound h1).symm.trans (G.q1_pt _ _ _)
  have hc : G.q2 y = c := (Quotient.sound h2).symm.trans (G.q2_pt _ _ _)
  have he : G.pt (G.q0 y) b c = y := by rw [← hb, ← hc, pt_eta]
  refine ⟨G.q0 y, by simpa only [he] using hS, fun a ha => ?_⟩
  have hr := hu (G.pt a b c) ⟨by simp, ha⟩
  simpa using congrArg G.q0 hr

private theorem solve1 (x : X) (a : G.C0) (c : G.C2) : ∃! b, G.A.R S (G.pt a b c) x := by
  obtain ⟨y, ⟨hy,hS⟩, hu⟩ := G.solvePoint splitS1 cutS1 (G.pt a G.o1 c) x
  obtain ⟨h0,h2⟩ := (G.A.meet _ _ _ _).mp hy
  have ha : G.q0 y = a := (Quotient.sound h0).symm.trans (G.q0_pt _ _ _)
  have hc : G.q2 y = c := (Quotient.sound h2).symm.trans (G.q2_pt _ _ _)
  have he : G.pt a (G.q1 y) c = y := by rw [← ha, ← hc, pt_eta]
  refine ⟨G.q1 y, by simpa only [he] using hS, fun b hb => ?_⟩
  have hr := hu (G.pt a b c) ⟨by simp, hb⟩
  simpa using congrArg G.q1 hr

private theorem solve2 (x : X) (a : G.C0) (b : G.C1) : ∃ c, G.A.R S (G.pt a b c) x := by
  obtain ⟨y, hy, hS⟩ := G.inter splitS2 (G.pt a b G.o2) x
  obtain ⟨h0,h1⟩ := (G.A.meet _ _ _ _).mp hy
  have ha : G.q0 y = a := (Quotient.sound h0).symm.trans (G.q0_pt _ _ _)
  have hb : G.q1 y = b := (Quotient.sound h1).symm.trans (G.q1_pt _ _ _)
  have he : G.pt a b (G.q2 y) = y := by rw [← ha, ← hb, pt_eta]
  exact ⟨G.q2 y, by rw [he]; exact hS⟩

private noncomputable def copy1 (a : G.C0) : G.C1 :=
  (G.solve1 (G.pt a G.o1 G.o2) G.o0 G.o2).exists.choose
private noncomputable def copy2 (a : G.C0) : G.C2 :=
  (G.solve2 (G.pt a G.o1 G.o2) G.o0 G.o1).choose

private theorem copy1_spec (a : G.C0) : G.A.R S (G.pt G.o0 (G.copy1 a) G.o2) (G.pt a G.o1 G.o2) :=
  (G.solve1 (G.pt a G.o1 G.o2) G.o0 G.o2).exists.choose_spec
private theorem copy2_spec (a : G.C0) : G.A.R S (G.pt G.o0 G.o1 (G.copy2 a)) (G.pt a G.o1 G.o2) :=
  (G.solve2 (G.pt a G.o1 G.o2) G.o0 G.o1).choose_spec

private theorem copy1_o : G.copy1 G.o0 = G.o1 :=
  (G.solve1 (G.pt G.o0 G.o1 G.o2) G.o0 G.o2).unique (G.copy1_spec G.o0) ((G.A.R S).refl' _)

private theorem copy1_bij : Function.Bijective G.copy1 := by
  constructor
  · intro a b hab
    let x := G.pt G.o0 (G.copy1 a) G.o2
    have h₁ : G.A.R S (G.pt a G.o1 G.o2) x := (G.A.R S).symm' (G.copy1_spec a)
    have h₂ : G.A.R S (G.pt b G.o1 G.o2) x := by
      dsimp [x]
      rw [hab]
      exact (G.A.R S).symm' (G.copy1_spec b)
    exact (G.solve0 x G.o1 G.o2).unique h₁ h₂
  · intro b
    obtain ⟨a, ha, _⟩ := G.solve0 (G.pt G.o0 b G.o2) G.o1 G.o2
    exact ⟨a, (G.solve1 (G.pt a G.o1 G.o2) G.o0 G.o2).unique (G.copy1_spec a) ((G.A.R S).symm' ha)⟩

private def Latin (a b t : G.C0) : Prop :=
  G.A.R S (G.pt a (G.copy1 b) G.o2) (G.pt t G.o1 G.o2)

private theorem latin_symm {a b t : G.C0} (h : G.Latin a b t) : G.Latin b a t := by
  have h₀ : G.A.R S (G.pt G.o0 (G.copy1 b) G.o2) (G.pt G.o0 G.o1 (G.copy2 b)) :=
    (G.A.R S).trans' (G.copy1_spec b) ((G.A.R S).symm' (G.copy2_spec b))
  have h₁ : G.A.R S (G.pt a (G.copy1 b) G.o2) (G.pt a G.o1 (G.copy2 b)) :=
    G.move cutH0 h₀ (by simp) (by simp) (by simp) (by simp)
  have h₂ : G.A.R S (G.pt a G.o1 (G.copy2 b)) (G.pt G.o0 (G.copy1 a) (G.copy2 b)) :=
    G.move cutH ((G.A.R S).symm' (G.copy1_spec a)) (by simp) (by simp) (by simp) (by simp)
  have h₃ : G.A.R S (G.pt G.o0 (G.copy1 a) (G.copy2 b)) (G.pt b (G.copy1 a) G.o2) :=
    G.move cutH1 (G.copy2_spec b) (by simp) (by simp) (by simp) (by simp)
  exact (G.A.R S).trans' ((G.A.R S).symm' ((G.A.R S).trans' h₁ ((G.A.R S).trans' h₂ h₃))) h

private theorem diagonal (a : G.C0) : G.A.R D (G.pt G.o0 G.o1 G.o2) (G.pt a (G.copy1 a) G.o2) := by
  let o := G.pt G.o0 G.o1 G.o2
  obtain ⟨c, hc⟩ := G.solve2 o a G.o1
  let p := G.pt a G.o1 c
  let q := G.pt G.o0 (G.copy1 a) c
  let w := G.pt a (G.copy1 a) c
  have hpq : G.A.R S q p :=
    G.move cutH (G.copy1_spec a) (by simp) (by simp [q]) (by simp [p]) (by simp [p,q])
  have hp : G.A.R (S ⊓ H1) o p := (G.A.meet _ _ _ _).2 ⟨(G.A.R S).symm' hc, by simp only [o,p,ptH1]⟩
  have hq : G.A.R (S ⊓ H0) o q := (G.A.meet _ _ _ _).2
    ⟨(G.A.R S).symm' ((G.A.R S).trans' hpq hc), by simp only [o,q,ptH0]⟩
  have h₁ : G.A.R ((S ⊓ H1) ⊔ E1) o w := (G.A.join _ _ _ _).2 ⟨p, hp, by simp [p,w]⟩
  have h₂ : G.A.R ((S ⊓ H0) ⊔ E0) o w := (G.A.join _ _ _ _).2 ⟨q, hq, by simp [q,w]⟩
  exact (G.A.meet _ _ _ _).2
    ⟨(G.A.join _ _ _ _).2 ⟨w, (G.A.meet _ _ _ _).2 ⟨h₁,h₂⟩, by simp [w]⟩, by simp only [ptH2]⟩

private theorem latin_diag_two (h : (2 : K) = 0) (a : G.C0) : G.Latin a a G.o0 :=
  (G.A.R S).symm' (G.A.mono (diagCharTwo h) (G.diagonal a))

private theorem latin_diag_other (h : (2 : K) ≠ 0) (a : G.C0) : G.Latin a a G.o0 ↔ a = G.o0 := by
  constructor
  · intro ha
    have hd := (G.A.meet D S _ _).2 ⟨G.diagonal a, (G.A.R S).symm' ha⟩
    rw [diagCharOther h] at hd
    simpa only [q0_pt] using congrArg G.q0 (G.bot hd).symm
  · rintro rfl
    rw [Latin, G.copy1_o]

private theorem latin_unique (a t : G.C0) : ∃! b, G.Latin a b t := by
  obtain ⟨c, hc, hu⟩ := G.solve1 (G.pt t G.o1 G.o2) a G.o2
  obtain ⟨b, hb⟩ := G.copy1_bij.2 c
  refine ⟨b, ?_, fun y hy => ?_⟩
  · change G.A.R S (G.pt a (G.copy1 b) G.o2) _
    rwa [hb]
  · apply G.copy1_bij.1
    exact (hu _ hy).trans hb.symm

private noncomputable def flip (t a : G.C0) : G.C0 := (G.latin_unique a t).exists.choose

private theorem flip_spec (t a : G.C0) : G.Latin a (G.flip t a) t :=
  (G.latin_unique a t).exists.choose_spec

private theorem flip_inv (t : G.C0) : Function.Involutive (G.flip t) := fun a =>
  (G.latin_unique (G.flip t a) t).unique (G.flip_spec t _) (G.latin_symm (G.flip_spec t a))

private theorem flip_fixed (t a : G.C0) : G.flip t a = a ↔ G.Latin a a t := by
  constructor
  · intro h
    have hh := G.flip_spec t a
    rwa [h] at hh
  · exact (G.latin_unique a t).unique (G.flip_spec t a)

private theorem flip_card [Finite X] (t : G.C0) :
    Nat.card G.C0 % 2 = Nat.card {a : G.C0 // G.flip t a = a} % 2 := by
  classical
  let := Fintype.ofFinite G.C0
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let f : Function.End G.C0 := G.flip t
  have hf : f ^ 2 ^ 1 = 1 := by
    rw [pow_one, pow_two]
    funext a
    exact G.flip_inv t a
  have h := Equiv.Perm.card_fixedPoints_modEq (p := 2) (n := 1) hf
  have hh : Nat.card G.C0 % 2 = Nat.card (Function.fixedPoints f) % 2 := by
    simpa only [Nat.ModEq, Nat.card_eq_fintype_card] using h
  exact hh

private theorem card_even [Finite X] [Nontrivial G.C0] (h : (2 : K) = 0) : Nat.card G.C0 % 2 = 0 := by
  obtain ⟨t, ht⟩ := exists_ne G.o0
  let : IsEmpty {a : G.C0 // G.flip t a = a} := ⟨fun ⟨a, ha⟩ => by
    have ht' := (G.A.R S).symm' ((G.flip_fixed t a).1 ha)
    have ho := (G.A.R S).symm' (G.latin_diag_two h a)
    exact ht ((G.solve0 (G.pt a (G.copy1 a) G.o2) G.o1 G.o2).unique ht' ho)⟩
  simpa only [Nat.card_of_isEmpty, Nat.zero_mod] using G.flip_card t

private theorem card_odd [Finite X] (h : (2 : K) ≠ 0) : Nat.card G.C0 % 2 = 1 := by
  have hf (a : G.C0) : G.flip G.o0 a = a ↔ a = G.o0 :=
    (G.flip_fixed _ _).trans (G.latin_diag_other h a)
  let : Unique {a : G.C0 // G.flip G.o0 a = a} :=
    ⟨⟨⟨G.o0, (hf _).2 rfl⟩⟩, fun a => Subtype.ext ((hf _).1 a.2)⟩
  simpa using G.flip_card G.o0

end Grid

/-- Gluing an ideal and a filter along a two-element interval. -/
private structure Gluing (P Q X : Type) [Lattice P] [Lattice Q] [OrderTop P] [OrderBot Q] where
  A : Model P X
  B : Model Q X
  c : P
  d : Q
  coatom : IsCoatom c
  atom : IsAtom d
  low : A.R c = B.R ⊥
  high : A.R ⊤ = B.R d

namespace Gluing

variable {P Q X : Type} [Lattice P] [Lattice Q] [OrderTop P] [OrderBot Q] (G : Gluing P Q X)

private abbrev carrier : Set (Setoid X) := Set.range G.A.R ∪ Set.range G.B.R

private theorem mixedInf (a : P) (b : Q) : ∃ x, G.A.R x = G.A.R a ⊓ G.B.R b := by
  have h : G.A.R a ⊓ G.B.R b = G.A.R a ⊓ G.B.R (G.d ⊓ b) := by
    have hh : G.B.R (G.d ⊓ b) = G.B.R G.d ⊓ G.B.R b := G.B.hom.map_inf' G.d b
    rw [hh, ← G.high, ← inf_assoc, inf_eq_left.mpr (G.A.mono le_top)]
  rcases G.atom.le_iff.mp (inf_le_left : G.d ⊓ b ≤ G.d) with hc | hc
  · rw [h, hc, ← G.low]
    exact ⟨a ⊓ G.c, G.A.hom.map_inf' a G.c⟩
  · rw [h, hc, ← G.high, inf_eq_left.mpr (G.A.mono le_top)]
    exact ⟨a, rfl⟩

private theorem mixedSup (a : P) (b : Q) : ∃ x, G.B.R x = G.A.R a ⊔ G.B.R b := by
  have h : G.A.R a ⊔ G.B.R b = G.A.R (a ⊔ G.c) ⊔ G.B.R b := by
    have hh : G.A.R (a ⊔ G.c) = G.A.R a ⊔ G.A.R G.c := G.A.hom.map_sup' a G.c
    rw [hh, sup_assoc, G.low, sup_eq_right.mpr (G.B.mono bot_le)]
  rcases G.coatom.le_iff.mp (le_sup_right : G.c ≤ a ⊔ G.c) with hc | hc
  · rw [h, hc, G.high]
    exact ⟨G.d ⊔ b, G.B.hom.map_sup' G.d b⟩
  · rw [h, hc, G.low, sup_eq_right.mpr (G.B.mono bot_le)]
    exact ⟨b, rfl⟩

private def lattice : Sublattice (Setoid X) where
  carrier := G.carrier
  supClosed' := by
    rintro _ (⟨a,rfl⟩ | ⟨a,rfl⟩) _ (⟨b,rfl⟩ | ⟨b,rfl⟩)
    · exact Or.inl ⟨a ⊔ b, G.A.hom.map_sup' a b⟩
    · exact Or.inr (G.mixedSup a b)
    · rw [sup_comm]
      exact Or.inr (G.mixedSup b a)
    · exact Or.inr ⟨a ⊔ b, G.B.hom.map_sup' a b⟩
  infClosed' := by
    rintro _ (⟨a,rfl⟩ | ⟨a,rfl⟩) _ (⟨b,rfl⟩ | ⟨b,rfl⟩)
    · exact Or.inl ⟨a ⊓ b, G.A.hom.map_inf' a b⟩
    · exact Or.inl (G.mixedInf a b)
    · rw [inf_comm]
      exact Or.inl (G.mixedInf b a)
    · exact Or.inr ⟨a ⊓ b, G.B.hom.map_inf' a b⟩

private def left : LatticeHom P G.lattice where
  toFun a := ⟨G.A.R a, Or.inl ⟨a,rfl⟩⟩
  map_sup' a b := Subtype.ext (G.A.hom.map_sup' a b)
  map_inf' a b := Subtype.ext (G.A.hom.map_inf' a b)

private def right : LatticeHom Q G.lattice where
  toFun b := ⟨G.B.R b, Or.inr ⟨b,rfl⟩⟩
  map_sup' a b := Subtype.ext (G.B.hom.map_sup' a b)
  map_inf' a b := Subtype.ext (G.B.hom.map_inf' a b)

private theorem left_low : G.left G.c = G.right ⊥ := Subtype.ext G.low
private theorem left_high : G.left ⊤ = G.right G.d := Subtype.ext G.high

private theorem mixedComm (a : P) (b : Q) : Commutes (G.A.R a) (G.B.R b) := by
  intro x y z hxy hyz
  have hc : G.A.R G.c ≤ G.B.R b := G.low ▸ G.B.mono bot_le
  rcases G.coatom.le_iff.mp (le_sup_right : G.c ≤ a ⊔ G.c) with h | h
  · have hya : G.B.R G.d x y := G.high ▸ G.A.mono (le_top : a ≤ ⊤) hxy
    have hh := (G.B.join G.d b x z).mpr ⟨y,hya,hyz⟩
    rw [sup_comm] at hh
    obtain ⟨w,hxw,hwz⟩ := (G.B.join b G.d x z).mp hh
    have hwz' : G.A.R ⊤ w z := G.high.symm ▸ hwz
    rw [← h, sup_comm] at hwz'
    obtain ⟨v,hwv,hvz⟩ := (G.A.join G.c a w z).mp hwz'
    exact ⟨v, (G.B.R b).trans' hxw (hc hwv), hvz⟩
  · have hab : a ≤ G.c := sup_eq_right.mp h
    exact ⟨z, (G.B.R b).trans' (hc (G.A.mono hab hxy)) hyz, (G.A.R a).refl' z⟩

private theorem rep : IsLinearRep (Subtype.val : G.lattice → Setoid X) := by
  refine ⟨Subtype.val_injective, fun _ _ => rfl, fun _ _ => rfl, ?_⟩
  rintro ⟨_, ⟨a,rfl⟩ | ⟨a,rfl⟩⟩ ⟨_, ⟨b,rfl⟩ | ⟨b,rfl⟩⟩
  · exact G.A.comm a b
  · exact G.mixedComm a b
  · intro x y z hxy hyz
    obtain ⟨w, hzw, hwx⟩ := G.mixedComm b a z y x ((G.A.R b).symm' hyz) ((G.B.R a).symm' hxy)
    exact ⟨w, (G.A.R b).symm' hwx, (G.B.R a).symm' hzw⟩
  · exact G.B.comm a b

private theorem finite [Finite P] [Finite Q] : Finite G.lattice := by
  change Finite (Set.range G.A.R ∪ Set.range G.B.R : Set (Setoid X))
  infer_instance

end Gluing

section Construction

private abbrev Coeff (K : Type) [Zero K] := ℕ →₀ K
private abbrev Points (K : Type) [Zero K] := ℕ →₀ Vec K

variable {K : Type} [Field K]

private def vectorModel (K : Type) [Field K] : Model (Plane K) (Points K) where
  R U := ⟨fun x y => ∀ n, x n - y n ∈ U, by
    constructor
    · intro x n
      simp
    · intro x y h n
      simpa only [neg_sub] using U.neg_mem (h n)
    · intro x y z h₁ h₂ n
      simpa only [sub_add_sub_cancel] using U.add_mem (h₁ n) (h₂ n)⟩
  meet U V x z := by
    change (∀ n, x n - z n ∈ U ∧ x n - z n ∈ V) ↔ _
    exact ⟨fun h => ⟨fun n => (h n).1, fun n => (h n).2⟩, fun ⟨h,k⟩ n => ⟨h n,k n⟩⟩
  join U V x z := by
    classical
    change (∀ n, x n - z n ∈ U ⊔ V) ↔ ∃ (y : Points K),
      (∀ n, x n - y n ∈ U) ∧ (∀ n, y n - z n ∈ V)
    constructor
    · intro h
      have step (n : ℕ) : ∃ m, x n - m ∈ U ∧ m - z n ∈ V := by
        obtain ⟨u,hu,v,hv,e⟩ := Submodule.mem_sup.mp (h n)
        refine ⟨x n - u, by simpa using hu, ?_⟩
        rwa [sub_right_comm, ← e, add_sub_cancel_left]
      choose f hf using step
      let T := x.support ∪ z.support
      let y := Finsupp.onFinset T (fun n => if n ∈ T then f n else 0) (by
        intro n hne
        by_contra hn
        exact hne (if_neg hn))
      have heval (n : ℕ) : y n = if n ∈ T then f n else 0 := Finsupp.onFinset_apply
      refine ⟨y, ?_, ?_⟩ <;> intro n <;> by_cases hₙ : n ∈ T
      · rw [heval, if_pos hₙ]
        exact (hf n).1
      · have hx : x n = 0 := Finsupp.notMem_support_iff.mp fun hn => hₙ (Finset.mem_union_left _ hn)
        simp [heval, hₙ, hx]
      · rw [heval, if_pos hₙ]
        exact (hf n).2
      · have hz : z n = 0 := Finsupp.notMem_support_iff.mp fun hn => hₙ (Finset.mem_union_right _ hn)
        simp [heval, hₙ, hz]
    · rintro ⟨y,hy₁,hy₂⟩ n
      exact Submodule.mem_sup.mpr ⟨_,hy₁ n,_,hy₂ n,sub_add_sub_cancel _ _ _⟩

private theorem vector_inj : Function.Injective (vectorModel K).R := by
  intro U V e
  have mem (W : Plane K) (v : Vec K) : (vectorModel K).R W (Finsupp.single 0 v) 0 ↔ v ∈ W := by
    change (∀ n, Finsupp.single 0 v n - 0 ∈ W) ↔ v ∈ W
    constructor
    · intro h
      simpa using h 0
    · intro h n
      by_cases hn : n = 0
      · simpa [hn] using h
      · simp [Finsupp.single_eq_of_ne hn]
  ext v
  rw [← mem U, ← mem V, e]

private noncomputable def first (x : Points K) : Coeff K := x.mapRange Prod.fst rfl
private noncomputable def second (x : Points K) : Coeff K := x.mapRange (fun v => v.2.1) rfl
private noncomputable def third (x : Points K) : Coeff K := x.mapRange (fun v => v.2.2) rfl

private noncomputable def pack (a b c : Coeff K) : Points K :=
  Finsupp.zipWith Prod.mk rfl a (Finsupp.zipWith Prod.mk rfl b c)

@[local simp] private theorem first_pack (a b c : Coeff K) : first (pack a b c) = a := by
  ext n
  rfl
@[local simp] private theorem second_pack (a b c : Coeff K) : second (pack a b c) = b := by
  ext n
  rfl
@[local simp] private theorem third_pack (a b c : Coeff K) : third (pack a b c) = c := by
  ext n
  rfl

private theorem byCoords {x y : Points K} (h₀ : first x = first y) (h₁ : second x = second y)
    (h₂ : third x = third y) : x = y :=
  Finsupp.ext fun n => Prod.ext (DFunLike.congr_fun h₀ n)
    (Prod.ext (DFunLike.congr_fun h₁ n) (DFunLike.congr_fun h₂ n))

private theorem vector_H0 (x y : Points K) : (vectorModel K).R H0 x y ↔ first x = first y := by
  change (∀ n, (first x n - first y n) = 0) ↔ _
  simp only [sub_eq_zero]
  exact ⟨Finsupp.ext, fun h n => DFunLike.congr_fun h n⟩

private theorem vector_E0 (x y : Points K) :
    (vectorModel K).R E0 x y ↔ second x = second y ∧ third x = third y := by
  change (∀ n, (second x n - second y n) = 0 ∧ (third x n - third y n) = 0) ↔ _
  simp only [sub_eq_zero, forall_and]
  exact and_congr ⟨Finsupp.ext, fun h n => DFunLike.congr_fun h n⟩
    ⟨Finsupp.ext, fun h n => DFunLike.congr_fun h n⟩

private theorem vector_bot (x y : Points K) : (vectorModel K).R ⊥ x y ↔ x = y := by
  change (∀ n, x n - y n ∈ (⊥ : Plane K)) ↔ _
  simp only [Submodule.mem_bot, sub_eq_zero]
  exact ⟨Finsupp.ext, fun h n => DFunLike.congr_fun h n⟩

private theorem vector_top (x y : Points K) : (vectorModel K).R ⊤ x y := fun _ => Submodule.mem_top

private abbrev K2 := ZMod 2
private abbrev K3 := ZMod 3
private abbrev Tail := Coeff K3 × Coeff K3
private abbrev Ground := Points K2 × Tail

private noncomputable def coeffEquiv : Coeff K2 ≃ Coeff K3 := Classical.choice inferInstance

private noncomputable def upper (x : Ground) : Points K3 :=
  pack (coeffEquiv (first x.1)) x.2.1 x.2.2

private theorem upper_surj : Function.Surjective upper := by
  intro y
  refine ⟨(pack (coeffEquiv.symm (first y)) 0 0, (second y, third y)), ?_⟩
  apply byCoords <;> simp [upper]

/-- Jónsson's example, as described in Herrmann, Frames of permuting equivalences,
Acta Sci. Math. 51 (1987), pp. 96 and 100. -/
private noncomputable def exampleGlue : Gluing (Plane K2) (Plane K3) Ground where
  A := (vectorModel K2).copies Tail
  B := (vectorModel K3).pull upper upper_surj
  c := H0
  d := E0
  coatom := coatH0
  atom := atomE0
  low := Setoid.ext fun x y => by
    change ((vectorModel K2).R H0 x.1 y.1 ∧ x.2 = y.2) ↔ (vectorModel K3).R ⊥ (upper x) (upper y)
    rw [vector_H0, vector_bot]
    constructor
    · rintro ⟨h₁,h₂⟩
      simp only [upper, h₁, h₂]
    · intro h
      exact ⟨coeffEquiv.injective (by simpa only [upper, first_pack] using congrArg first h),
        Prod.ext (by simpa only [upper, second_pack] using congrArg second h)
          (by simpa only [upper, third_pack] using congrArg third h)⟩
  high := Setoid.ext fun x y => by
    change ((vectorModel K2).R ⊤ x.1 y.1 ∧ x.2 = y.2) ↔ (vectorModel K3).R E0 (upper x) (upper y)
    rw [vector_E0]
    simp only [upper, second_pack, third_pack, vector_top, true_and, Prod.ext_iff]

private theorem finitePlane [Finite K] : Finite (Plane K) :=
  Finite.of_injective (fun U : Plane K => (U : Set (Vec K))) SetLike.coe_injective

private theorem exampleFinite : Finite exampleGlue.lattice := by
  let : Finite (Plane K2) := finitePlane
  let : Finite (Plane K3) := finitePlane
  exact exampleGlue.finite

private theorem exampleDistinct : exampleGlue.left H0 ≠ exampleGlue.left ⊤ := by
  intro e
  have h : (vectorModel K2).R H0 = (vectorModel K2).R ⊤ := by
    apply Setoid.ext
    intro x y
    have hh := congrArg (fun T : exampleGlue.lattice => T.val (x,0) (y,0)) e
    change ((vectorModel K2).R H0 x y ∧ (0 : Tail) = 0) = ((vectorModel K2).R ⊤ x y ∧ (0 : Tail) = 0) at hh
    simpa only [and_true, eq_self] using Iff.of_eq hh
  exact (coatH0 (K := K2)).ne_top (vector_inj h)

end Construction

private abbrev BlockQuot {B : Type} (s t : Setoid B) (x : B) :=
  Quotient (s.comap (Subtype.val : {y : B // t x y} → B))

/-- Both planes assign the same size to the shared interval. Their parity constraints disagree. -/
private theorem example_noFinite {B : Type} [Finite B] {φ : exampleGlue.lattice → Setoid B}
    (h : IsLinearRep φ) : False := by
  let A := (Model.ofRep h).comp exampleGlue.left
  let C := (Model.ofRep h).comp exampleGlue.right
  have hlo : A.R H0 = C.R ⊥ := congrArg φ (exampleGlue.left_low)
  have hhi : A.R ⊤ = C.R E0 := congrArg φ (exampleGlue.left_high)
  have hne : A.R H0 ≠ A.R ⊤ := fun e => exampleDistinct (h.1 e)
  have hex : ∃ x y, A.R ⊤ x y ∧ ¬ A.R H0 x y := by
    by_contra! hc
    exact hne (le_antisymm (A.mono le_top) fun x y => hc x y)
  obtain ⟨x,y,hy,hxy⟩ := hex
  let P : Grid K2 (A.Fiber ⊥ ⊤ x) := ⟨A.normalize x, A.origin x,
    fun hb => (A.normalize_bot x).1 hb, A.normalize_top x⟩
  let Q : Grid K3 (C.Fiber ⊥ ⊤ x) := ⟨C.normalize x, C.origin x,
    fun hb => (C.normalize_bot x).1 hb, C.normalize_top x⟩
  let eP : P.C0 ≃ A.Fiber H0 ⊤ x := A.normQuot x H0
  let eQ : Q.C0 ≃ C.Fiber ⊥ E0 x := Q.axisEquiv.trans (C.normBlock x E0)
  let a : A.Fiber H0 ⊤ x := Quotient.mk _ ⟨x, (A.R ⊤).refl' x⟩
  let b : A.Fiber H0 ⊤ x := Quotient.mk _ ⟨y, hy⟩
  have hn : a ≠ b := fun e => hxy (@Quotient.exact _ (A.res ⊤ x H0) _ _ e)
  let : Nontrivial P.C0 := ⟨⟨eP.symm a, eP.symm b, fun e => hn (eP.symm.injective e)⟩⟩
  have eqShared : BlockQuot (A.R H0) (A.R ⊤) x = BlockQuot (C.R ⊥) (C.R E0) x := by
    rw [hlo, hhi]
  have hcard := Nat.card_congr (eP.trans ((Equiv.cast eqShared).trans eQ.symm))
  have hp := P.card_even (by decide : (2 : K2) = 0)
  have hq := Q.card_odd (by decide : (2 : K3) ≠ 0)
  omega

end OMA.Mo461875

open OMA.Mo461875 in
/-- The glued finite lattice has a linear representation, but none on a finite type. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_461875.main) := by
  intro h
  let : Finite exampleGlue.lattice := exampleFinite
  obtain ⟨B, hB, f, hf⟩ := h exampleGlue.lattice ⟨Ground, Subtype.val, exampleGlue.rep⟩
  exact @example_noFinite B hB f hf
