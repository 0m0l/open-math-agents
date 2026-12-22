import OMAStatements.S_mo_106441

/-! Proof of mo-106441 (own work). -/

namespace OMA.S_mo_106441

namespace D217

section
variable (G : AmpleGroupoid)

theorem ev_nil (g : G.G) : evalRep G [] g = 0 := rfl

theorem ev_cons (p : Rat × G.Bisect) (L : List (Rat × G.Bisect)) (g : G.G) :
    evalRep G (p :: L) g = (open Classical in if G.bmem p.2 g then p.1 else 0) + evalRep G L g := rfl

theorem ev_app (A B : List (Rat × G.Bisect)) (g : G.G) :
    evalRep G (A ++ B) g = evalRep G A g + evalRep G B g := by
  induction A with
  | nil => show evalRep G B g = 0 + evalRep G B g; rw [Rat.zero_add]
  | cons p rest ih =>
    show (open Classical in if G.bmem p.2 g then p.1 else 0) + evalRep G (rest ++ B) g = _
    rw [ih, ev_cons, Rat.add_assoc]

theorem sEval_mk (L : List (Rat × G.Bisect)) (g : G.G) : sEval G (Quot.mk _ L) g = evalRep G L g := rfl

theorem sEval_add (f h : SteinbergElem G) (x : G.G) : sEval G (sAdd G f h) x = sEval G f x + sEval G h x := by
  induction f using Quot.ind with | _ L1 =>
  induction h using Quot.ind with | _ L2 =>
  exact ev_app G L1 L2 x

theorem ev_smul (r : Rat) (L : List (Rat × G.Bisect)) (x : G.G) :
    evalRep G (L.map (fun p => (r * p.1, p.2))) x = r * evalRep G L x := by
  induction L with
  | nil => show (0 : Rat) = r * 0; rw [Rat.mul_zero]
  | cons p rest ih =>
    show (open Classical in if G.bmem p.2 x then r * p.1 else 0) + evalRep G (rest.map _) x = _
    rw [ih, ev_cons, Rat.mul_add]
    by_cases h : G.bmem p.2 x
    · simp [h]
    · simp [h]

theorem sEval_smul (r : Rat) (f : SteinbergElem G) (x : G.G) : sEval G (sSmul G r f) x = r * sEval G f x := by
  induction f using Quot.ind with | _ L =>
  exact ev_smul G r L x

theorem sEval_zero (x : G.G) : sEval G (sZero G) x = 0 := rfl

theorem sext (f h : SteinbergElem G) (e : ∀ x, sEval G f x = sEval G h x) : f = h := by
  induction f using Quot.ind with | _ L1 =>
  induction h using Quot.ind with | _ L2 =>
  exact Quot.sound e

/-- refine a nonempty basis set to one on which a representative is constant -/
theorem refine_const (L : List (Rat × G.Bisect)) :
    ∀ B : G.Bisect, (∃ g, G.bmem B g) →
      ∃ B' : G.Bisect, (∃ g, G.bmem B' g) ∧ (∀ x, G.bmem B' x → G.bmem B x) ∧
        ∃ c : Rat, ∀ x, G.bmem B' x → evalRep G L x = c := by
  induction L with
  | nil => intro B hB; exact ⟨B, hB, fun _ h => h, 0, fun _ _ => rfl⟩
  | cons p rest ih =>
    intro B hB
    obtain ⟨B1, ⟨g1, hg1⟩, hsub1, c1, hc1⟩ := ih B hB
    by_cases hex : ∃ g, G.bmem B1 g ∧ G.bmem p.2 g
    · obtain ⟨g, hgB1, hgp⟩ := hex
      obtain ⟨B3, hg3, h3⟩ := G.bisect_inter B1 p.2 g hgB1 hgp
      refine ⟨B3, ⟨g, hg3⟩, fun x hx => hsub1 x (h3 x hx).1, p.1 + c1, fun x hx => ?_⟩
      rw [ev_cons, hc1 x (h3 x hx).1]
      simp [(h3 x hx).2]
    · refine ⟨B1, ⟨g1, hg1⟩, hsub1, 0 + c1, fun x hx => ?_⟩
      have hn : ¬ G.bmem p.2 x := fun h => hex ⟨x, hx, h⟩
      rw [ev_cons, hc1 x hx]
      simp [hn]

theorem sing_zero : IsSingular G (sZero G) := by
  intro B hB g hg
  exact hB g hg (sEval_zero G g)

theorem sing_add (f h : SteinbergElem G) (hf : IsSingular G f) (hh : IsSingular G h) :
    IsSingular G (sAdd G f h) := by
  induction f using Quot.ind with | _ L1 =>
  induction h using Quot.ind with | _ L2 =>
  intro B hB g0 hg0
  obtain ⟨B1, ⟨g1, hg1⟩, hs1, c1, hc1⟩ := refine_const G L1 B ⟨g0, hg0⟩
  obtain ⟨B2, ⟨g2, hg2⟩, hs2, c2, hc2⟩ := refine_const G L2 B1 ⟨g1, hg1⟩
  have hne := hB g2 (hs1 g2 (hs2 g2 hg2))
  change evalRep G (L1 ++ L2) g2 ≠ 0 at hne
  rw [ev_app, hc1 g2 (hs2 g2 hg2), hc2 g2 hg2] at hne
  by_cases h1 : c1 = 0
  · have h2 : c2 ≠ 0 := by intro h2; apply hne; rw [h1, h2, Rat.zero_add]
    exact hh B2 (fun x hx => by show evalRep G L2 x ≠ 0; rw [hc2 x hx]; exact h2) g2 hg2
  · exact hf B2 (fun x hx => by show evalRep G L1 x ≠ 0; rw [hc1 x (hs2 x hx)]; exact h1) g2 hg2

theorem sing_smul (r : Rat) (f : SteinbergElem G) (hf : IsSingular G f) : IsSingular G (sSmul G r f) := by
  intro B hB g hg
  refine hf B (fun x hx h0 => hB x hx ?_) g hg
  have e := sEval_smul G r f x
  rw [e, h0, Rat.mul_zero]

end

end D217

namespace D217

section
variable (G : AmpleGroupoid)

theorem mulc_l {u v b : G.G} (e : u = v) (hu : G.src u = G.rng b) (hv : G.src v = G.rng b) :
    G.mul u b hu = G.mul v b hv := by subst e; rfl

theorem mulc_r {a u v : G.G} (e : u = v) (hu : G.src a = G.rng u) (hv : G.src a = G.rng v) :
    G.mul a u hu = G.mul a v hv := by subst e; rfl

/-- inv a * (a * b) = b -/
theorem inv_mul_cancel_left (a b : G.G) (h : G.src a = G.rng b) (h' : G.src (G.inv a) = G.rng (G.mul a b h)) :
    G.mul (G.inv a) (G.mul a b h) h' = b := by
  rw [← G.mul_assoc (G.inv a) a b (G.src_inv a) h]
  rw [mulc_l G ((G.inv_mul a).trans (congrArg G.unit h)) _ (by rw [G.src_unit])]
  exact G.unit_mul b _

/-- a * (inv a * x) = x when rng a = rng x -/
theorem mul_inv_cancel_left (a x : G.G) (h1 : G.src (G.inv a) = G.rng x)
    (h2 : G.src a = G.rng (G.mul (G.inv a) x h1)) :
    G.mul a (G.mul (G.inv a) x h1) h2 = x := by
  rw [← G.mul_assoc a (G.inv a) x (G.rng_inv a).symm h1]
  have hr : G.rng a = G.rng x := by rw [← G.src_inv]; exact h1
  rw [mulc_l G ((G.mul_inv a).trans (congrArg G.unit hr)) _ (by rw [G.src_unit])]
  exact G.unit_mul x _

/-- (x * inv b) * b = x when src x = src b -/
theorem mul_inv_mul_cancel (x b : G.G) (h1 : G.src x = G.rng (G.inv b))
    (h2 : G.src (G.mul x (G.inv b) h1) = G.rng b) :
    G.mul (G.mul x (G.inv b) h1) b h2 = x := by
  rw [G.mul_assoc x (G.inv b) b h1 (G.src_inv b)]
  have hs : G.src x = G.src b := by rw [h1, G.rng_inv]
  rw [mulc_r G ((G.inv_mul b).trans (congrArg G.unit hs.symm)) _ (by rw [G.rng_unit])]
  exact G.mul_unit x _

/-- (a * b) * inv b = a -/
theorem mul_mul_inv_cancel (a b : G.G) (h : G.src a = G.rng b) (h' : G.src (G.mul a b h) = G.rng (G.inv b)) :
    G.mul (G.mul a b h) (G.inv b) h' = a := by
  rw [G.mul_assoc a b (G.inv b) h (G.rng_inv b).symm]
  rw [mulc_r G ((G.mul_inv b).trans (congrArg G.unit h.symm)) _ (by rw [G.rng_unit])]
  exact G.mul_unit a _

theorem inv_inv (a : G.G) : G.inv (G.inv a) = a := by
  have e := inv_mul_cancel_left G (G.inv a) a (G.src_inv a) (by rw [G.src_inv, G.rng_mul, G.rng_inv])
  rw [mulc_r G (G.inv_mul a) _ (by rw [G.rng_unit, G.src_inv, G.rng_inv])] at e
  have hu : G.src (G.inv (G.inv a)) = G.src a := by rw [G.src_inv, G.rng_inv]
  rw [mulc_r G (congrArg G.unit hu.symm) _ (by rw [G.rng_unit]), G.mul_unit] at e
  exact e

end

end D217

namespace D217

section
variable (G : AmpleGroupoid)

theorem bmulL_iff (B C : G.Bisect) (x a : G.G) (ha : G.bmem B a) (hr : G.rng a = G.rng x)
    (h1 : G.src (G.inv a) = G.rng x) :
    G.bmem (G.bmul B C) x ↔ G.bmem C (G.mul (G.inv a) x h1) := by
  rw [G.bmem_bmul]
  constructor
  · rintro ⟨a', b, hab, ha', hb, heq⟩
    have hra : G.rng a' = G.rng a := by rw [hr, ← heq, G.rng_mul]
    have e : a' = a := G.bisect_rng_inj B a' a ha' ha hra
    subst e; subst heq
    rw [inv_mul_cancel_left G a' b hab]; exact hb
  · intro hb
    exact ⟨a, G.mul (G.inv a) x h1, by rw [G.rng_mul, G.rng_inv], ha, hb, mul_inv_cancel_left G a x h1 _⟩

theorem bmulL_none (B C : G.Bisect) (x : G.G) (hn : ∀ a, G.bmem B a → G.rng a ≠ G.rng x) :
    ¬ G.bmem (G.bmul B C) x := by
  rw [G.bmem_bmul]
  rintro ⟨a, b, hab, ha, _, heq⟩
  exact hn a ha (by rw [← heq, G.rng_mul])

theorem bmulR_iff (B C : G.Bisect) (x b : G.G) (hb : G.bmem C b) (hs : G.src b = G.src x)
    (h1 : G.src x = G.rng (G.inv b)) :
    G.bmem (G.bmul B C) x ↔ G.bmem B (G.mul x (G.inv b) h1) := by
  rw [G.bmem_bmul]
  constructor
  · rintro ⟨a', b', hab, ha', hb', heq⟩
    have hsb : G.src b' = G.src b := by rw [hs, ← heq, G.src_mul]
    have e : b' = b := G.bisect_src_inj C b' b hb' hb hsb
    subst e; subst heq
    rw [mul_mul_inv_cancel G a' b' hab]; exact ha'
  · intro ha
    exact ⟨G.mul x (G.inv b) h1, b, by rw [G.src_mul, G.src_inv], ha, hb, mul_inv_mul_cancel G x b h1 _⟩

theorem bmulR_none (B C : G.Bisect) (x : G.G) (hn : ∀ b, G.bmem C b → G.src b ≠ G.src x) :
    ¬ G.bmem (G.bmul B C) x := by
  rw [G.bmem_bmul]
  rintro ⟨a, b, hab, _, hb, heq⟩
  exact hn b hb (by rw [← heq, G.src_mul])

theorem evL (c : Rat) (B : G.Bisect) (L : List (Rat × G.Bisect)) (x a : G.G) (ha : G.bmem B a)
    (hr : G.rng a = G.rng x) (h1 : G.src (G.inv a) = G.rng x) :
    evalRep G (L.map (fun q => (c * q.1, G.bmul B q.2))) x = c * evalRep G L (G.mul (G.inv a) x h1) := by
  induction L with
  | nil => show (0 : Rat) = c * 0; rw [Rat.mul_zero]
  | cons q rest ih =>
    show (open Classical in if G.bmem (G.bmul B q.2) x then c * q.1 else 0) + evalRep G (rest.map _) x = _
    rw [ih, ev_cons, Rat.mul_add, bmulL_iff G B q.2 x a ha hr h1]
    by_cases h : G.bmem q.2 (G.mul (G.inv a) x h1)
    · simp [h]
    · simp [h]

theorem evL0 (c : Rat) (B : G.Bisect) (L : List (Rat × G.Bisect)) (x : G.G)
    (hn : ∀ a, G.bmem B a → G.rng a ≠ G.rng x) :
    evalRep G (L.map (fun q => (c * q.1, G.bmul B q.2))) x = 0 := by
  induction L with
  | nil => rfl
  | cons q rest ih =>
    show (open Classical in if G.bmem (G.bmul B q.2) x then c * q.1 else 0) + evalRep G (rest.map _) x = _
    rw [ih]; simp [bmulL_none G B q.2 x hn]; exact Rat.zero_add 0

theorem evR (d : Rat) (C : G.Bisect) (L : List (Rat × G.Bisect)) (x b : G.G) (hb : G.bmem C b)
    (hs : G.src b = G.src x) (h1 : G.src x = G.rng (G.inv b)) :
    evalRep G (L.map (fun p => (p.1 * d, G.bmul p.2 C))) x = evalRep G L (G.mul x (G.inv b) h1) * d := by
  induction L with
  | nil => show (0 : Rat) = 0 * d; rw [Rat.zero_mul]
  | cons p rest ih =>
    show (open Classical in if G.bmem (G.bmul p.2 C) x then p.1 * d else 0) + evalRep G (rest.map _) x = _
    rw [ih, ev_cons, Rat.add_mul, bmulR_iff G p.2 C x b hb hs h1]
    by_cases h : G.bmem p.2 (G.mul x (G.inv b) h1)
    · simp [h]
    · simp [h]

theorem evR0 (d : Rat) (C : G.Bisect) (L : List (Rat × G.Bisect)) (x : G.G)
    (hn : ∀ b, G.bmem C b → G.src b ≠ G.src x) :
    evalRep G (L.map (fun p => (p.1 * d, G.bmul p.2 C))) x = 0 := by
  induction L with
  | nil => rfl
  | cons p rest ih =>
    show (open Classical in if G.bmem (G.bmul p.2 C) x then p.1 * d else 0) + evalRep G (rest.map _) x = _
    rw [ih]; simp [bmulR_none G p.2 C x hn]; exact Rat.zero_add 0

end

end D217

namespace D217

section
variable (G : AmpleGroupoid)

def mkS (L : List (Rat × G.Bisect)) : SteinbergElem G := Quot.mk (SameEval G) L

theorem sing_transfer (L L' : List (Rat × G.Bisect)) (e : ∀ x, evalRep G L x = evalRep G L' x)
    (h : IsSingular G (mkS G L)) : IsSingular G (mkS G L') := by
  intro B hB g hg
  exact h B (fun x hx => by show evalRep G L x ≠ 0; rw [e]; exact hB x hx) g hg

theorem mul_ne_zero_right {c z : Rat} (h : c * z ≠ 0) : z ≠ 0 := by
  intro hz; apply h; rw [hz, Rat.mul_zero]

theorem mul_ne_zero_left {c z : Rat} (h : z * c ≠ 0) : z ≠ 0 := by
  intro hz; apply h; rw [hz, Rat.zero_mul]

theorem singL (c : Rat) (B : G.Bisect) (L : List (Rat × G.Bisect)) (hf : IsSingular G (mkS G L)) :
    IsSingular G (mkS G (L.map (fun q => (c * q.1, G.bmul B q.2)))) := by
  intro Cb hC x0 hx0
  have hex : ∃ a, G.bmem B a ∧ G.rng a = G.rng x0 := by
    apply Classical.byContradiction
    intro hn
    apply hC x0 hx0
    exact evL0 G c B L x0 (fun a ha hr => hn ⟨a, ha, hr⟩)
  obtain ⟨a0, ha0, hr0⟩ := hex
  have hy0 : G.bmem (G.bmul (G.binv B) Cb) (G.mul (G.inv a0) x0 (by rw [G.src_inv]; exact hr0)) := by
    rw [G.bmem_bmul]
    exact ⟨G.inv a0, x0, _, by rw [G.bmem_binv, inv_inv]; exact ha0, hx0, rfl⟩
  refine hf _ (fun y hy => ?_) _ hy0
  rw [G.bmem_bmul] at hy
  obtain ⟨a', x, hax, ha', hx, rfl⟩ := hy
  rw [G.bmem_binv] at ha'
  have hr : G.rng (G.inv a') = G.rng x := by rw [G.rng_inv]; exact hax
  have h1 : G.src (G.inv (G.inv a')) = G.rng x := by rw [inv_inv]; exact hax
  have := hC x hx
  change evalRep G _ x ≠ 0 at this
  rw [evL G c B L x (G.inv a') ha' hr h1, mulc_l G (inv_inv G a') h1 hax] at this
  exact mul_ne_zero_right this

theorem singR (d : Rat) (C : G.Bisect) (L : List (Rat × G.Bisect)) (hf : IsSingular G (mkS G L)) :
    IsSingular G (mkS G (L.map (fun p => (p.1 * d, G.bmul p.2 C)))) := by
  intro Cb hC x0 hx0
  have hex : ∃ b, G.bmem C b ∧ G.src b = G.src x0 := by
    apply Classical.byContradiction
    intro hn
    apply hC x0 hx0
    exact evR0 G d C L x0 (fun b hb hs => hn ⟨b, hb, hs⟩)
  obtain ⟨b0, hb0, hs0⟩ := hex
  have hy0 : G.bmem (G.bmul Cb (G.binv C)) (G.mul x0 (G.inv b0) (by rw [G.rng_inv]; exact hs0.symm)) := by
    rw [G.bmem_bmul]
    exact ⟨x0, G.inv b0, _, hx0, by rw [G.bmem_binv, inv_inv]; exact hb0, rfl⟩
  refine hf _ (fun y hy => ?_) _ hy0
  rw [G.bmem_bmul] at hy
  obtain ⟨x, a', hxa, hx, ha', rfl⟩ := hy
  rw [G.bmem_binv] at ha'
  have hs : G.src (G.inv a') = G.src x := by rw [G.src_inv]; exact hxa.symm
  have h1 : G.src x = G.rng (G.inv (G.inv a')) := by rw [inv_inv]; exact hxa
  have := hC x hx
  change evalRep G _ x ≠ 0 at this
  rw [evR G d C L x (G.inv a') ha' hs h1, mulc_r G (inv_inv G a') h1 hxa] at this
  exact mul_ne_zero_left this

theorem mulRep_nil_right (L : List (Rat × G.Bisect)) (x : G.G) : evalRep G (mulRep G L []) x = 0 := by
  induction L with
  | nil => rfl
  | cons p rest ih => exact ih

theorem mulRep_cons_right (L1 : List (Rat × G.Bisect)) (q : Rat × G.Bisect) (L2 : List (Rat × G.Bisect)) (x : G.G) :
    evalRep G (mulRep G L1 (q :: L2)) x =
      evalRep G (L1.map (fun p => (p.1 * q.1, G.bmul p.2 q.2))) x + evalRep G (mulRep G L1 L2) x := by
  induction L1 with
  | nil => show (0 : Rat) = 0 + 0; rw [Rat.zero_add]
  | cons p rest ih =>
    show evalRep G (((p.1 * q.1, G.bmul p.2 q.2) :: L2.map (fun q' => (p.1 * q'.1, G.bmul p.2 q'.2))) ++
        mulRep G rest (q :: L2)) x =
      evalRep G ((p.1 * q.1, G.bmul p.2 q.2) :: rest.map (fun p' => (p'.1 * q.1, G.bmul p'.2 q.2))) x +
      evalRep G ((L2.map (fun q' => (p.1 * q'.1, G.bmul p.2 q'.2))) ++ mulRep G rest L2) x
    rw [ev_app, ev_cons, ih, ev_cons, ev_app]
    generalize (open Classical in if G.bmem (G.bmul p.2 q.2) x then p.1 * q.1 else 0) = A
    generalize evalRep G (L2.map _) x = Bv
    generalize evalRep G (rest.map _) x = Cv
    generalize evalRep G (mulRep G rest L2) x = Dv
    rw [Rat.add_assoc, Rat.add_assoc, ← Rat.add_assoc Bv, Rat.add_comm Bv Cv, Rat.add_assoc Cv]

theorem sing_mul_left (h f : SteinbergElem G) (hf : IsSingular G f) : IsSingular G (sMul G h f) := by
  induction h using Quot.ind with | _ L1 =>
  induction f using Quot.ind with | _ L2 =>
  show IsSingular G (mkS G (mulRep G L1 L2))
  induction L1 with
  | nil => exact sing_zero G
  | cons p rest ih =>
    show IsSingular G (sAdd G (mkS G (L2.map (fun q => (p.1 * q.1, G.bmul p.2 q.2)))) (mkS G (mulRep G rest L2)))
    exact sing_add G _ _ (singL G p.1 p.2 L2 hf) ih

theorem sing_mul_right (f h : SteinbergElem G) (hf : IsSingular G f) : IsSingular G (sMul G f h) := by
  induction f using Quot.ind with | _ L1 =>
  induction h using Quot.ind with | _ L2 =>
  show IsSingular G (mkS G (mulRep G L1 L2))
  induction L2 with
  | nil => exact sing_transfer G [] _ (fun x => (mulRep_nil_right G L1 x).symm) (sing_zero G)
  | cons q rest ih =>
    refine sing_transfer G ((L1.map (fun p => (p.1 * q.1, G.bmul p.2 q.2))) ++ mulRep G L1 rest) _
      (fun x => by rw [ev_app]; exact (mulRep_cons_right G L1 q rest x).symm) ?_
    exact sing_add G (mkS G _) (mkS G _) (singR G q.1 q.2 L1 hf) ih

end

end D217

namespace D217

section
variable (G : AmpleGroupoid)

theorem one_not_sing (hU : ∃ _ : G.U, True) : ¬ IsSingular G (sOne G) := by
  intro h
  obtain ⟨u, _⟩ := hU
  refine h G.bunit (fun g hg => ?_) (G.unit u) ((G.bmem_bunit _).mpr ⟨u, rfl⟩)
  show evalRep G [(1, G.bunit)] g ≠ 0
  rw [ev_cons, ev_nil]
  simp [hg]
  rw [Rat.add_zero]; decide

/-- y ∈ bmul a-side with unit right factor is a itself -/
theorem mul_unit_eq (a b : G.G) (hab : G.src a = G.rng b) (z : G.U) (hb : b = G.unit z) :
    G.mul a b hab = a := by
  have hz : z = G.src a := by rw [hab, hb, G.rng_unit]
  subst hb; subst hz
  exact G.mul_unit a hab

theorem hclosed (hH : IsHausdorff G) (B : G.Bisect) (x : G.G) (hx : ¬ G.bmem B x) :
    ∃ C : G.Bisect, G.bmem C x ∧ ∀ y, G.bmem C y → ¬ G.bmem B y := by
  by_cases hex : ∃ h, G.bmem B h ∧ G.src h = G.src x
  · obtain ⟨h, hhB, hhs⟩ := hex
    have hne : x ≠ h := fun e => hx (e ▸ hhB)
    obtain ⟨B1, B2, hx1, hh2, hdis⟩ := hH x h hne
    obtain ⟨B3, hh3, h3⟩ := G.bisect_inter B2 B h hh2 hhB
    refine ⟨G.bmul B1 (G.bsrc B3), ?_, fun y hy hyB => ?_⟩
    · rw [G.bmem_bmul]
      refine ⟨x, G.unit (G.src x), (G.rng_unit _).symm, hx1, ?_, G.mul_unit x _⟩
      rw [G.bmem_bsrc]; exact ⟨h, hh3, by rw [hhs]⟩
    · rw [G.bmem_bmul] at hy
      obtain ⟨a, b, hab, ha, hb, rfl⟩ := hy
      rw [G.bmem_bsrc] at hb
      obtain ⟨k, hk, hbk⟩ := hb
      rw [mul_unit_eq G a b hab (G.src k) hbk] at hyB
      have hsk : G.src a = G.src k := by rw [hab, hbk, G.rng_unit]
      have e : a = k := G.bisect_src_inj B a k hyB (h3 k hk).2 hsk
      subst e
      exact hdis a ⟨ha, (h3 a hk).1⟩
  · obtain ⟨D, hD⟩ := G.bisect_cover x
    have hW : ∀ g, G.bmem (G.bsrc B) g → G.bmem G.bunit g := by
      intro g hg
      rw [G.bmem_bsrc] at hg
      obtain ⟨a, _, rfl⟩ := hg
      exact (G.bmem_bunit _).mpr ⟨_, rfl⟩
    refine ⟨G.bmul D (G.bcompl_unit (G.bsrc B) hW), ?_, fun y hy hyB => ?_⟩
    · rw [G.bmem_bmul]
      refine ⟨x, G.unit (G.src x), (G.rng_unit _).symm, hD, ?_, G.mul_unit x _⟩
      rw [G.bmem_bcompl_unit]
      refine ⟨(G.bmem_bunit _).mpr ⟨_, rfl⟩, fun hs => ?_⟩
      rw [G.bmem_bsrc] at hs
      obtain ⟨a, ha, hau⟩ := hs
      have : G.src (G.unit (G.src x)) = G.src (G.unit (G.src a)) := by rw [hau]
      rw [G.src_unit, G.src_unit] at this
      exact hex ⟨a, ha, this.symm⟩
    · rw [G.bmem_bmul] at hy
      obtain ⟨a, w, haw, _, hw, rfl⟩ := hy
      rw [G.bmem_bcompl_unit] at hw
      obtain ⟨hwu, hwn⟩ := hw
      obtain ⟨z, hz⟩ := (G.bmem_bunit _).mp hwu
      rw [mul_unit_eq G a w haw z hz] at hyB
      apply hwn
      rw [G.bmem_bsrc]
      have hz' : z = G.src a := by rw [haw, hz, G.rng_unit]
      exact ⟨a, hyB, by rw [hz, hz']⟩

theorem refine_at (hH : IsHausdorff G) (L : List (Rat × G.Bisect)) (x : G.G) :
    ∃ C : G.Bisect, G.bmem C x ∧ ∀ y, G.bmem C y → evalRep G L y = evalRep G L x := by
  induction L with
  | nil => obtain ⟨C, hC⟩ := G.bisect_cover x; exact ⟨C, hC, fun _ _ => rfl⟩
  | cons p rest ih =>
    obtain ⟨C1, hx1, hc1⟩ := ih
    by_cases hxp : G.bmem p.2 x
    · obtain ⟨C3, hx3, h3⟩ := G.bisect_inter C1 p.2 x hx1 hxp
      refine ⟨C3, hx3, fun y hy => ?_⟩
      rw [ev_cons, ev_cons, hc1 y (h3 y hy).1]
      simp [hxp, (h3 y hy).2]
    · obtain ⟨C2, hx2, hdis⟩ := hclosed G hH p.2 x hxp
      obtain ⟨C3, hx3, h3⟩ := G.bisect_inter C1 C2 x hx1 hx2
      refine ⟨C3, hx3, fun y hy => ?_⟩
      rw [ev_cons, ev_cons, hc1 y (h3 y hy).1]
      simp [hxp, hdis y (h3 y hy).2]

theorem haus_sing_zero (hH : IsHausdorff G) (f : SteinbergElem G) (hf : IsSingular G f) : f = sZero G := by
  induction f using Quot.ind with | _ L =>
  apply sext
  intro x
  show evalRep G L x = 0
  apply Classical.byContradiction
  intro hne
  obtain ⟨C, hxC, hc⟩ := refine_at G hH L x
  exact hf C (fun y hy => by show evalRep G L y ≠ 0; rw [hc y hy]; exact hne) x hxC

theorem part1 : ∀ G : AmpleGroupoid,
      IsTwoSidedIdeal G (IsSingular G) ∧
      ((∃ _ : G.U, True) → ¬ IsSingular G (sOne G)) ∧
      (IsHausdorff G → ∀ f, IsSingular G f → f = sZero G) :=
  fun G => ⟨⟨sing_zero G, sing_add G, sing_smul G, sing_mul_left G, sing_mul_right G⟩,
    one_not_sing G, haus_sing_zero G⟩

end

end D217

namespace D217

section
variable (G : AmpleGroupoid)

theorem one_add_zero_ne : (1 : Rat) + 0 ≠ 0 := by rw [Rat.add_zero]; decide

theorem simple_no_sing (hU : ∃ _ : G.U, True) (hS : IsSimpleSteinberg G) :
    ∀ f, IsSingular G f → f = sZero G := by
  intro f hf
  apply Classical.byContradiction
  intro hne
  have h1 := hS.2 (IsSingular G) (part1 G).1 ⟨f, hf, hne⟩ (sOne G)
  exact one_not_sing G hU h1

def Orb (y u : G.U) : Prop := ∃ g : G.G, G.rng g = y ∧ G.src g = u

theorem orb_src_of_rng (y : G.U) (k : G.G) (h : Orb G y (G.rng k)) : Orb G y (G.src k) := by
  obtain ⟨g, hg, hs⟩ := h
  exact ⟨G.mul g k hs, by rw [G.rng_mul]; exact hg, by rw [G.src_mul]⟩

theorem orb_rng_of_src (y : G.U) (k : G.G) (h : Orb G y (G.src k)) : Orb G y (G.rng k) := by
  obtain ⟨g, hg, hs⟩ := h
  have hc : G.src g = G.rng (G.inv k) := by rw [G.rng_inv]; exact hs
  exact ⟨G.mul g (G.inv k) hc, by rw [G.rng_mul]; exact hg, by rw [G.src_mul, G.src_inv]⟩

def OrbIdeal (y : G.U) (f : SteinbergElem G) : Prop :=
  ∀ g : G.G, Orb G y (G.rng g) → sEval G f g = 0

theorem orbL (y : G.U) (c : Rat) (B : G.Bisect) (L : List (Rat × G.Bisect)) (hf : OrbIdeal G y (mkS G L)) :
    ∀ x, Orb G y (G.rng x) → evalRep G (L.map (fun q => (c * q.1, G.bmul B q.2))) x = 0 := by
  intro x hx
  by_cases hex : ∃ a, G.bmem B a ∧ G.rng a = G.rng x
  · obtain ⟨a, ha, hr⟩ := hex
    have h1 : G.src (G.inv a) = G.rng x := by rw [G.src_inv]; exact hr
    rw [evL G c B L x a ha hr h1]
    have hz : Orb G y (G.rng (G.mul (G.inv a) x h1)) := by
      apply orb_rng_of_src; rw [G.src_mul]; exact orb_src_of_rng G y x hx
    have := hf _ hz
    change evalRep G L _ = 0 at this
    rw [this, Rat.mul_zero]
  · exact evL0 G c B L x (fun a ha hr => hex ⟨a, ha, hr⟩)

theorem orbR (y : G.U) (d : Rat) (C : G.Bisect) (L : List (Rat × G.Bisect)) (hf : OrbIdeal G y (mkS G L)) :
    ∀ x, Orb G y (G.rng x) → evalRep G (L.map (fun p => (p.1 * d, G.bmul p.2 C))) x = 0 := by
  intro x hx
  by_cases hex : ∃ b, G.bmem C b ∧ G.src b = G.src x
  · obtain ⟨b, hb, hs⟩ := hex
    have h1 : G.src x = G.rng (G.inv b) := by rw [G.rng_inv]; exact hs.symm
    rw [evR G d C L x b hb hs h1]
    have hz : Orb G y (G.rng (G.mul x (G.inv b) h1)) := by rw [G.rng_mul]; exact hx
    have := hf _ hz
    change evalRep G L _ = 0 at this
    rw [this, Rat.zero_mul]
  · exact evR0 G d C L x (fun b hb hs => hex ⟨b, hb, hs⟩)

theorem orbIdeal_ideal (y : G.U) : IsTwoSidedIdeal G (OrbIdeal G y) := by
  refine ⟨fun g _ => rfl, fun f h hf hh g hg => ?_, fun r f hf g hg => ?_, fun h f hf => ?_, fun f h hf => ?_⟩
  · have e := sEval_add G f h g
    rw [e, hf g hg, hh g hg, Rat.add_zero]
  · have e := sEval_smul G r f g
    rw [e, hf g hg, Rat.mul_zero]
  · induction h using Quot.ind with | _ L1 =>
    induction f using Quot.ind with | _ L2 =>
    intro g hg
    show evalRep G (mulRep G L1 L2) g = 0
    induction L1 with
    | nil => rfl
    | cons p rest ih =>
      show evalRep G ((L2.map (fun q => (p.1 * q.1, G.bmul p.2 q.2))) ++ mulRep G rest L2) g = 0
      rw [ev_app, orbL G y p.1 p.2 L2 hf g hg, ih, Rat.add_zero]
  · induction f using Quot.ind with | _ L1 =>
    induction h using Quot.ind with | _ L2 =>
    intro g hg
    show evalRep G (mulRep G L1 L2) g = 0
    induction L2 with
    | nil => exact mulRep_nil_right G L1 g
    | cons q rest ih =>
      rw [mulRep_cons_right, orbR G y q.1 q.2 L1 hf g hg, ih, Rat.add_zero]

theorem simple_minimal (hS : IsSimpleSteinberg G) : IsMinimal G := by
  intro W hW ⟨x, hx⟩ y
  apply Classical.byContradiction
  intro hn
  -- indicator of W lies in the orbit ideal of y
  have hWI : OrbIdeal G y (sInd G W) := by
    intro g hg
    show evalRep G [(1, W)] g = 0
    rw [ev_cons, ev_nil]
    by_cases hgW : G.bmem W g
    · exfalso
      obtain ⟨u, rfl⟩ := (G.bmem_bunit _).mp (hW g hgW)
      rw [G.rng_unit] at hg
      obtain ⟨k, hk, hks⟩ := hg
      exact hn ⟨k, hk, by rw [hks]; exact hgW⟩
    · simp [hgW]; exact Rat.add_zero 0
  have hne : sInd G W ≠ sZero G := by
    intro e
    have := congrArg (fun f => sEval G f (G.unit x)) e
    change evalRep G [(1, W)] (G.unit x) = 0 at this
    rw [ev_cons, ev_nil] at this
    simp [hx] at this
    exact one_add_zero_ne this
  have hone := hS.2 (OrbIdeal G y) (orbIdeal_ideal G y) ⟨sInd G W, hWI, hne⟩ (sOne G)
  have := hone (G.unit y) ⟨G.unit y, G.rng_unit y, by rw [G.rng_unit, G.src_unit]⟩
  change evalRep G [(1, G.bunit)] (G.unit y) = 0 at this
  rw [ev_cons, ev_nil] at this
  simp [(G.bmem_bunit _).mpr ⟨y, rfl⟩] at this
  exact one_add_zero_ne this

end

end D217

namespace D217

section
variable (G : AmpleGroupoid)

open Classical in
noncomputable def tau (w v : G.U) : List (Rat × G.Bisect) → Rat
  | [] => 0
  | p :: L => (if ∃ g, G.bmem p.2 g ∧ G.src g = w ∧ G.rng g = v then p.1 else 0) + tau w v L

open Classical in
noncomputable def lsum (D : List G.G) (φ : G.G → Rat) : Rat :=
  D.foldr (fun g acc => φ g + acc) 0

theorem lsum_nil (φ : G.G → Rat) : lsum G [] φ = 0 := rfl
theorem lsum_cons (g : G.G) (D : List G.G) (φ : G.G → Rat) : lsum G (g :: D) φ = φ g + lsum G D φ := rfl

theorem lsum_add (D : List G.G) (φ ψ : G.G → Rat) :
    lsum G D (fun g => φ g + ψ g) = lsum G D φ + lsum G D ψ := by
  induction D with
  | nil => show (0 : Rat) = 0 + 0; rw [Rat.zero_add]
  | cons g D ih =>
    rw [lsum_cons, lsum_cons, lsum_cons, ih]
    generalize φ g = a; generalize ψ g = b; generalize lsum G D φ = c; generalize lsum G D ψ = d
    rw [Rat.add_assoc, Rat.add_assoc, ← Rat.add_assoc b, Rat.add_comm b c, Rat.add_assoc c]

theorem lsum_zero (D : List G.G) (φ : G.G → Rat) (h : ∀ g, g ∈ D → φ g = 0) : lsum G D φ = 0 := by
  induction D with
  | nil => rfl
  | cons g D ih =>
    rw [lsum_cons, h g (List.mem_cons_self), ih (fun x hx => h x (List.mem_cons_of_mem _ hx)), Rat.zero_add]

theorem lsum_single (D : List G.G) (hD : D.Nodup) (φ : G.G → Rat) (a : G.G) (ha : a ∈ D)
    (h : ∀ g, g ∈ D → g ≠ a → φ g = 0) : lsum G D φ = φ a := by
  induction D with
  | nil => exact absurd ha List.not_mem_nil
  | cons g D ih =>
    rw [lsum_cons]
    have hnd := List.nodup_cons.mp hD
    by_cases hga : g = a
    · subst hga
      rw [lsum_zero G D φ (fun x hx => h x (List.mem_cons_of_mem _ hx) (fun e => hnd.1 (e ▸ hx))), Rat.add_zero]
    · have ha' : a ∈ D := by
        rcases List.mem_cons.mp ha with e | e
        · exact absurd e.symm hga
        · exact e
      rw [h g (List.mem_cons_self) hga, Rat.zero_add, ih hnd.2 ha' (fun x hx => h x (List.mem_cons_of_mem _ hx))]

/-- evaluation sums over a duplicate-free list of arrows w -> v containing all relevant arrows -/
theorem tau_eq_lsum (w v : G.U) (D : List G.G) (hD : D.Nodup)
    (hDa : ∀ g, g ∈ D → G.src g = w ∧ G.rng g = v) :
    ∀ L : List (Rat × G.Bisect),
      (∀ p, p ∈ L → ∀ g, G.bmem p.2 g → G.src g = w → G.rng g = v → g ∈ D) →
      tau G w v L = lsum G D (evalRep G L) := by
  intro L
  induction L with
  | nil => intro _; exact (lsum_zero G D _ (fun _ _ => rfl)).symm
  | cons p rest ih =>
    intro hL
    have e1 : lsum G D (evalRep G (p :: rest)) =
        lsum G D (fun g => (open Classical in if G.bmem p.2 g then p.1 else 0)) + lsum G D (evalRep G rest) :=
      lsum_add G D _ _
    rw [e1, ← ih (fun q hq => hL q (List.mem_cons_of_mem _ hq))]
    show (open Classical in if ∃ g, G.bmem p.2 g ∧ G.src g = w ∧ G.rng g = v then p.1 else 0) + tau G w v rest = _
    congr 1
    by_cases hex : ∃ g, G.bmem p.2 g ∧ G.src g = w ∧ G.rng g = v
    · obtain ⟨a, haB, haw, hav⟩ := hex
      have haD : a ∈ D := hL p List.mem_cons_self a haB haw hav
      rw [lsum_single G D hD _ a haD (fun g hg hga => by
        have hgB : ¬ G.bmem p.2 g := fun hgB => hga (G.bisect_src_inj p.2 g a hgB haB (by rw [(hDa g hg).1, haw]))
        simp [hgB])]
      simp [haB, show (∃ g, G.bmem p.2 g ∧ G.src g = w ∧ G.rng g = v) from ⟨a, haB, haw, hav⟩]
    · rw [lsum_zero G D _ (fun g hg => by
        have hgB : ¬ G.bmem p.2 g := fun hgB => hex ⟨g, hgB, (hDa g hg).1, (hDa g hg).2⟩
        simp [hgB])]
      simp [hex]

end

end D217

namespace D217

section
variable (G : AmpleGroupoid)

open Classical in
noncomputable def ndup : List G.G → List G.G
  | [] => []
  | g :: l => if g ∈ ndup l then ndup l else g :: ndup l

theorem ndup_mem (l : List G.G) (x : G.G) : x ∈ ndup G l ↔ x ∈ l := by
  induction l with
  | nil => exact Iff.rfl
  | cons g l ih =>
    show (open Classical in x ∈ (if g ∈ ndup G l then ndup G l else g :: ndup G l)) ↔ _
    by_cases h : g ∈ ndup G l
    · rw [if_pos h, ih, List.mem_cons]
      constructor
      · exact Or.inr
      · rintro (rfl | hx); exact (ih).mp h; exact hx
    · rw [if_neg h, List.mem_cons, List.mem_cons, ih]

theorem ndup_nodup (l : List G.G) : (ndup G l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons g l ih =>
    show (open Classical in (if g ∈ ndup G l then ndup G l else g :: ndup G l)).Nodup
    by_cases h : g ∈ ndup G l
    · rw [if_pos h]; exact ih
    · rw [if_neg h]; exact List.nodup_cons.mpr ⟨h, ih⟩

open Classical in
noncomputable def arrs (w v : G.U) : List (Rat × G.Bisect) → List G.G
  | [] => []
  | p :: L => (if h : ∃ g, G.bmem p.2 g ∧ G.src g = w ∧ G.rng g = v then [Classical.choose h] else []) ++ arrs w v L

theorem arrs_spec (w v : G.U) (L : List (Rat × G.Bisect)) :
    (∀ g, g ∈ arrs G w v L → G.src g = w ∧ G.rng g = v) ∧
    (∀ p, p ∈ L → ∀ g, G.bmem p.2 g → G.src g = w → G.rng g = v → g ∈ arrs G w v L) := by
  induction L with
  | nil => exact ⟨fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩
  | cons p L ih =>
    show (∀ g, g ∈ (open Classical in (if h : ∃ g, G.bmem p.2 g ∧ G.src g = w ∧ G.rng g = v then [Classical.choose h] else []) ++ arrs G w v L) → _) ∧
      (∀ q, q ∈ p :: L → ∀ g, G.bmem q.2 g → G.src g = w → G.rng g = v →
        g ∈ (open Classical in (if h : ∃ g, G.bmem p.2 g ∧ G.src g = w ∧ G.rng g = v then [Classical.choose h] else []) ++ arrs G w v L))
    by_cases hex : ∃ g, G.bmem p.2 g ∧ G.src g = w ∧ G.rng g = v
    · rw [dif_pos hex]
      have hs := Classical.choose_spec hex
      refine ⟨fun g hg => ?_, fun q hq g hgq hgw hgv => ?_⟩
      · rcases List.mem_append.mp hg with h1 | h1
        · rw [List.mem_singleton.mp h1]; exact hs.2
        · exact ih.1 g h1
      · rcases List.mem_cons.mp hq with rfl | h2
        · apply List.mem_append_left
          rw [List.mem_singleton]
          exact G.bisect_src_inj q.2 g _ hgq hs.1 (by rw [hgw, hs.2.1])
        · exact List.mem_append_right _ (ih.2 q h2 g hgq hgw hgv)
    · rw [dif_neg hex]
      refine ⟨fun g hg => ih.1 g (by simpa using hg), fun q hq g hgq hgw hgv => ?_⟩
      rcases List.mem_cons.mp hq with rfl | h2
      · exact absurd ⟨g, hgq, hgw, hgv⟩ hex
      · exact List.mem_append_right _ (ih.2 q h2 g hgq hgw hgv)

theorem tau_inv (w v : G.U) (L1 L2 : List (Rat × G.Bisect)) (h : SameEval G L1 L2) :
    tau G w v L1 = tau G w v L2 := by
  let D := ndup G (arrs G w v L1 ++ arrs G w v L2)
  have hDa : ∀ g, g ∈ D → G.src g = w ∧ G.rng g = v := by
    intro g hg
    rcases List.mem_append.mp ((ndup_mem G _ g).mp hg) with h1 | h1
    · exact (arrs_spec G w v L1).1 g h1
    · exact (arrs_spec G w v L2).1 g h1
  rw [tau_eq_lsum G w v D (ndup_nodup G _) hDa L1 (fun p hp g hg hw hv =>
      (ndup_mem G _ g).mpr (List.mem_append_left _ ((arrs_spec G w v L1).2 p hp g hg hw hv))),
    tau_eq_lsum G w v D (ndup_nodup G _) hDa L2 (fun p hp g hg hw hv =>
      (ndup_mem G _ g).mpr (List.mem_append_right _ ((arrs_spec G w v L2).2 p hp g hg hw hv)))]
  have : evalRep G L1 = evalRep G L2 := funext h
  rw [this]

end

end D217

namespace D217

def rsum {α : Type} : List α → (α → Rat) → Rat
  | [], _ => 0
  | a :: l, f => f a + rsum l f

section
variable {α : Type}

theorem rsum_add (l : List α) (f g : α → Rat) : rsum l (fun a => f a + g a) = rsum l f + rsum l g := by
  induction l with
  | nil => show (0 : Rat) = 0 + 0; rw [Rat.zero_add]
  | cons a l ih =>
    show (f a + g a) + rsum l (fun a => f a + g a) = (f a + rsum l f) + (g a + rsum l g)
    rw [ih]
    generalize f a = x; generalize g a = y; generalize rsum l f = z; generalize rsum l g = t
    rw [Rat.add_assoc, Rat.add_assoc, ← Rat.add_assoc y, Rat.add_comm y z, Rat.add_assoc z]

theorem rsum_zero (l : List α) (f : α → Rat) (h : ∀ a, a ∈ l → f a = 0) : rsum l f = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show f a + rsum l f = 0
    rw [h a List.mem_cons_self, ih (fun b hb => h b (List.mem_cons_of_mem _ hb)), Rat.zero_add]

theorem rsum_mul (l : List α) (c : Rat) (f : α → Rat) : rsum l (fun a => c * f a) = c * rsum l f := by
  induction l with
  | nil => show (0 : Rat) = c * 0; rw [Rat.mul_zero]
  | cons a l ih => show c * f a + rsum l _ = c * (f a + rsum l f); rw [ih, Rat.mul_add]

theorem rsum_congr (l : List α) (f g : α → Rat) (h : ∀ a, a ∈ l → f a = g a) : rsum l f = rsum l g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show f a + rsum l f = g a + rsum l g
    rw [h a List.mem_cons_self, ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

theorem rsum_filter (l : List α) (b : α → Bool) (f : α → Rat) :
    rsum l f = rsum (l.filter b) f + rsum (l.filter (fun a => !b a)) f := by
  induction l with
  | nil => show (0 : Rat) = 0 + 0; rw [Rat.zero_add]
  | cons a l ih =>
    cases hb : b a with
    | true =>
      rw [List.filter_cons_of_pos hb, List.filter_cons_of_neg (by simp [hb])]
      show f a + rsum l f = (f a + rsum _ f) + rsum _ f
      rw [ih, Rat.add_assoc]
    | false =>
      rw [List.filter_cons_of_neg (by simp [hb]), List.filter_cons_of_pos (by simp [hb])]
      show f a + rsum l f = rsum _ f + (f a + rsum _ f)
      rw [ih]
      generalize f a = x; generalize rsum (List.filter b l) f = y; generalize rsum (List.filter (fun a => !b a) l) f = z
      rw [← Rat.add_assoc, Rat.add_comm x y, Rat.add_assoc]

open Classical in
/-- regrouping by keys -/
theorem regroup {β : Type} (a : α → Rat) (k : α → Option β) (φ : β → Rat) :
    ∀ (n : Nat) (l : List α), l.length ≤ n →
      (∀ x, rsum l (fun q => if k q = some x then a q else 0) = 0) →
      rsum l (fun q => a q * Option.elim (k q) 0 φ) = 0 := by
  intro n
  induction n with
  | zero =>
    intro l hl _
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; rfl
  | succ n ih =>
    intro l hl hx
    by_cases hex : ∃ q, q ∈ l ∧ k q ≠ none
    · obtain ⟨q0, hq0, hk0⟩ := hex
      obtain ⟨x0, hx0⟩ : ∃ x0, k q0 = some x0 := by
        cases h : k q0 with
        | none => exact absurd h hk0
        | some x0 => exact ⟨x0, rfl⟩
      let b : α → Bool := fun q => decide (k q = some x0)
      have hbt : ∀ q, b q = true ↔ k q = some x0 := fun q => decide_eq_true_iff
      have hbf : ∀ q, (!b q) = true ↔ ¬ k q = some x0 := fun q => by
        constructor
        · intro h e; rw [(hbt q).mpr e] at h; exact absurd h (by decide)
        · intro h; cases hq : b q with
          | true => exact absurd ((hbt q).mp hq) h
          | false => rfl
      rw [rsum_filter l b]
      have h1 : rsum (l.filter b) (fun q => a q * Option.elim (k q) 0 φ) = 0 := by
        rw [rsum_congr _ _ (fun q => φ x0 * (if k q = some x0 then a q else 0)) (fun q hq => by
          have := (hbt q).mp (List.mem_filter.mp hq).2
          rw [this, if_pos rfl]; show a q * φ x0 = φ x0 * a q; rw [Rat.mul_comm])]
        rw [rsum_mul]
        have hsplit := rsum_filter l b (fun q => if k q = some x0 then a q else 0)
        rw [hx x0, rsum_zero (l.filter (fun a => !b a)) _ (fun q hq => by
          rw [if_neg ((hbf q).mp (List.mem_filter.mp hq).2)]), Rat.add_zero] at hsplit
        rw [← hsplit, Rat.mul_zero]
      rw [h1, Rat.zero_add]
      apply ih
      · have hlt : (l.filter (fun a => !b a)).length < l.length := by
          apply List.length_filter_lt_length_iff_exists.mpr
          refine ⟨q0, hq0, ?_⟩
          intro h; exact (hbf q0).mp h hx0
        omega
      · intro x
        have hs := rsum_filter l b (fun q => if k q = some x then a q else 0)
        by_cases hxx : x = x0
        · subst hxx
          exact rsum_zero _ _ (fun q hq => by rw [if_neg ((hbf q).mp (List.mem_filter.mp hq).2)])
        · rw [hx x, rsum_zero (l.filter b) _ (fun q hq => by
            have := (hbt q).mp (List.mem_filter.mp hq).2
            rw [if_neg (by rw [this]; intro e; exact hxx (Option.some.inj e).symm)]), Rat.zero_add] at hs
          exact hs.symm
    · exact rsum_zero l _ (fun q hq => by
        have : k q = none := Classical.byContradiction (fun h => hex ⟨q, hq, h⟩)
        rw [this]; exact Rat.mul_zero _)

end

end D217

namespace D217

section
variable (G : AmpleGroupoid)

theorem tau_app (w v : G.U) (A B : List (Rat × G.Bisect)) : tau G w v (A ++ B) = tau G w v A + tau G w v B := by
  induction A with
  | nil => show tau G w v B = 0 + tau G w v B; rw [Rat.zero_add]
  | cons p A ih =>
    show (open Classical in if ∃ g, G.bmem p.2 g ∧ G.src g = w ∧ G.rng g = v then p.1 else 0) + tau G w v (A ++ B) =
      ((open Classical in if ∃ g, G.bmem p.2 g ∧ G.src g = w ∧ G.rng g = v then p.1 else 0) + tau G w v A) + tau G w v B
    rw [ih, Rat.add_assoc]

theorem tau_smul (w v : G.U) (r : Rat) (L : List (Rat × G.Bisect)) :
    tau G w v (L.map (fun p => (r * p.1, p.2))) = r * tau G w v L := by
  induction L with
  | nil => show (0 : Rat) = r * 0; rw [Rat.mul_zero]
  | cons p L ih =>
    show (open Classical in if ∃ g, G.bmem p.2 g ∧ G.src g = w ∧ G.rng g = v then r * p.1 else 0) + tau G w v (L.map _) =
      r * ((open Classical in if ∃ g, G.bmem p.2 g ∧ G.src g = w ∧ G.rng g = v then p.1 else 0) + tau G w v L)
    rw [ih, Rat.mul_add]
    by_cases h : ∃ g, G.bmem p.2 g ∧ G.src g = w ∧ G.rng g = v
    · simp [h]
    · simp [h]

open Classical in
noncomputable def kq (w : G.U) (q : Rat × G.Bisect) : Option G.U :=
  if h : ∃ c, G.bmem q.2 c ∧ G.src c = w then some (G.rng (Classical.choose h)) else none

theorem kq_iff (w x : G.U) (q : Rat × G.Bisect) :
    kq G w q = some x ↔ ∃ c, G.bmem q.2 c ∧ G.src c = w ∧ G.rng c = x := by
  unfold kq
  by_cases h : ∃ c, G.bmem q.2 c ∧ G.src c = w
  · rw [dif_pos h]
    have hs := Classical.choose_spec h
    constructor
    · intro e; exact ⟨_, hs.1, hs.2, Option.some.inj e⟩
    · rintro ⟨c, hc, hcw, hcx⟩
      have : c = Classical.choose h := G.bisect_src_inj q.2 c _ hc hs.1 (by rw [hcw, hs.2])
      rw [← this, hcx]
  · rw [dif_neg h]
    constructor
    · intro e; exact absurd e (by simp)
    · rintro ⟨c, hc, hcw, _⟩; exact absurd ⟨c, hc, hcw⟩ h

open Classical in
theorem tau_rsum (w x : G.U) (L : List (Rat × G.Bisect)) :
    tau G w x L = rsum L (fun q => if kq G w q = some x then q.1 else 0) := by
  induction L with
  | nil => rfl
  | cons q L ih =>
    show (open Classical in if ∃ g, G.bmem q.2 g ∧ G.src g = w ∧ G.rng g = x then q.1 else 0) + tau G w x L =
      (if kq G w q = some x then q.1 else 0) + rsum L _
    rw [ih]
    by_cases h : ∃ g, G.bmem q.2 g ∧ G.src g = w ∧ G.rng g = x
    · rw [if_pos h, if_pos ((kq_iff G w x q).mpr h)]
    · rw [if_neg h, if_neg (fun e => h ((kq_iff G w x q).mp e))]

theorem bmul_arr (B C : G.Bisect) (w v : G.U) :
    (∃ g, G.bmem (G.bmul B C) g ∧ G.src g = w ∧ G.rng g = v) ↔
      ∃ x, (∃ c, G.bmem C c ∧ G.src c = w ∧ G.rng c = x) ∧ (∃ a, G.bmem B a ∧ G.src a = x ∧ G.rng a = v) := by
  constructor
  · rintro ⟨g, hg, hgw, hgv⟩
    rw [G.bmem_bmul] at hg
    obtain ⟨a, c, hac, ha, hc, rfl⟩ := hg
    exact ⟨G.rng c, ⟨c, hc, by rw [← hgw, G.src_mul], rfl⟩, ⟨a, ha, hac, by rw [← hgv, G.rng_mul]⟩⟩
  · rintro ⟨x, ⟨c, hc, hcw, hcx⟩, ⟨a, ha, hax, hav⟩⟩
    have hac : G.src a = G.rng c := by rw [hax, hcx]
    refine ⟨G.mul a c hac, ?_, by rw [G.src_mul, hcw], by rw [G.rng_mul, hav]⟩
    rw [G.bmem_bmul]; exact ⟨a, c, hac, ha, hc, rfl⟩

noncomputable def kmatch (w : G.U) (φ : G.U → Rat) (q : Rat × G.Bisect) : Rat :=
  Option.elim (kq G w q) 0 φ

theorem tau_map_p (w v : G.U) (p : Rat × G.Bisect) (L2 : List (Rat × G.Bisect)) :
    tau G w v (L2.map (fun q => (p.1 * q.1, G.bmul p.2 q.2))) =
      rsum L2 (fun q => q.1 * kmatch G w (fun x => tau G x v [p]) q) := by
  induction L2 with
  | nil => rfl
  | cons q L2 ih =>
    show (open Classical in if ∃ g, G.bmem (G.bmul p.2 q.2) g ∧ G.src g = w ∧ G.rng g = v then p.1 * q.1 else 0) +
      tau G w v (L2.map _) = q.1 * kmatch G w (fun x => tau G x v [p]) q + rsum L2 _
    rw [ih]
    congr 1
    unfold kmatch
    cases hk : kq G w q with
    | none =>
      have hn : ¬ ∃ c, G.bmem q.2 c ∧ G.src c = w := by
        intro ⟨c, hc, hcw⟩
        have := (kq_iff G w (G.rng c) q).mpr ⟨c, hc, hcw, rfl⟩
        rw [hk] at this; exact absurd this (by simp)
      have hn2 : ¬ ∃ g, G.bmem (G.bmul p.2 q.2) g ∧ G.src g = w ∧ G.rng g = v := by
        intro h
        obtain ⟨x, ⟨c, hc, hcw, _⟩, _⟩ := (bmul_arr G p.2 q.2 w v).mp h
        exact hn ⟨c, hc, hcw⟩
      simp [hn2]
    | some x =>
      have hcx := (kq_iff G w x q).mp hk
      show _ = q.1 * ((open Classical in if ∃ g, G.bmem p.2 g ∧ G.src g = x ∧ G.rng g = v then p.1 else 0) + 0)
      by_cases ha : ∃ a, G.bmem p.2 a ∧ G.src a = x ∧ G.rng a = v
      · have h2 : ∃ g, G.bmem (G.bmul p.2 q.2) g ∧ G.src g = w ∧ G.rng g = v := (bmul_arr G p.2 q.2 w v).mpr ⟨x, hcx, ha⟩
        rw [if_pos h2, if_pos ha, Rat.add_zero, Rat.mul_comm]
      · have h2 : ¬ ∃ g, G.bmem (G.bmul p.2 q.2) g ∧ G.src g = w ∧ G.rng g = v := by
          intro h
          obtain ⟨x', ⟨c, hc, hcw, hcx'⟩, hax⟩ := (bmul_arr G p.2 q.2 w v).mp h
          obtain ⟨c0, hc0, hc0w, hc0x⟩ := hcx
          have : c = c0 := G.bisect_src_inj q.2 c c0 hc hc0 (by rw [hcw, hc0w])
          subst this
          rw [hcx'] at hc0x; subst hc0x
          exact ha hax
        rw [if_neg h2, if_neg ha, Rat.add_zero, Rat.mul_zero]

theorem tau_mulRep (w v : G.U) (L1 L2 : List (Rat × G.Bisect)) :
    tau G w v (mulRep G L1 L2) = rsum L2 (fun q => q.1 * kmatch G w (fun x => tau G x v L1) q) := by
  induction L1 with
  | nil =>
    exact (rsum_zero L2 _ (fun q _ => by
      unfold kmatch; cases kq G w q with
      | none => exact Rat.mul_zero _
      | some x => exact Rat.mul_zero _)).symm
  | cons p rest ih =>
    show tau G w v ((L2.map (fun q => (p.1 * q.1, G.bmul p.2 q.2))) ++ mulRep G rest L2) = _
    rw [tau_app, tau_map_p, ih, ← rsum_add]
    refine rsum_congr _ _ _ (fun q _ => ?_)
    unfold kmatch
    cases kq G w q with
    | none => show q.1 * 0 + q.1 * 0 = q.1 * 0; rw [Rat.mul_zero, Rat.add_zero]
    | some x =>
      show q.1 * tau G x v [p] + q.1 * tau G x v rest = q.1 * tau G x v (p :: rest)
      rw [← Rat.mul_add]
      show _ = q.1 * ((open Classical in if ∃ g, G.bmem p.2 g ∧ G.src g = x ∧ G.rng g = v then p.1 else 0) + tau G x v rest)
      show q.1 * ((open Classical in if ∃ g, G.bmem p.2 g ∧ G.src g = x ∧ G.rng g = v then p.1 else 0) + 0 + tau G x v rest) = _
      rw [Rat.add_zero]

end

end D217

namespace D217

section
variable (G : AmpleGroupoid)

def Jid (f : SteinbergElem G) : Prop :=
  ∃ L : List (Rat × G.Bisect), f = mkS G L ∧ ∀ w v, tau G w v L = 0

theorem mk_rep (f : SteinbergElem G) : ∃ L, f = mkS G L := by
  induction f using Quot.ind with | _ L => exact ⟨L, rfl⟩

theorem Jid_ideal : IsTwoSidedIdeal G (Jid G) := by
  refine ⟨⟨[], rfl, fun _ _ => rfl⟩, ?_, ?_, ?_, ?_⟩
  · rintro f g ⟨L, rfl, hL⟩ ⟨L', rfl, hL'⟩
    exact ⟨L ++ L', rfl, fun w v => by rw [tau_app, hL, hL', Rat.add_zero]⟩
  · rintro r f ⟨L, rfl, hL⟩
    exact ⟨L.map (fun p => (r * p.1, p.2)), rfl, fun w v => by rw [tau_smul, hL, Rat.mul_zero]⟩
  · rintro h f ⟨L2, rfl, hL2⟩
    obtain ⟨L1, rfl⟩ := mk_rep G h
    refine ⟨mulRep G L1 L2, rfl, fun w v => ?_⟩
    rw [tau_mulRep]
    exact regroup (fun q => q.1) (kq G w) (fun x => tau G x v L1) L2.length L2 (Nat.le_refl _)
      (fun x => by rw [← tau_rsum]; exact hL2 w x)
  · rintro f h ⟨L1, rfl, hL1⟩
    obtain ⟨L2, rfl⟩ := mk_rep G h
    refine ⟨mulRep G L1 L2, rfl, fun w v => ?_⟩
    rw [tau_mulRep]
    exact rsum_zero L2 _ (fun q _ => by
      unfold kmatch
      cases kq G w q with
      | none => exact Rat.mul_zero _
      | some x => show q.1 * tau G x v L1 = 0; rw [hL1, Rat.mul_zero])

theorem one_not_J (hU : ∃ _ : G.U, True) : ¬ Jid G (sOne G) := by
  rintro ⟨L, hL, h0⟩
  obtain ⟨w, _⟩ := hU
  have hse : SameEval G [(1, G.bunit)] L := fun g => by
    have := congrArg (fun f => sEval G f g) hL
    exact this
  have := h0 w w
  rw [← tau_inv G w w _ _ hse] at this
  change (open Classical in if ∃ g, G.bmem G.bunit g ∧ G.src g = w ∧ G.rng g = w then (1 : Rat) else 0) + 0 = 0 at this
  rw [if_pos ⟨G.unit w, (G.bmem_bunit _).mpr ⟨w, rfl⟩, G.src_unit w, G.rng_unit w⟩, Rat.add_zero] at this
  exact absurd this (by decide)

theorem simple_effective (hU : ∃ _ : G.U, True) (hS : IsSimpleSteinberg G) : IsEffective G := by
  intro B hB g0 hg0
  apply Classical.byContradiction
  intro hn
  let L : List (Rat × G.Bisect) := [(1, B), (-1, G.bsrc B)]
  have hJ : Jid G (mkS G L) := by
    refine ⟨L, rfl, fun w v => ?_⟩
    have hiff : (∃ g, G.bmem B g ∧ G.src g = w ∧ G.rng g = v) ↔
        (∃ g, G.bmem (G.bsrc B) g ∧ G.src g = w ∧ G.rng g = v) := by
      constructor
      · rintro ⟨g, hg, hgw, hgv⟩
        refine ⟨G.unit (G.src g), (G.bmem_bsrc _ _).mpr ⟨g, hg, rfl⟩, by rw [G.src_unit, hgw], ?_⟩
        rw [G.rng_unit, hB g hg, hgv]
      · rintro ⟨g, hg, hgw, hgv⟩
        obtain ⟨a, ha, rfl⟩ := (G.bmem_bsrc _ _).mp hg
        rw [G.src_unit] at hgw; rw [G.rng_unit] at hgv
        exact ⟨a, ha, hgw, by rw [← hB a ha, hgv]⟩
    change (open Classical in if ∃ g, G.bmem B g ∧ G.src g = w ∧ G.rng g = v then (1 : Rat) else 0) +
      ((open Classical in if ∃ g, G.bmem (G.bsrc B) g ∧ G.src g = w ∧ G.rng g = v then (-1 : Rat) else 0) + 0) = 0
    by_cases h : ∃ g, G.bmem B g ∧ G.src g = w ∧ G.rng g = v
    · rw [if_pos h, if_pos (hiff.mp h), Rat.add_zero, Rat.add_neg_cancel]
    · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h')), Rat.add_zero, Rat.add_zero]
  have hne : mkS G L ≠ sZero G := by
    intro e
    have := congrArg (fun f => sEval G f g0) e
    change evalRep G L g0 = 0 at this
    have hns : ¬ G.bmem (G.bsrc B) g0 := by
      intro h
      obtain ⟨a, _, rfl⟩ := (G.bmem_bsrc _ _).mp h
      exact hn ((G.bmem_bunit _).mpr ⟨_, rfl⟩)
    change (open Classical in if G.bmem B g0 then (1 : Rat) else 0) +
      ((open Classical in if G.bmem (G.bsrc B) g0 then (-1 : Rat) else 0) + 0) = 0 at this
    rw [if_pos hg0, if_neg hns, Rat.add_zero, Rat.add_zero] at this
    exact absurd this (by decide)
  exact one_not_J G hU (hS.2 (Jid G) (Jid_ideal G) ⟨_, hJ, hne⟩ (sOne G))

theorem part2_forward (hU : ∃ _ : G.U, True) (hS : IsSimpleSteinberg G) :
    IsMinimal G ∧ IsEffective G ∧ (∀ f, IsSingular G f → f = sZero G) :=
  ⟨simple_minimal G hS, simple_effective G hU hS, simple_no_sing G hU hS⟩

end

end D217

namespace D217

section
variable (G : AmpleGroupoid)

theorem ind_eval (B : G.Bisect) (x : G.G) : sEval G (sInd G B) x = (open Classical in if G.bmem B x then 1 else 0) := by
  show evalRep G [(1, B)] x = _
  rw [ev_cons, ev_nil, Rat.add_zero]

theorem ind_ext (B C : G.Bisect) (h : ∀ x, G.bmem B x ↔ G.bmem C x) : sInd G B = sInd G C := by
  apply sext; intro x; rw [ind_eval, ind_eval]
  by_cases hb : G.bmem B x
  · rw [if_pos hb, if_pos ((h x).mp hb)]
  · rw [if_neg hb, if_neg (fun hc => hb ((h x).mpr hc))]

theorem ind_mul (B C : G.Bisect) : sMul G (sInd G B) (sInd G C) = sInd G (G.bmul B C) := by
  apply sext; intro x
  show evalRep G [((1 : Rat) * 1, G.bmul B C)] x = evalRep G [(1, G.bmul B C)] x
  rw [Rat.one_mul]

theorem unit_bmul_iff (W R : G.Bisect) (hW : IsUnitBisect G W) (hR : IsUnitBisect G R) (x : G.G) :
    G.bmem (G.bmul W R) x ↔ G.bmem W x ∧ G.bmem R x := by
  rw [G.bmem_bmul]
  constructor
  · rintro ⟨a, b, hab, ha, hb, rfl⟩
    obtain ⟨z, rfl⟩ := (G.bmem_bunit _).mp (hR b hb)
    rw [mul_unit_eq G a (G.unit z) hab z rfl]
    obtain ⟨z', rfl⟩ := (G.bmem_bunit _).mp (hW a ha)
    have : z' = z := by rw [← G.src_unit z', hab, G.rng_unit]
    subst this
    exact ⟨ha, hb⟩
  · rintro ⟨hw, hr⟩
    obtain ⟨z, rfl⟩ := (G.bmem_bunit _).mp (hW x hw)
    exact ⟨G.unit z, G.unit z, by rw [G.src_unit, G.rng_unit], hw, hr, mul_unit_eq G _ _ _ z rfl⟩

theorem compl_iff (W R : G.Bisect) (hW : IsUnitBisect G W) (hR : IsUnitBisect G R) (x : G.G) :
    G.bmem (G.bmul W (G.bcompl_unit R hR)) x ↔ G.bmem W x ∧ ¬ G.bmem R x := by
  have hc : IsUnitBisect G (G.bcompl_unit R hR) := fun g hg => ((G.bmem_bcompl_unit R hR g).mp hg).1
  rw [unit_bmul_iff G W _ hW hc]
  have hcx := G.bmem_bcompl_unit R hR x
  constructor
  · rintro ⟨hw, h2⟩; exact ⟨hw, (hcx.mp h2).2⟩
  · rintro ⟨hw, hn⟩; exact ⟨hw, hcx.mpr ⟨hW x hw, hn⟩⟩

theorem bmul_unit_iff_unitBisect (W R : G.Bisect) (hW : IsUnitBisect G W) (hR : IsUnitBisect G R) :
    IsUnitBisect G (G.bmul W R) := fun g hg => hW g ((unit_bmul_iff G W R hW hR g).mp hg).1

/-- E * E^{-1} is a unit bisection containing the ranges of E -/
theorem eeinv_iff (E : G.Bisect) (x : G.G) :
    G.bmem (G.bmul E (G.binv E)) x ↔ ∃ e, G.bmem E e ∧ x = G.unit (G.rng e) := by
  rw [G.bmem_bmul]
  constructor
  · rintro ⟨a, b, hab, ha, hb, rfl⟩
    rw [G.bmem_binv] at hb
    have e1 : a = G.inv b := G.bisect_src_inj E a (G.inv b) ha hb (by rw [G.src_inv, hab])
    subst e1
    refine ⟨G.inv b, hb, ?_⟩
    rw [mulc_r G (inv_inv G b).symm hab (by rw [G.rng_inv, G.src_inv])]
    exact G.mul_inv (G.inv b)
  · rintro ⟨e, he, rfl⟩
    refine ⟨e, G.inv e, (G.rng_inv e).symm, he, by rw [G.bmem_binv, inv_inv]; exact he, G.mul_inv e⟩

end

end D217

namespace D217

section
variable (G : AmpleGroupoid) (Rf : G.U → G.Bisect) (hRf : ∀ y, IsUnitBisect G (Rf y))

def psum : List G.U → (Rem : G.Bisect) → IsUnitBisect G Rem → SteinbergElem G
  | [], _, _ => sZero G
  | y :: ys, Rem, hRem =>
    sAdd G (sInd G (G.bmul (Rf y) Rem))
      (psum ys (G.bmul Rem (G.bcompl_unit (Rf y) (hRf y)))
        (fun g hg => hRem g ((unit_bmul_iff G Rem _ hRem
          (fun g' hg' => ((G.bmem_bcompl_unit (Rf y) (hRf y) g').mp hg').1) g).mp hg).1))

def remF : List G.U → (Rem : G.Bisect) → IsUnitBisect G Rem → G.Bisect
  | [], Rem, _ => Rem
  | y :: ys, Rem, hRem =>
    remF ys (G.bmul Rem (G.bcompl_unit (Rf y) (hRf y)))
      (fun g hg => hRem g ((unit_bmul_iff G Rem _ hRem
        (fun g' hg' => ((G.bmem_bcompl_unit (Rf y) (hRf y) g').mp hg').1) g).mp hg).1)

theorem psum_in (I : SteinbergElem G → Prop) (hI : IsTwoSidedIdeal G I) (hR : ∀ y, I (sInd G (Rf y))) :
    ∀ ys Rem hRem, I (psum G Rf hRf ys Rem hRem) := by
  intro ys
  induction ys with
  | nil => intro _ _; exact hI.1
  | cons y ys ih =>
    intro Rem hRem
    refine hI.2.1 _ _ ?_ (ih _ _)
    rw [← ind_mul]
    exact hI.2.2.2.2 _ _ (hR y)

theorem psum_eval : ∀ ys Rem hRem (x : G.G),
    sEval G (psum G Rf hRf ys Rem hRem) x +
      (open Classical in if G.bmem (remF G Rf hRf ys Rem hRem) x then (1 : Rat) else 0) =
    (open Classical in if G.bmem Rem x then (1 : Rat) else 0) := by
  intro ys
  induction ys with
  | nil => intro Rem hRem x; show (0 : Rat) + _ = _; rw [Rat.zero_add]; rfl
  | cons y ys ih =>
    intro Rem hRem x
    have hc : IsUnitBisect G (G.bcompl_unit (Rf y) (hRf y)) :=
      fun g' hg' => ((G.bmem_bcompl_unit (Rf y) (hRf y) g').mp hg').1
    let Rem' := G.bmul Rem (G.bcompl_unit (Rf y) (hRf y))
    have hRem' : IsUnitBisect G Rem' := fun g hg => hRem g ((unit_bmul_iff G Rem _ hRem hc g).mp hg).1
    have e1 := sEval_add G (sInd G (G.bmul (Rf y) Rem)) (psum G Rf hRf ys Rem' hRem') x
    show sEval G (sAdd G (sInd G (G.bmul (Rf y) Rem)) (psum G Rf hRf ys Rem' hRem')) x +
      (open Classical in if G.bmem (remF G Rf hRf ys Rem' hRem') x then (1 : Rat) else 0) = _
    rw [e1, Rat.add_assoc, ih Rem' hRem' x, ind_eval]
    have h1 := unit_bmul_iff G (Rf y) Rem (hRf y) hRem x
    have h2 := compl_iff G Rem (Rf y) hRem (hRf y) x
    by_cases hr : G.bmem Rem x
    · by_cases hy : G.bmem (Rf y) x
      · rw [if_pos (h1.mpr ⟨hy, hr⟩), if_neg (fun h => (h2.mp h).2 hy), if_pos hr, Rat.add_zero]
      · rw [if_neg (fun h => hy (h1.mp h).1), if_pos (h2.mpr ⟨hr, hy⟩), if_pos hr, Rat.zero_add]
    · rw [if_neg (fun h => hr (h1.mp h).2), if_neg (fun h => hr (h2.mp h).1), if_neg hr, Rat.add_zero]

theorem remF_mem : ∀ ys Rem hRem (x : G.G), G.bmem (remF G Rf hRf ys Rem hRem) x →
    G.bmem Rem x ∧ ∀ y, y ∈ ys → ¬ G.bmem (Rf y) x := by
  intro ys
  induction ys with
  | nil => intro Rem hRem x h; exact ⟨h, fun _ hy => absurd hy List.not_mem_nil⟩
  | cons y ys ih =>
    intro Rem hRem x h
    obtain ⟨h1, h2⟩ := ih _ _ x h
    have := (compl_iff G Rem (Rf y) hRem (hRf y) x).mp h1
    refine ⟨this.1, fun y' hy' => ?_⟩
    rcases List.mem_cons.mp hy' with rfl | hy'
    · exact this.2
    · exact h2 y' hy'

end

theorem one_in_ideal (G : AmpleGroupoid) (hmin : IsMinimal G) (I : SteinbergElem G → Prop)
    (hI : IsTwoSidedIdeal G I) (V : G.Bisect) (hVu : IsUnitBisect G V) (hVne : ∃ x, G.bmem V (G.unit x))
    (hV : I (sInd G V)) : I (sOne G) := by
  have hg : ∀ y, ∃ g, G.rng g = y ∧ G.bmem V (G.unit (G.src g)) := hmin V hVu hVne
  let gy : G.U → G.G := fun y => Classical.choose (hg y)
  have hgy : ∀ y, G.rng (gy y) = y ∧ G.bmem V (G.unit (G.src (gy y))) := fun y => Classical.choose_spec (hg y)
  let Dy : G.U → G.Bisect := fun y => Classical.choose (G.bisect_cover (gy y))
  have hDy : ∀ y, G.bmem (Dy y) (gy y) := fun y => Classical.choose_spec (G.bisect_cover (gy y))
  let Ey : G.U → G.Bisect := fun y => G.bmul (Dy y) V
  let Rf : G.U → G.Bisect := fun y => G.bmul (Ey y) (G.binv (Ey y))
  have hRf : ∀ y, IsUnitBisect G (Rf y) := by
    intro y g hg
    obtain ⟨e, _, rfl⟩ := (eeinv_iff G (Ey y) g).mp hg
    exact (G.bmem_bunit _).mpr ⟨_, rfl⟩
  have hgE : ∀ y, G.bmem (Ey y) (gy y) := by
    intro y
    show G.bmem (G.bmul (Dy y) V) (gy y)
    rw [G.bmem_bmul]
    exact ⟨gy y, G.unit (G.src (gy y)), (G.rng_unit _).symm, hDy y, (hgy y).2, G.mul_unit _ _⟩
  have hyR : ∀ y, G.bmem (Rf y) (G.unit y) := by
    intro y
    refine (eeinv_iff G (Ey y) (G.unit y)).mpr ⟨gy y, hgE y, by rw [(hgy y).1]⟩
  have hRI : ∀ y, I (sInd G (Rf y)) := by
    intro y
    show I (sInd G (G.bmul (Ey y) (G.binv (Ey y))))
    rw [← ind_mul]
    apply hI.2.2.2.2
    show I (sInd G (G.bmul (Dy y) V))
    rw [← ind_mul]
    exact hI.2.2.2.1 _ _ hV
  obtain ⟨ys, hcov⟩ := G.unit_compact Rf (fun y => ⟨hRf y, hyR y⟩)
  have hbu : IsUnitBisect G G.bunit := fun _ h => h
  have hin := psum_in G Rf hRf I hI hRI ys G.bunit hbu
  have heq : psum G Rf hRf ys G.bunit hbu = sOne G := by
    apply sext
    intro x
    have e := psum_eval G Rf hRf ys G.bunit hbu x
    have hnot : ¬ G.bmem (remF G Rf hRf ys G.bunit hbu) x := by
      intro h
      obtain ⟨hu, hn⟩ := remF_mem G Rf hRf ys G.bunit hbu x h
      obtain ⟨z, rfl⟩ := (G.bmem_bunit _).mp hu
      obtain ⟨y, hy, hyz⟩ := hcov z
      exact hn y hy hyz
    rw [if_neg hnot, Rat.add_zero] at e
    rw [e]
    exact (ind_eval G G.bunit x).symm
  rw [← heq]; exact hin

end D217

namespace D217

section
variable (G : AmpleGroupoid)

theorem inv_unit (z : G.U) : G.inv (G.unit z) = G.unit z := by
  have h1 := G.unit_mul (G.inv (G.unit z)) (by rw [G.src_unit])
  have hr : G.rng (G.inv (G.unit z)) = z := by rw [G.rng_inv, G.src_unit]
  have h2 := G.mul_inv (G.unit z)
  rw [mulc_l G (congrArg G.unit hr) _ (by rw [G.src_unit, G.rng_inv, G.src_unit])] at h1
  rw [G.rng_unit] at h2
  rw [← h1]; exact h2

theorem mul_unit_left (x : G.G) (h : G.src (G.unit (G.rng x)) = G.rng x) : G.mul (G.unit (G.rng x)) x h = x :=
  G.unit_mul x h

theorem leftW (W : G.Bisect) (hW : IsUnitBisect G W) (m : SteinbergElem G) (x : G.G) :
    sEval G (sMul G (sInd G W) m) x =
      (open Classical in if G.bmem W (G.unit (G.rng x)) then (1 : Rat) else 0) * sEval G m x := by
  obtain ⟨L, rfl⟩ := mk_rep G m
  show evalRep G (L.map (fun q => ((1 : Rat) * q.1, G.bmul W q.2)) ++ []) x = _ * evalRep G L x
  rw [ev_app, ev_nil, Rat.add_zero]
  by_cases hw : G.bmem W (G.unit (G.rng x))
  · have h1 : G.src (G.inv (G.unit (G.rng x))) = G.rng x := by rw [inv_unit, G.src_unit]
    rw [evL G 1 W L x (G.unit (G.rng x)) hw (G.rng_unit _) h1, if_pos hw]
    rw [mulc_l G (inv_unit G (G.rng x)) h1 (G.src_unit _), mul_unit_left]
  · rw [evL0 G 1 W L x (fun a ha hr => by
      obtain ⟨z, rfl⟩ := (G.bmem_bunit _).mp (hW a ha)
      rw [G.rng_unit] at hr; subst hr; exact hw ha), if_neg hw, Rat.zero_mul]

theorem rightW (W : G.Bisect) (hW : IsUnitBisect G W) (m : SteinbergElem G) (x : G.G) :
    sEval G (sMul G m (sInd G W)) x =
      sEval G m x * (open Classical in if G.bmem W (G.unit (G.src x)) then (1 : Rat) else 0) := by
  obtain ⟨L, rfl⟩ := mk_rep G m
  show evalRep G (mulRep G L [(1, W)]) x = evalRep G L x * _
  rw [mulRep_cons_right, mulRep_nil_right, Rat.add_zero]
  by_cases hw : G.bmem W (G.unit (G.src x))
  · have h1 : G.src x = G.rng (G.inv (G.unit (G.src x))) := by rw [inv_unit, G.rng_unit]
    rw [evR G 1 W L x (G.unit (G.src x)) hw (G.src_unit _) h1, if_pos hw]
    rw [mulc_r G (inv_unit G (G.src x)) h1 (G.rng_unit _).symm, G.mul_unit]
  · rw [evR0 G 1 W L x (fun b hb hs => by
      obtain ⟨z, rfl⟩ := (G.bmem_bunit _).mp (hW b hb)
      rw [G.src_unit] at hs; subst hs; exact hw hb), if_neg hw, Rat.mul_zero]

theorem kval (B : G.Bisect) (L : List (Rat × G.Bisect)) (c : Rat) (hc : ∀ x, G.bmem B x → evalRep G L x = c)
    (b : G.G) (hb : G.bmem B b) :
    sEval G (sMul G (sInd G (G.binv B)) (mkS G L)) (G.unit (G.src b)) = c := by
  show evalRep G (L.map (fun q => ((1 : Rat) * q.1, G.bmul (G.binv B) q.2)) ++ []) (G.unit (G.src b)) = c
  rw [ev_app, ev_nil, Rat.add_zero]
  have ha : G.bmem (G.binv B) (G.inv b) := by rw [G.bmem_binv, inv_inv]; exact hb
  have hr : G.rng (G.inv b) = G.rng (G.unit (G.src b)) := by rw [G.rng_inv, G.rng_unit]
  have h1 : G.src (G.inv (G.inv b)) = G.rng (G.unit (G.src b)) := by rw [inv_inv, G.rng_unit]
  rw [evL G 1 (G.binv B) L _ (G.inv b) ha hr h1, Rat.one_mul,
    mulc_l G (inv_inv G b) h1 (by rw [G.rng_unit]), G.mul_unit]
  exact hc b hb

theorem right_one (h : SteinbergElem G) : sMul G h (sOne G) = h := by
  apply sext; intro x
  show sEval G (sMul G h (sInd G G.bunit)) x = _
  rw [rightW G G.bunit (fun _ h => h) h x, if_pos ((G.bmem_bunit _).mpr ⟨_, rfl⟩), Rat.mul_one]

end

end D217

namespace D217

section
variable (G : AmpleGroupoid)

def GoodV (V D : G.Bisect) : Prop :=
  ∀ g, G.bmem D g → G.bmem V (G.unit (G.src g)) → G.bmem V (G.unit (G.rng g)) → G.bmem G.bunit g

def NiceSub (V W : G.Bisect) : Prop :=
  IsUnitBisect G V ∧ (∃ u, G.bmem V (G.unit u)) ∧ (∀ g, G.bmem V g → G.bmem W g)

theorem bsrc_unit (D : G.Bisect) : IsUnitBisect G (G.bsrc D) := by
  intro g hg
  obtain ⟨a, _, rfl⟩ := (G.bmem_bsrc _ _).mp hg
  exact (G.bmem_bunit _).mpr ⟨_, rfl⟩

theorem unit_inj {x y : G.U} (h : G.unit x = G.unit y) : x = y := by
  have := congrArg G.src h; rwa [G.src_unit, G.src_unit] at this

theorem goodA1 (D W : G.Bisect) (hW : IsUnitBisect G W) (d : G.G) (hd : G.bmem D d)
    (hdW : G.bmem W (G.unit (G.src d))) (hne : G.src d ≠ G.rng d) :
    ∃ V, NiceSub G V W ∧ GoodV G V D := by
  obtain ⟨W1, W2, hW1, hW2, h1, h2, hdis⟩ := G.unit_hausdorff (G.src d) (G.rng d) hne
  let Dr := G.bmul W2 D
  have hdr : G.bmem Dr d := by
    rw [G.bmem_bmul]
    exact ⟨G.unit (G.rng d), d, G.src_unit _, h2, hd, G.unit_mul d _⟩
  have hWW1 : IsUnitBisect G (G.bmul W W1) := bmul_unit_iff_unitBisect G W W1 hW hW1
  refine ⟨G.bmul (G.bmul W W1) (G.bsrc Dr), ⟨bmul_unit_iff_unitBisect G _ _ hWW1 (bsrc_unit G Dr), ⟨G.src d, ?_⟩, ?_⟩, ?_⟩
  · rw [unit_bmul_iff G _ _ hWW1 (bsrc_unit G Dr), unit_bmul_iff G _ _ hW hW1]
    exact ⟨⟨hdW, h1⟩, (G.bmem_bsrc _ _).mpr ⟨d, hdr, rfl⟩⟩
  · intro g hg
    rw [unit_bmul_iff G _ _ hWW1 (bsrc_unit G Dr), unit_bmul_iff G _ _ hW hW1] at hg
    exact hg.1.1
  · intro g hgD hs hr
    exfalso
    rw [unit_bmul_iff G _ _ hWW1 (bsrc_unit G Dr)] at hs hr
    obtain ⟨e, he, hes⟩ := (G.bmem_bsrc _ _).mp hs.2
    rw [G.bmem_bmul] at he
    obtain ⟨w, e', hwe, hw, he', rfl⟩ := he
    obtain ⟨z, rfl⟩ := (G.bmem_bunit _).mp (hW2 w hw)
    rw [G.src_mul] at hes
    have hge : g = e' := G.bisect_src_inj D g e' hgD he' (unit_inj G hes)
    have hz : z = G.rng e' := by rw [← G.src_unit z, hwe]
    rw [unit_bmul_iff G _ _ hW hW1] at hr
    rw [hge, ← hz] at hr
    exact hdis _ ⟨hr.1.2, hw⟩

theorem good_single (heff : IsEffective G) (D W : G.Bisect) (hW : IsUnitBisect G W)
    (hWne : ∃ u, G.bmem W (G.unit u)) : ∃ V, NiceSub G V W ∧ GoodV G V D := by
  obtain ⟨u, hu⟩ := hWne
  by_cases hex : ∃ d, G.bmem D d ∧ G.src d = u
  · obtain ⟨d, hd, hdu⟩ := hex
    have hdW : G.bmem W (G.unit (G.src d)) := by rw [hdu]; exact hu
    by_cases hne : G.src d = G.rng d
    · by_cases hdu' : G.bmem G.bunit d
      · obtain ⟨D3, h3d, h3⟩ := G.bisect_inter D G.bunit d hd hdu'
        refine ⟨G.bmul W (G.bsrc D3), ⟨bmul_unit_iff_unitBisect G _ _ hW (bsrc_unit G D3), ⟨G.src d, ?_⟩, ?_⟩, ?_⟩
        · rw [unit_bmul_iff G _ _ hW (bsrc_unit G D3)]
          exact ⟨hdW, (G.bmem_bsrc _ _).mpr ⟨d, h3d, rfl⟩⟩
        · intro g hg; exact ((unit_bmul_iff G _ _ hW (bsrc_unit G D3) g).mp hg).1
        · intro g hgD hs _
          rw [unit_bmul_iff G _ _ hW (bsrc_unit G D3)] at hs
          obtain ⟨e, he, hes⟩ := (G.bmem_bsrc _ _).mp hs.2
          have : g = e := G.bisect_src_inj D g e hgD (h3 e he).1 (unit_inj G hes)
          subst this; exact (h3 g he).2
      · -- non-unit isotropy arrow at u: use effectiveness to find a nearby non-isotropy arrow
        let DW := G.bmul D W
        have hdDW : G.bmem DW d := by
          rw [G.bmem_bmul]; exact ⟨d, G.unit (G.src d), (G.rng_unit _).symm, hd, hdW, G.mul_unit d _⟩
        obtain ⟨D3, h3d, h3⟩ := G.bisect_inter DW DW d hdDW hdDW
        have hnot : ¬ ∀ e, G.bmem D3 e → G.src e = G.rng e := fun hall => hdu' (heff D3 hall d h3d)
        have : ∃ e, G.bmem D3 e ∧ G.src e ≠ G.rng e :=
          Classical.byContradiction (fun hn => hnot (fun e he => Classical.byContradiction (fun hne' => hn ⟨e, he, hne'⟩)))
        obtain ⟨e, he3, hene⟩ := this
        have heDW := (h3 e he3).1
        rw [G.bmem_bmul] at heDW
        obtain ⟨a, w, haw, ha, hw, rfl⟩ := heDW
        obtain ⟨z, hz⟩ := (G.bmem_bunit _).mp (hW w hw)
        rw [mul_unit_eq G a w haw z hz] at hene
        have hzz : z = G.src a := by rw [haw, hz, G.rng_unit]
        rw [hz, hzz] at hw
        exact goodA1 G D W hW a ha hw hene
    · exact goodA1 G D W hW d hd hdW hne
  · have hb : IsUnitBisect G (G.bsrc D) := bsrc_unit G D
    have hc : IsUnitBisect G (G.bcompl_unit (G.bsrc D) hb) := fun g hg => ((G.bmem_bcompl_unit _ hb g).mp hg).1
    refine ⟨G.bmul W (G.bcompl_unit (G.bsrc D) hb), ⟨bmul_unit_iff_unitBisect G _ _ hW hc, ⟨u, ?_⟩, ?_⟩, ?_⟩
    · rw [compl_iff G W _ hW hb]
      refine ⟨hu, fun h => ?_⟩
      obtain ⟨a, ha, hau⟩ := (G.bmem_bsrc _ _).mp h
      exact hex ⟨a, ha, (unit_inj G hau).symm⟩
    · intro g hg; exact ((compl_iff G W _ hW hb g).mp hg).1
    · intro g hgD hs _
      exfalso
      exact ((compl_iff G W _ hW hb _).mp hs).2 ((G.bmem_bsrc _ _).mpr ⟨g, hgD, rfl⟩)

theorem good_list (heff : IsEffective G) : ∀ (Ds : List G.Bisect) (W : G.Bisect), IsUnitBisect G W →
    (∃ u, G.bmem W (G.unit u)) → ∃ V, NiceSub G V W ∧ ∀ D, D ∈ Ds → GoodV G V D := by
  intro Ds
  induction Ds with
  | nil => intro W hW hne; exact ⟨W, ⟨hW, hne, fun _ h => h⟩, fun _ h => absurd h List.not_mem_nil⟩
  | cons D Ds ih =>
    intro W hW hne
    obtain ⟨V1, ⟨hV1u, hV1ne, hV1W⟩, hg1⟩ := good_single G heff D W hW hne
    obtain ⟨V2, ⟨hV2u, hV2ne, hV2V1⟩, hg2⟩ := ih V1 hV1u hV1ne
    refine ⟨V2, ⟨hV2u, hV2ne, fun g h => hV1W g (hV2V1 g h)⟩, fun D' hD' => ?_⟩
    rcases List.mem_cons.mp hD' with rfl | hD'
    · intro g hg hs hr; exact hg1 g hg (hV2V1 _ hs) (hV2V1 _ hr)
    · exact hg2 D' hD'

end

end D217

namespace D217

section
variable (G : AmpleGroupoid)

theorem ev_zero_of (L : List (Rat × G.Bisect)) (x : G.G) (h : ∀ p, p ∈ L → ¬ G.bmem p.2 x) : evalRep G L x = 0 := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    rw [ev_cons, ih (fun q hq => h q (List.mem_cons_of_mem _ hq))]
    simp [h p List.mem_cons_self]
    exact Rat.add_zero 0

theorem part2_back (hU : ∃ _ : G.U, True) (hmin : IsMinimal G) (heff : IsEffective G)
    (hns : ∀ f, IsSingular G f → f = sZero G) : IsSimpleSteinberg G := by
  obtain ⟨u0, _⟩ := hU
  refine ⟨fun e => ?_, fun I hI ⟨f, hfI, hf0⟩ h => ?_⟩
  · have := congrArg (fun f => sEval G f (G.unit u0)) e
    change sEval G (sInd G G.bunit) (G.unit u0) = 0 at this
    rw [ind_eval, if_pos ((G.bmem_bunit _).mpr ⟨u0, rfl⟩)] at this
    exact absurd this (by decide)
  · -- f has nonempty interior support
    have hnsing : ¬ IsSingular G f := fun hs => hf0 (hns f hs)
    have hex : ∃ B : G.Bisect, (∀ g, G.bmem B g → sEval G f g ≠ 0) ∧ ∃ g, G.bmem B g := by
      apply Classical.byContradiction
      intro hn
      apply hnsing
      intro B hB g hg
      exact hn ⟨B, hB, g, hg⟩
    obtain ⟨B, hB, hBne⟩ := hex
    obtain ⟨L, rfl⟩ := mk_rep G f
    obtain ⟨B1, ⟨b0, hb0⟩, hB1B, c, hc⟩ := refine_const G L B hBne
    have hc0 : c ≠ 0 := by
      have := hB b0 (hB1B b0 hb0)
      change evalRep G L b0 ≠ 0 at this
      rwa [hc b0 hb0] at this
    let W := G.bsrc B1
    have hWu : IsUnitBisect G W := bsrc_unit G B1
    have hWne : ∃ u, G.bmem W (G.unit u) := ⟨G.src b0, (G.bmem_bsrc _ _).mpr ⟨b0, hb0, rfl⟩⟩
    let k := sMul G (sInd G (G.binv B1)) (mkS G L)
    have hkI : I k := hI.2.2.2.1 _ _ hfI
    let kW := sMul G (sMul G (sInd G W) k) (sInd G W)
    have hkWI : I kW := hI.2.2.2.2 _ _ (hI.2.2.2.1 _ _ hkI)
    have hkWu : ∀ v, G.bmem W (G.unit v) → sEval G kW (G.unit v) = c := by
      intro v hv
      show sEval G (sMul G (sMul G (sInd G W) k) (sInd G W)) (G.unit v) = c
      rw [rightW G W hWu, leftW G W hWu, G.rng_unit, G.src_unit, if_pos hv, Rat.one_mul, Rat.mul_one]
      obtain ⟨b, hb, hvb⟩ := (G.bmem_bsrc _ _).mp hv
      rw [unit_inj G hvb]
      exact kval G B1 L c hc b hb
    obtain ⟨L', hL'⟩ := mk_rep G kW
    obtain ⟨V, ⟨hVu, hVne, hVW⟩, hgood⟩ := good_list G heff (L'.map Prod.snd) W hWu hWne
    let m := sMul G (sMul G (sInd G V) kW) (sInd G V)
    have hmI : I m := hI.2.2.2.2 _ _ (hI.2.2.2.1 _ _ hkWI)
    have hm : m = sSmul G c (sInd G V) := by
      apply sext; intro x
      show sEval G (sMul G (sMul G (sInd G V) kW) (sInd G V)) x = sEval G (sSmul G c (sInd G V)) x
      rw [rightW G V hVu, leftW G V hVu, sEval_smul, ind_eval]
      by_cases hxu : G.bmem G.bunit x
      · obtain ⟨z, rfl⟩ := (G.bmem_bunit _).mp hxu
        rw [G.rng_unit, G.src_unit]
        by_cases hz : G.bmem V (G.unit z)
        · rw [if_pos hz, Rat.one_mul, Rat.mul_one, Rat.mul_one, hkWu z (hVW _ hz)]
        · rw [if_neg hz, Rat.zero_mul, Rat.zero_mul, Rat.mul_zero]
      · have hxV : ¬ G.bmem V x := fun h => hxu (hVu x h)
        rw [if_neg hxV, Rat.mul_zero]
        by_cases hr : G.bmem V (G.unit (G.rng x))
        · by_cases hs : G.bmem V (G.unit (G.src x))
          · rw [hL']
            show (open Classical in if G.bmem V (G.unit (G.rng x)) then (1 : Rat) else 0) * evalRep G L' x * _ = 0
            rw [ev_zero_of G L' x (fun p hp hpx => hxu (hgood p.2 (List.mem_map_of_mem hp) x hpx hs hr)),
              Rat.mul_zero, Rat.zero_mul]
          · rw [if_neg hs, Rat.mul_zero]
        · rw [if_neg hr, Rat.zero_mul, Rat.zero_mul]
    have hVI : I (sInd G V) := by
      have h1 := hI.2.2.1 c⁻¹ m hmI
      have e : sSmul G c⁻¹ m = sInd G V := by
        apply sext; intro x
        rw [hm, sEval_smul, sEval_smul, ← Rat.mul_assoc, Rat.inv_mul_cancel c hc0, Rat.one_mul]
      rwa [e] at h1
    have h1 := one_in_ideal G hmin I hI V hVu hVne hVI
    rw [← right_one G h]
    exact hI.2.2.2.1 _ _ h1

theorem part2 : ∀ G : AmpleGroupoid, (∃ _ : G.U, True) →
      (IsSimpleSteinberg G ↔
        IsMinimal G ∧ IsEffective G ∧ (∀ f, IsSingular G f → f = sZero G)) :=
  fun G hU => ⟨part2_forward G hU, fun ⟨hm, he, hs⟩ => part2_back G hU hm he hs⟩

end

end D217

namespace D217

section
variable (G : AmpleGroupoid)

theorem unit_mul_eq (a b : G.G) (hab : G.src a = G.rng b) (z : G.U) (ha : a = G.unit z) :
    G.mul a b hab = b := by
  have hz : z = G.rng b := by rw [← hab, ha, G.src_unit]
  subst ha; subst hz
  exact G.unit_mul b hab

theorem lw_iff (W D : G.Bisect) (hW : IsUnitBisect G W) (g : G.G) :
    G.bmem (G.bmul W D) g ↔ G.bmem D g ∧ G.bmem W (G.unit (G.rng g)) := by
  rw [G.bmem_bmul]
  constructor
  · rintro ⟨w, d, hwd, hw, hd, rfl⟩
    obtain ⟨z, hz⟩ := (G.bmem_bunit _).mp (hW w hw)
    rw [unit_mul_eq G w d hwd z hz]
    have : z = G.rng d := by rw [← hwd, hz, G.src_unit]
    refine ⟨hd, ?_⟩
    rw [← this, ← hz]; exact hw
  · rintro ⟨hd, hw⟩
    exact ⟨G.unit (G.rng g), g, G.src_unit _, hw, hd, unit_mul_eq G _ _ _ _ rfl⟩

theorem rw_iff (D W : G.Bisect) (hW : IsUnitBisect G W) (g : G.G) :
    G.bmem (G.bmul D W) g ↔ G.bmem D g ∧ G.bmem W (G.unit (G.src g)) := by
  rw [G.bmem_bmul]
  constructor
  · rintro ⟨d, w, hdw, hd, hw, rfl⟩
    obtain ⟨z, hz⟩ := (G.bmem_bunit _).mp (hW w hw)
    rw [mul_unit_eq G d w hdw z hz]
    have : z = G.src d := by rw [hdw, hz, G.rng_unit]
    refine ⟨hd, ?_⟩
    rw [← this, ← hz]; exact hw
  · rintro ⟨hd, hw⟩
    exact ⟨g, G.unit (G.src g), (G.rng_unit _).symm, hd, hw, mul_unit_eq G _ _ _ _ rfl⟩

theorem bsrc_u (B : G.Bisect) : ∀ g, G.bmem (G.bsrc B) g → G.bmem G.bunit g := by
  intro g hg
  rw [G.bmem_bsrc] at hg
  obtain ⟨a, _, rfl⟩ := hg
  exact (G.bmem_bunit _).mpr ⟨_, rfl⟩

theorem triv_rng_ne (x h : G.G) (hs : G.src h = G.src x) (hne : x ≠ h)
    (ht : TrivialIsotropy G (G.src x)) : G.rng x ≠ G.rng h := by
  intro hr
  have h1 : G.src (G.inv h) = G.rng x := by rw [G.src_inv]; exact hr.symm
  have hk := ht (G.mul (G.inv h) x h1) (by rw [G.src_mul]) (by rw [G.rng_mul, G.rng_inv, hs])
  have e1 := mul_inv_cancel_left G h x h1 (by rw [G.rng_mul, G.rng_inv])
  rw [mulc_r G hk _ (by rw [G.rng_unit, hs]), mul_unit_eq G h _ _ (G.src x) rfl] at e1
  exact hne e1.symm

theorem tclosed (B : G.Bisect) (x : G.G) (hx : ¬ G.bmem B x) (ht : TrivialIsotropy G (G.src x)) :
    ∃ C : G.Bisect, G.bmem C x ∧ ∀ y, G.bmem C y → ¬ G.bmem B y := by
  obtain ⟨D, hD⟩ := G.bisect_cover x
  by_cases hex : ∃ h, G.bmem B h ∧ G.src h = G.src x
  · obtain ⟨h, hhB, hhs⟩ := hex
    have hne : x ≠ h := fun e => hx (e ▸ hhB)
    obtain ⟨W1, W2, hW1, hW2, h1, h2, hdis⟩ :=
      G.unit_hausdorff _ _ (triv_rng_ne G x h hhs hne ht)
    refine ⟨G.bmul (G.bmul W1 D) (G.bsrc (G.bmul W2 B)), ?_, fun y hy hyB => ?_⟩
    · rw [rw_iff G _ _ (bsrc_u G _), lw_iff G _ _ hW1, G.bmem_bsrc]
      refine ⟨⟨hD, h1⟩, h, ?_, by rw [hhs]⟩
      rw [lw_iff G _ _ hW2]; exact ⟨hhB, h2⟩
    · rw [rw_iff G _ _ (bsrc_u G _), lw_iff G _ _ hW1, G.bmem_bsrc] at hy
      obtain ⟨⟨_, hy1⟩, k, hk, hyk⟩ := hy
      rw [lw_iff G _ _ hW2] at hk
      have hs : G.src y = G.src k := by
        have := congrArg G.src hyk; rw [G.src_unit, G.src_unit] at this; exact this
      have e : y = k := G.bisect_src_inj B y k hyB hk.1 hs
      subst e
      exact hdis _ ⟨hy1, hk.2⟩
  · refine ⟨G.bmul D (G.bcompl_unit (G.bsrc B) (bsrc_u G B)), ?_, fun y hy hyB => ?_⟩
    · have hc : IsUnitBisect G (G.bcompl_unit (G.bsrc B) (bsrc_u G B)) :=
        fun g hg => ((G.bmem_bcompl_unit _ _ g).mp hg).1
      rw [rw_iff G _ _ hc]
      refine ⟨hD, ?_⟩
      rw [G.bmem_bcompl_unit]
      refine ⟨(G.bmem_bunit _).mpr ⟨_, rfl⟩, fun hs => ?_⟩
      rw [G.bmem_bsrc] at hs
      obtain ⟨a, ha, hau⟩ := hs
      have : G.src (G.unit (G.src x)) = G.src (G.unit (G.src a)) := by rw [hau]
      rw [G.src_unit, G.src_unit] at this
      exact hex ⟨a, ha, this.symm⟩
    · have hc : IsUnitBisect G (G.bcompl_unit (G.bsrc B) (bsrc_u G B)) :=
        fun g hg => ((G.bmem_bcompl_unit _ _ g).mp hg).1
      rw [rw_iff G _ _ hc] at hy
      have hy2 := (G.bmem_bcompl_unit _ _ _).mp hy.2
      exact hy2.2 ((G.bmem_bsrc _ _).mpr ⟨y, hyB, rfl⟩)

theorem trefine_at (L : List (Rat × G.Bisect)) (x : G.G) (ht : TrivialIsotropy G (G.src x)) :
    ∃ C : G.Bisect, G.bmem C x ∧ ∀ y, G.bmem C y → evalRep G L y = evalRep G L x := by
  induction L with
  | nil => obtain ⟨C, hC⟩ := G.bisect_cover x; exact ⟨C, hC, fun _ _ => rfl⟩
  | cons p rest ih =>
    obtain ⟨C1, hx1, hc1⟩ := ih
    by_cases hxp : G.bmem p.2 x
    · obtain ⟨C3, hx3, h3⟩ := G.bisect_inter C1 p.2 x hx1 hxp
      refine ⟨C3, hx3, fun y hy => ?_⟩
      rw [ev_cons, ev_cons, hc1 y (h3 y hy).1]
      simp [hxp, (h3 y hy).2]
    · obtain ⟨C2, hx2, hdis⟩ := tclosed G p.2 x hxp ht
      obtain ⟨C3, hx3, h3⟩ := G.bisect_inter C1 C2 x hx1 hx2
      refine ⟨C3, hx3, fun y hy => ?_⟩
      rw [ev_cons, ev_cons, hc1 y (h3 y hy).1]
      simp [hxp, hdis y (h3 y hy).2]

theorem sing_triv_zero (f : SteinbergElem G) (hf : IsSingular G f) (x : G.G)
    (ht : TrivialIsotropy G (G.src x)) : sEval G f x = 0 := by
  induction f using Quot.ind with | _ L =>
  show evalRep G L x = 0
  apply Classical.byContradiction
  intro hne
  obtain ⟨C, hxC, hc⟩ := trefine_at G L x ht
  exact hf C (fun y hy => by show evalRep G L y ≠ 0; rw [hc y hy]; exact hne) x hxC

theorem triv_transfer (b : G.G) (ht : TrivialIsotropy G (G.src b)) : TrivialIsotropy G (G.rng b) := by
  intro k hks hkr
  have hkb : G.src k = G.rng b := hks
  have h1 : G.src (G.inv b) = G.rng (G.mul k b hkb) := by rw [G.src_inv, G.rng_mul, hkr]
  have hm := ht (G.mul (G.inv b) (G.mul k b hkb) h1) (by rw [G.src_mul, G.src_mul])
    (by rw [G.rng_mul, G.rng_inv])
  have e1 := mul_inv_cancel_left G b (G.mul k b hkb) h1 (by rw [G.rng_mul, G.rng_inv])
  rw [mulc_r G hm _ (by rw [G.rng_unit]), mul_unit_eq G b _ _ (G.src b) rfl] at e1
  -- e1 : b = mul k b
  have e2 := mul_mul_inv_cancel G k b hkb (by rw [G.src_mul, G.rng_inv])
  rw [mulc_l G e1.symm _ (by rw [G.rng_inv]), G.mul_inv] at e2
  exact e2.symm

theorem lrv_triv (x : G.U) (ht : TrivialIsotropy G x) (g : SteinbergElem G) (hg : IsSingular G g) :
    LeftRegVanishes G x g := by
  intro γ β hγ hβ
  apply sing_triv_zero G g hg
  rw [G.src_mul, G.src_inv]
  subst hβ
  exact triv_transfer G β ht

theorem lrv_one (x : G.U) : ¬ LeftRegVanishes G x (sOne G) := by
  intro h
  have := h (G.unit x) (G.unit x) (G.src_unit x) (G.src_unit x)
  revert this
  show sEval G (sInd G G.bunit) _ ≠ 0
  rw [ind_eval, if_pos ((G.bmem_bunit _).mpr ⟨G.rng (G.unit x), G.mul_inv (G.unit x)⟩)]
  decide

end

end D217

namespace D217.P3

abbrev X := Nat → Bool

def Teq (x y : X) : Prop := ∃ N, ∀ n, N ≤ n → x n = y n
def Tz (x : X) : Prop := ∃ N, ∀ n, N ≤ n → x n = false

theorem teq_refl (x : X) : Teq x x := ⟨0, fun _ _ => rfl⟩
theorem teq_symm {x y : X} (h : Teq x y) : Teq y x := by
  obtain ⟨N, hN⟩ := h; exact ⟨N, fun n hn => (hN n hn).symm⟩
theorem teq_trans {x y z : X} (h1 : Teq x y) (h2 : Teq y z) : Teq x z := by
  obtain ⟨N, hN⟩ := h1; obtain ⟨M, hM⟩ := h2
  exact ⟨max N M, fun n hn => (hN n (by omega)).trans (hM n (by omega))⟩
theorem tz_of_teq {x y : X} (h : Teq x y) (hy : Tz y) : Tz x := by
  obtain ⟨N, hN⟩ := h; obtain ⟨M, hM⟩ := hy
  exact ⟨max N M, fun n hn => (hN n (by omega)).trans (hM n (by omega))⟩

structure Arr where
  y : X
  x : X
  e : Bool
  hR : Teq y x
  he : e = true → Tz x

theorem Arr.ext' {a b : Arr} (h1 : a.y = b.y) (h2 : a.x = b.x) (h3 : a.e = b.e) : a = b := by
  cases a; cases b; simp only at h1 h2 h3; subst h1; subst h2; subst h3; rfl

def aunit (x : X) : Arr := ⟨x, x, false, teq_refl x, fun h => absurd h (by decide)⟩

def amul (a b : Arr) (h : a.x = b.y) : Arr :=
  ⟨a.y, b.x, xor a.e b.e, teq_trans a.hR (h ▸ b.hR), fun he => by
    cases ha : a.e
    · rw [ha] at he; exact b.he (by simpa using he)
    · exact tz_of_teq (teq_symm b.hR) (h ▸ a.he ha)⟩

def ainv (a : Arr) : Arr :=
  ⟨a.x, a.y, a.e, teq_symm a.hR, fun he => tz_of_teq a.hR (a.he he)⟩

end D217.P3

namespace D217.P3

def agree (n : Nat) (x x' : X) : Prop := ∀ i, i < n → x i = x' i
def splice (n : Nat) (a b : X) : X := fun i => if i < n then a i else b i

theorem agree_mono {n m : Nat} {x x' : X} (h : agree m x x') (hnm : n ≤ m) : agree n x x' :=
  fun i hi => h i (by omega)
theorem agree_splice (n : Nat) (a b : X) : agree n (splice n a b) a := fun i hi => by simp [splice, hi]
theorem splice_tail (n : Nat) (a b : X) (i : Nat) (hi : n ≤ i) : splice n a b i = b i := by
  simp [splice, show ¬ i < n by omega]

structure Bis where
  n : Nat
  dom : X → Prop
  f : X → X
  tw : X → Prop
  dom_loc : ∀ x x', agree n x x' → (dom x ↔ dom x')
  f_tail : ∀ x i, n ≤ i → f x i = x i
  f_loc : ∀ x x', agree n x x' → ∀ i, i < n → f x i = f x' i
  f_inj : ∀ x x', dom x → dom x' → f x = f x' → x = x'
  tw_dom : ∀ x, tw x → dom x ∧ Tz x
  tw_fin : ∃ l : List X, ∀ x, tw x → x ∈ l

def bm (B : Bis) (a : Arr) : Prop := B.dom a.x ∧ a.y = B.f a.x ∧ (a.e = true ↔ B.tw a.x)

theorem Bis.teq (B : Bis) (x : X) : Teq (B.f x) x := ⟨B.n, fun i hi => B.f_tail x i hi⟩

/-- the B-image of y-prefix data: if x in dom and y agrees with f x below n... -/
theorem Bis.f_splice (B : Bis) (x y : X) : agree B.n (B.f (splice B.n x y)) (B.f x) :=
  fun i hi => B.f_loc _ _ (agree_splice B.n x y) i hi

open Classical in
noncomputable def ofB (B : Bis) (x : X) : Arr :=
  ⟨B.f x, x, decide (B.tw x), B.teq x, fun h => (B.tw_dom x (by simpa using h)).2⟩

theorem bm_ofB (B : Bis) (x : X) (hx : B.dom x) : bm B (ofB B x) := ⟨hx, rfl, by simp [ofB]⟩

theorem bm_eq (B : Bis) (a : Arr) (ha : bm B a) : a = ofB B a.x := by
  refine Arr.ext' (a := a) (b := ofB B a.x) ha.2.1 rfl ?_
  simp only [ofB]
  by_cases h : B.tw a.x
  · simp [h, ha.2.2.mpr h]
  · have : a.e ≠ true := fun e => h (ha.2.2.mp e)
    simp [h]; cases hae : a.e; rfl; exact absurd hae this

def bempty : Bis where
  n := 0
  dom := fun _ => False
  f := id
  tw := fun _ => False
  dom_loc := fun _ _ _ => Iff.rfl
  f_tail := fun _ _ _ => rfl
  f_loc := fun _ _ _ _ hi => absurd hi (Nat.not_lt_zero _)
  f_inj := fun _ _ h => absurd h id
  tw_dom := fun _ h => absurd h id
  tw_fin := ⟨[], fun _ h => absurd h id⟩

def bunit : Bis where
  n := 0
  dom := fun _ => True
  f := id
  tw := fun _ => False
  dom_loc := fun _ _ _ => Iff.rfl
  f_tail := fun _ _ _ => rfl
  f_loc := fun _ _ _ _ hi => absurd hi (Nat.not_lt_zero _)
  f_inj := fun _ _ _ _ h => h
  tw_dom := fun _ h => absurd h id
  tw_fin := ⟨[], fun _ h => absurd h id⟩

/-- unit bisection on a locally-determined domain -/
def unitOn (n : Nat) (D : X → Prop) (hD : ∀ x x', agree n x x' → (D x ↔ D x')) : Bis where
  n := n
  dom := D
  f := id
  tw := fun _ => False
  dom_loc := hD
  f_tail := fun _ _ _ => rfl
  f_loc := fun _ _ h i hi => h i hi
  f_inj := fun _ _ _ _ h => h
  tw_dom := fun _ h => absurd h id
  tw_fin := ⟨[], fun _ h => absurd h id⟩

theorem image_loc (B : Bis) (y y' : X) (h : agree B.n y y') (hy : ∃ x, B.dom x ∧ B.f x = y) :
    ∃ x, B.dom x ∧ B.f x = y' := by
  obtain ⟨x, hx, rfl⟩ := hy
  refine ⟨splice B.n x y', (B.dom_loc _ _ (agree_splice B.n x y')).mpr hx, ?_⟩
  funext i
  by_cases hi : i < B.n
  · rw [B.f_loc _ x (agree_splice B.n x y') i hi]; exact h i hi
  · rw [B.f_tail _ i (by omega), splice_tail _ _ _ _ (by omega)]

def bsrcB (B : Bis) : Bis := unitOn B.n B.dom B.dom_loc

def brngB (B : Bis) : Bis :=
  unitOn B.n (fun y => ∃ x, B.dom x ∧ B.f x = y)
    (fun y y' h => ⟨fun hy => image_loc B y y' h hy, fun hy => image_loc B y' y (fun i hi => (h i hi).symm) hy⟩)

def bcomplB (W : Bis) : Bis := unitOn W.n (fun x => ¬ W.dom x) (fun x x' h => not_congr (W.dom_loc x x' h))

end D217.P3

namespace D217.P3

open Classical in
noncomputable def finv (B : Bis) (y : X) : X :=
  if h : ∃ x, B.dom x ∧ B.f x = y then Classical.choose h else y

theorem finv_spec (B : Bis) (y : X) (h : ∃ x, B.dom x ∧ B.f x = y) :
    B.dom (finv B y) ∧ B.f (finv B y) = y := by
  unfold finv; rw [dif_pos h]; exact Classical.choose_spec h

theorem finv_eq (B : Bis) (x : X) (hx : B.dom x) : finv B (B.f x) = x :=
  B.f_inj _ _ (finv_spec B _ ⟨x, hx, rfl⟩).1 hx (finv_spec B _ ⟨x, hx, rfl⟩).2

noncomputable def binvB (B : Bis) : Bis where
  n := B.n
  dom := fun y => ∃ x, B.dom x ∧ B.f x = y
  f := finv B
  tw := fun y => ∃ x, B.tw x ∧ B.f x = y
  dom_loc := fun y y' h => ⟨fun hy => image_loc B y y' h hy, fun hy => image_loc B y' y (fun i hi => (h i hi).symm) hy⟩
  f_tail := fun y i hi => by
    by_cases h : ∃ x, B.dom x ∧ B.f x = y
    · have hs := finv_spec B y h
      rw [← B.f_tail (finv B y) i hi, hs.2]
    · unfold finv; rw [dif_neg h]
  f_loc := fun y y' h i hi => by
    by_cases hy : ∃ x, B.dom x ∧ B.f x = y
    · have hy' := image_loc B y y' h hy
      have s1 := finv_spec B y hy
      have s2 := finv_spec B y' hy'
      -- splice the preimage of y with the tail of y'
      let x'' := splice B.n (finv B y) y'
      have hd : B.dom x'' := (B.dom_loc _ _ (agree_splice B.n _ y')).mpr s1.1
      have hf : B.f x'' = y' := by
        funext j
        by_cases hj : j < B.n
        · rw [B.f_loc _ _ (agree_splice B.n _ y') j hj, s1.2]; exact h j hj
        · rw [B.f_tail _ j (by omega)]
          show splice B.n (finv B y) y' j = y' j
          rw [splice_tail _ _ _ _ (by omega)]
      have : x'' = finv B y' := B.f_inj _ _ hd s2.1 (hf.trans s2.2.symm)
      rw [← this]; exact (agree_splice B.n _ y' i hi).symm
    · have hy' : ¬ ∃ x, B.dom x ∧ B.f x = y' := fun h' => hy (image_loc B y' y (fun j hj => (h j hj).symm) h')
      unfold finv; rw [dif_neg hy, dif_neg hy']; exact h i hi
  f_inj := fun y y' hy hy' he => by
    rw [← (finv_spec B y hy).2, ← (finv_spec B y' hy').2, he]
  tw_dom := fun y ⟨x, hx, hxy⟩ => by
    obtain ⟨hd, hz⟩ := B.tw_dom x hx
    exact ⟨⟨x, hd, hxy⟩, tz_of_teq (hxy ▸ B.teq x) hz⟩
  tw_fin := by
    obtain ⟨l, hl⟩ := B.tw_fin
    exact ⟨l.map B.f, fun y ⟨x, hx, hxy⟩ => hxy ▸ List.mem_map_of_mem (hl x hx)⟩

theorem bm_binv (B : Bis) (a : Arr) : bm (binvB B) a ↔ bm B (ainv a) := by
  constructor
  · rintro ⟨hd, hy, he⟩
    have s := finv_spec B a.x hd
    have hya : a.y = finv B a.x := hy
    refine ⟨?_, ?_, ?_⟩
    · show B.dom a.y; rw [hya]; exact s.1
    · show a.x = B.f a.y; rw [hya, s.2]
    show a.e = true ↔ B.tw a.y
    rw [he]
    constructor
    · rintro ⟨x, hx, hxa⟩
      have : x = a.y := by rw [hya]; exact B.f_inj _ _ (B.tw_dom x hx).1 s.1 (hxa.trans s.2.symm)
      rw [← this]; exact hx
    · intro h; exact ⟨a.y, h, by rw [hya]; exact s.2⟩
  · rintro ⟨hd, hx, he⟩
    change B.dom a.y at hd
    change a.x = B.f a.y at hx
    have hd' : ∃ x, B.dom x ∧ B.f x = a.x := ⟨a.y, hd, hx.symm⟩
    refine ⟨hd', ?_, ?_⟩
    · show a.y = finv B a.x
      rw [hx, finv_eq B _ hd]
    · show a.e = true ↔ ∃ x, B.tw x ∧ B.f x = a.x
      change a.e = true ↔ B.tw a.y at he
      rw [he]
      constructor
      · intro h; exact ⟨a.y, h, hx.symm⟩
      · rintro ⟨x, hx2, hxa⟩
        have : x = a.y := B.f_inj _ _ (B.tw_dom x hx2).1 hd (hxa.trans hx)
        rw [← this]; exact hx2

end D217.P3

namespace D217.P3

theorem agree_f (B C : Bis) (x x' : X) (h : agree (max B.n C.n) x x') : agree B.n (C.f x) (C.f x') := by
  intro i hi
  by_cases hc : i < C.n
  · exact C.f_loc x x' (agree_mono h (Nat.le_max_right _ _)) i hc
  · rw [C.f_tail x i (by omega), C.f_tail x' i (by omega)]; exact h i (by omega)

open Classical in
noncomputable def bmulB (B C : Bis) : Bis where
  n := max B.n C.n
  dom := fun x => C.dom x ∧ B.dom (C.f x)
  f := fun x => B.f (C.f x)
  tw := fun x => C.dom x ∧ B.dom (C.f x) ∧ (C.tw x ↔ ¬ B.tw (C.f x))
  dom_loc := fun x x' h => by
    rw [C.dom_loc x x' (agree_mono h (Nat.le_max_right _ _)), B.dom_loc _ _ (agree_f B C x x' h)]
  f_tail := fun x i hi => by rw [B.f_tail _ i (by omega), C.f_tail _ i (by omega)]
  f_loc := fun x x' h i hi => by
    by_cases hb : i < B.n
    · exact B.f_loc _ _ (agree_f B C x x' h) i hb
    · rw [B.f_tail _ i (by omega), B.f_tail _ i (by omega)]; exact agree_f B C x x' h |> fun _ => by
        by_cases hc : i < C.n
        · exact C.f_loc x x' (agree_mono h (Nat.le_max_right _ _)) i hc
        · rw [C.f_tail x i (by omega), C.f_tail x' i (by omega)]; exact h i hi
  f_inj := fun x x' hx hx' he => C.f_inj x x' hx.1 hx'.1 (B.f_inj _ _ hx.2 hx'.2 he)
  tw_dom := fun x ⟨hc, hb, hx⟩ => by
    refine ⟨⟨hc, hb⟩, ?_⟩
    by_cases ht : C.tw x
    · exact (C.tw_dom x ht).2
    · exact tz_of_teq (teq_symm (C.teq x)) (B.tw_dom _ (Classical.byContradiction (fun h => ht (hx.mpr h)))).2
  tw_fin := by
    obtain ⟨lC, hC⟩ := C.tw_fin
    obtain ⟨lB, hB⟩ := B.tw_fin
    refine ⟨lC ++ lB.map (finv C), fun x ⟨hc, hb, hx⟩ => ?_⟩
    by_cases ht : C.tw x
    · exact List.mem_append_left _ (hC x ht)
    · have hbt : B.tw (C.f x) := Classical.byContradiction (fun h => ht (hx.mpr h))
      apply List.mem_append_right
      rw [← finv_eq C x hc]
      exact List.mem_map_of_mem (hB _ hbt)

open Classical in
theorem bm_bmul (B C : Bis) (g : Arr) :
    bm (bmulB B C) g ↔ ∃ (a b : Arr) (h : a.x = b.y), bm B a ∧ bm C b ∧ amul a b h = g := by
  constructor
  · rintro ⟨⟨hc, hb⟩, hy, he⟩
    refine ⟨ofB B (C.f g.x), ofB C g.x, rfl, bm_ofB B _ hb, bm_ofB C _ hc, ?_⟩
    refine Arr.ext' (a := amul (ofB B (C.f g.x)) (ofB C g.x) rfl) (b := g) hy.symm rfl ?_
    show xor (decide (B.tw (C.f g.x))) (decide (C.tw g.x)) = g.e
    change g.e = true ↔ (C.dom g.x ∧ B.dom (C.f g.x) ∧ (C.tw g.x ↔ ¬ B.tw (C.f g.x))) at he
    by_cases h1 : B.tw (C.f g.x) <;> by_cases h2 : C.tw g.x
    · have : g.e ≠ true := fun e => by have := (he.mp e).2.2; exact (this.mp h2) h1
      simp [h1, h2]; cases hg : g.e; rfl; exact absurd hg this
    · have : g.e = true := he.mpr ⟨hc, hb, ⟨fun h => absurd h h2, fun h => absurd h1 h⟩⟩
      simp [h1, h2, this]
    · have : g.e = true := he.mpr ⟨hc, hb, ⟨fun _ => h1, fun _ => h2⟩⟩
      simp [h1, h2, this]
    · have : g.e ≠ true := fun e => by have := (he.mp e).2.2; exact h2 (this.mpr h1)
      simp [h1, h2]; cases hg : g.e; rfl; exact absurd hg this
  · rintro ⟨a, b, hab, ⟨ha1, ha2, ha3⟩, ⟨hb1, hb2, hb3⟩, rfl⟩
    have hbx : b.y = C.f b.x := hb2
    have hax : a.x = C.f b.x := hab.trans hbx
    refine ⟨⟨hb1, hax ▸ ha1⟩, ?_, ?_⟩
    · show a.y = B.f (C.f b.x); rw [ha2, hax]
    · show xor a.e b.e = true ↔ (C.dom b.x ∧ B.dom (C.f b.x) ∧ (C.tw b.x ↔ ¬ B.tw (C.f b.x)))
      rw [← hax]
      constructor
      · intro hx
        refine ⟨hb1, ha1, ?_⟩
        rw [← hb3, ← ha3]
        cases ha : a.e <;> cases hb : b.e <;> simp_all
      · rintro ⟨_, _, hiff⟩
        rw [← hb3, ← ha3] at hiff
        cases ha : a.e <;> cases hb : b.e <;> simp_all

end D217.P3

namespace D217.P3

theorem unitOn_mem (n : Nat) (D : X → Prop) (hD : ∀ x x', agree n x x' → (D x ↔ D x')) (g : Arr) :
    bm (unitOn n D hD) g ↔ D g.x ∧ g = aunit g.x := by
  constructor
  · rintro ⟨hd, hy, he⟩
    refine ⟨hd, Arr.ext' (a := g) (b := aunit g.x) hy rfl ?_⟩
    show g.e = false
    cases h : g.e; rfl; exact absurd (he.mp h) id
  · rintro ⟨hd, hg⟩
    rw [hg]; exact ⟨hd, rfl, by simp [aunit]; exact id⟩

theorem bm_bunit (g : Arr) : bm bunit g ↔ ∃ x, g = aunit x := by
  have := unitOn_mem 0 (fun _ => True) (fun _ _ _ => Iff.rfl) g
  constructor
  · intro h; exact ⟨g.x, (this.mp h).2⟩
  · rintro ⟨x, rfl⟩; exact this.mpr ⟨trivial, rfl⟩

theorem bm_bsrc (B : Bis) (g : Arr) : bm (bsrcB B) g ↔ ∃ a, bm B a ∧ g = aunit a.x := by
  rw [bsrcB, unitOn_mem]
  constructor
  · rintro ⟨hd, hg⟩; exact ⟨ofB B g.x, bm_ofB B _ hd, hg⟩
  · rintro ⟨a, ha, rfl⟩; exact ⟨ha.1, rfl⟩

theorem bm_brng (B : Bis) (g : Arr) : bm (brngB B) g ↔ ∃ a, bm B a ∧ g = aunit a.y := by
  rw [brngB, unitOn_mem]
  constructor
  · rintro ⟨⟨x, hx, hxg⟩, hg⟩
    refine ⟨ofB B x, bm_ofB B _ hx, ?_⟩
    rw [hg]; show aunit g.x = aunit (B.f x); rw [hxg]
  · rintro ⟨a, ha, rfl⟩; exact ⟨⟨a.x, ha.1, ha.2.1.symm⟩, rfl⟩

theorem bm_bcompl (W : Bis) (hW : ∀ g, bm W g → bm bunit g) (g : Arr) :
    bm (bcomplB W) g ↔ bm bunit g ∧ ¬ bm W g := by
  rw [bcomplB, unitOn_mem, bm_bunit]
  constructor
  · rintro ⟨hn, hg⟩; exact ⟨⟨g.x, hg⟩, fun h => hn h.1⟩
  · rintro ⟨⟨x, rfl⟩, hn⟩
    refine ⟨fun hd => hn ?_, rfl⟩
    have hu := hW _ (bm_ofB W x hd)
    obtain ⟨z, hz⟩ := (bm_bunit _).mp hu
    have hx : z = x := (congrArg Arr.x hz).symm
    subst hx
    rw [← hz]; exact bm_ofB W _ hd

theorem bm_src_inj (B : Bis) (a b : Arr) (ha : bm B a) (hb : bm B b) (h : a.x = b.x) : a = b := by
  rw [bm_eq B a ha, bm_eq B b hb, h]

theorem bm_rng_inj (B : Bis) (a b : Arr) (ha : bm B a) (hb : bm B b) (h : a.y = b.y) : a = b := by
  apply bm_src_inj B a b ha hb
  exact B.f_inj _ _ ha.1 hb.1 (ha.2.1.symm.trans (h.trans hb.2.1))

/-- cover: a bisection through any arrow -/
noncomputable def coverB (g : Arr) : Bis where
  n := Classical.choose g.hR
  dom := fun z => agree (Classical.choose g.hR) z g.x
  f := fun z => splice (Classical.choose g.hR) g.y z
  tw := fun z => g.e = true ∧ z = g.x
  dom_loc := fun z z' h => ⟨fun hz i hi => (h i hi).symm.trans (hz i hi), fun hz i hi => (h i hi).trans (hz i hi)⟩
  f_tail := fun z i hi => splice_tail _ _ _ _ hi
  f_loc := fun z z' _ i hi => by simp [splice, hi]
  f_inj := fun z z' hz hz' he => by
    funext i
    by_cases hi : i < Classical.choose g.hR
    · exact (hz i hi).trans (hz' i hi).symm
    · have := congrFun he i
      rwa [splice_tail _ _ _ _ (by omega), splice_tail _ _ _ _ (by omega)] at this
  tw_dom := fun z ⟨he, hz⟩ => ⟨by rw [hz]; exact fun _ _ => rfl, by rw [hz]; exact g.he he⟩
  tw_fin := ⟨[g.x], fun z ⟨_, hz⟩ => by rw [hz]; exact List.mem_singleton.mpr rfl⟩

theorem bm_cover (g : Arr) : bm (coverB g) g := by
  refine ⟨fun _ _ => rfl, ?_, ⟨fun h => ⟨h, rfl⟩, fun h => h.1⟩⟩
  funext i
  show g.y i = splice _ g.y g.x i
  by_cases hi : i < Classical.choose g.hR
  · simp [splice, hi]
  · rw [splice_tail _ _ _ _ (by omega)]
    exact Classical.choose_spec g.hR i (by omega)

end D217.P3

namespace D217.P3

open Classical in
noncomputable def dIdx (x y : X) : Nat := if h : ∃ i, x i ≠ y i then Classical.choose h else 0

theorem dIdx_spec (x y : X) (h : x ≠ y) : x (dIdx x y) ≠ y (dIdx x y) := by
  have hex : ∃ i, x i ≠ y i := Classical.byContradiction (fun hn => h (funext (fun i =>
    Classical.byContradiction (fun hi => hn ⟨i, hi⟩))))
  unfold dIdx; rw [dif_pos hex]; exact Classical.choose_spec hex

def lmax (f : X → Nat) : List X → Nat
  | [] => 0
  | a :: l => max (f a) (lmax f l)

theorem le_lmax (f : X → Nat) : ∀ (l : List X) (a : X), a ∈ l → f a ≤ lmax f l
  | [], a, h => absurd h List.not_mem_nil
  | b :: l, a, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (le_lmax f l a h) (Nat.le_max_right _ _)

theorem f_agree_val (B : Bis) (x x' : X) (N : Nat) (hN : B.n ≤ N) (h : agree N x x') (i : Nat) (hi : i < N) :
    B.f x i = (if i < B.n then B.f x' i else x i) := by
  by_cases hb : i < B.n
  · rw [if_pos hb]; exact B.f_loc x x' (agree_mono h hN) i hb
  · rw [if_neg hb, B.f_tail x i (by omega)]

noncomputable def interB (B1 B2 : Bis) (g : Arr) : Bis :=
  let l1 := Classical.choose B1.tw_fin
  let l2 := Classical.choose B2.tw_fin
  let N := max (max B1.n B2.n) (lmax (fun z => dIdx z g.x + 1) (l1 ++ l2))
  { n := N
    dom := fun z => agree N z g.x
    f := B1.f
    tw := fun z => agree N z g.x ∧ B1.tw z
    dom_loc := fun z z' h => ⟨fun hz i hi => (h i hi).symm.trans (hz i hi), fun hz i hi => (h i hi).trans (hz i hi)⟩
    f_tail := fun z i hi => B1.f_tail z i (by omega)
    f_loc := fun z z' h i hi => by
      by_cases hb : i < B1.n
      · exact B1.f_loc z z' (agree_mono h (by omega)) i hb
      · rw [B1.f_tail z i (by omega), B1.f_tail z' i (by omega)]; exact h i hi
    f_inj := fun z z' hz hz' he => by
      apply Classical.byContradiction; intro hne
      exact hne (by
        funext i
        by_cases hb : i < N
        · exact (hz i hb).trans (hz' i hb).symm
        · have := congrFun he i
          rwa [B1.f_tail z i (by omega), B1.f_tail z' i (by omega)] at this)
    tw_dom := fun z ⟨hz, ht⟩ => ⟨hz, (B1.tw_dom z ht).2⟩
    tw_fin := ⟨l1, fun z ⟨_, ht⟩ => Classical.choose_spec B1.tw_fin z ht⟩ }

theorem inter_spec (B1 B2 : Bis) (g : Arr) (h1 : bm B1 g) (h2 : bm B2 g) :
    bm (interB B1 B2 g) g ∧ ∀ a, bm (interB B1 B2 g) a → bm B1 a ∧ bm B2 a := by
  let l1 := Classical.choose B1.tw_fin
  let l2 := Classical.choose B2.tw_fin
  have hl1 := Classical.choose_spec B1.tw_fin
  have hl2 := Classical.choose_spec B2.tw_fin
  let N := max (max B1.n B2.n) (lmax (fun z => dIdx z g.x + 1) (l1 ++ l2))
  have hN1 : B1.n ≤ N := by omega
  have hN2 : B2.n ≤ N := by omega
  have hNl : ∀ z, z ∈ l1 ++ l2 → dIdx z g.x + 1 ≤ N := fun z hz =>
    Nat.le_trans (le_lmax (fun z => dIdx z g.x + 1) _ z hz) (Nat.le_max_right _ _)
  -- twists agree on the cylinder
  have htw : ∀ z, agree N z g.x → (B1.tw z ↔ B2.tw z) := by
    intro z hz
    by_cases hzg : z = g.x
    · rw [hzg, ← h1.2.2, ← h2.2.2]
    · have hd := dIdx_spec z g.x hzg
      constructor
      · intro ht; exact absurd (hz _ (by have := hNl z (List.mem_append_left _ (hl1 z ht)); omega)) hd
      · intro ht; exact absurd (hz _ (by have := hNl z (List.mem_append_right _ (hl2 z ht)); omega)) hd
  have hf : ∀ z, agree N z g.x → B1.f z = B2.f z := by
    intro z hz
    funext i
    by_cases hi : i < N
    · rw [f_agree_val B1 z g.x N hN1 hz i hi, f_agree_val B2 z g.x N hN2 hz i hi]
      have e : B1.f g.x = B2.f g.x := h1.2.1.symm.trans h2.2.1
      by_cases ha : i < B1.n <;> by_cases hb : i < B2.n
      · rw [if_pos ha, if_pos hb, e]
      · rw [if_pos ha, if_neg hb, e, B2.f_tail g.x i (by omega)]; exact (hz i hi).symm
      · rw [if_neg ha, if_pos hb, ← e, B1.f_tail g.x i (by omega)]; exact hz i hi
      · rw [if_neg ha, if_neg hb]
    · rw [B1.f_tail z i (by omega), B2.f_tail z i (by omega)]
  refine ⟨⟨fun _ _ => rfl, h1.2.1, ⟨fun e => ⟨fun _ _ => rfl, h1.2.2.mp e⟩, fun ⟨_, t⟩ => h1.2.2.mpr t⟩⟩, fun a ⟨ha1, ha2, ha3⟩ => ?_⟩
  have hd1 : B1.dom a.x := (B1.dom_loc _ _ (agree_mono ha1 hN1)).mpr h1.1
  have hd2 : B2.dom a.x := (B2.dom_loc _ _ (agree_mono ha1 hN2)).mpr h2.1
  have he1 : a.e = true ↔ B1.tw a.x := ⟨fun e => (ha3.mp e).2, fun t => ha3.mpr ⟨ha1, t⟩⟩
  refine ⟨⟨hd1, ha2, he1⟩, ⟨hd2, ha2.trans (hf a.x ha1), he1.trans (htw a.x ha1)⟩⟩

theorem unit_haus (x y : X) (h : x ≠ y) : ∃ W1 W2 : Bis, (∀ g, bm W1 g → bm bunit g) ∧ (∀ g, bm W2 g → bm bunit g) ∧
    bm W1 (aunit x) ∧ bm W2 (aunit y) ∧ (∀ g, ¬ (bm W1 g ∧ bm W2 g)) := by
  let d := dIdx x y
  have hd := dIdx_spec x y h
  let mk : X → Bis := fun z => unitOn (d + 1) (fun w => agree (d + 1) w z)
    (fun w w' hw => ⟨fun h i hi => (hw i hi).symm.trans (h i hi), fun h i hi => (hw i hi).trans (h i hi)⟩)
  refine ⟨mk x, mk y, fun g hg => (bm_bunit g).mpr ⟨g.x, ((unitOn_mem _ _ _ g).mp hg).2⟩,
    fun g hg => (bm_bunit g).mpr ⟨g.x, ((unitOn_mem _ _ _ g).mp hg).2⟩,
    (unitOn_mem _ _ _ _).mpr ⟨fun _ _ => rfl, rfl⟩, (unitOn_mem _ _ _ _).mpr ⟨fun _ _ => rfl, rfl⟩, ?_⟩
  rintro g ⟨h1, h2⟩
  have a1 := ((unitOn_mem _ _ _ g).mp h1).1
  have a2 := ((unitOn_mem _ _ _ g).mp h2).1
  exact hd ((a1 d (by omega)).symm.trans (a2 d (by omega)))

end D217.P3

namespace D217.P3

def setBit (p : X) (n : Nat) (b : Bool) : X := fun i => if i = n then b else p i

section
variable (cyl : X → Nat)

def badC (n : Nat) (p : X) : Prop :=
  ¬ ∃ xs : List X, ∀ y, agree n y p → ∃ x, x ∈ xs ∧ agree (cyl x) y x

theorem badC_split (n : Nat) (p : X) (h : badC cyl n p) :
    badC cyl (n + 1) (setBit p n false) ∨ badC cyl (n + 1) (setBit p n true) := by
  apply Classical.byContradiction
  intro hn
  have h0 : ¬ badC cyl (n + 1) (setBit p n false) := fun hb => hn (Or.inl hb)
  have h1 : ¬ badC cyl (n + 1) (setBit p n true) := fun hb => hn (Or.inr hb)
  unfold badC at h0 h1
  rw [Classical.not_not] at h0 h1
  obtain ⟨xs0, hx0⟩ := h0
  obtain ⟨xs1, hx1⟩ := h1
  apply h
  refine ⟨xs0 ++ xs1, fun y hy => ?_⟩
  cases hb : y n with
  | false =>
    obtain ⟨x, hx, hc⟩ := hx0 y (fun i hi => by
      unfold setBit
      by_cases e : i = n
      · subst e; rw [if_pos rfl, hb]
      · rw [if_neg e]; exact hy i (by omega))
    exact ⟨x, List.mem_append_left _ hx, hc⟩
  | true =>
    obtain ⟨x, hx, hc⟩ := hx1 y (fun i hi => by
      unfold setBit
      by_cases e : i = n
      · subst e; rw [if_pos rfl, hb]
      · rw [if_neg e]; exact hy i (by omega))
    exact ⟨x, List.mem_append_right _ hx, hc⟩

open Classical in
noncomputable def kseq : Nat → X
  | 0 => fun _ => false
  | n + 1 => if badC cyl (n + 1) (setBit (kseq n) n false) then setBit (kseq n) n false else setBit (kseq n) n true

open Classical in
theorem kseq_bad (h0 : badC cyl 0 (fun _ => false)) : ∀ n, badC cyl n (kseq cyl n) := by
  intro n
  induction n with
  | zero => exact h0
  | succ n ih =>
    show badC cyl (n + 1) (if badC cyl (n + 1) (setBit (kseq cyl n) n false) then _ else _)
    by_cases hb : badC cyl (n + 1) (setBit (kseq cyl n) n false)
    · rw [if_pos hb]; exact hb
    · rw [if_neg hb]
      rcases badC_split cyl n _ ih with h | h
      · exact absurd h hb
      · exact h

open Classical in
theorem kseq_coh : ∀ n m, n ≤ m → agree n (kseq cyl m) (kseq cyl n) := by
  intro n m hnm
  induction m with
  | zero => have : n = 0 := by omega
            subst this; intro i hi; exact absurd hi (Nat.not_lt_zero _)
  | succ m ih =>
    by_cases e : n = m + 1
    · subst e; intro i _; rfl
    · have ih' := ih (by omega)
      intro i hi
      show (if badC cyl (m + 1) (setBit (kseq cyl m) m false) then setBit (kseq cyl m) m false else setBit (kseq cyl m) m true) i = _
      have : ∀ b, setBit (kseq cyl m) m b i = kseq cyl m i := fun b => by
        unfold setBit; rw [if_neg (by omega)]
      split <;> rw [this] <;> exact ih' i hi

theorem compact_cantor (h0 : badC cyl 0 (fun _ => false)) : False := by
  let z : X := fun i => kseq cyl (i + 1) i
  have hz : ∀ n, agree n z (kseq cyl n) := by
    intro n i hi
    exact (kseq_coh cyl (i + 1) n (by omega) i (by omega)).symm
  apply kseq_bad cyl h0 (cyl z)
  refine ⟨[z], fun y hy => ⟨z, List.mem_singleton.mpr rfl, fun i hi => (hy i hi).trans (hz (cyl z) i hi).symm⟩⟩

end

theorem unit_cpt (F : X → Bis) (hF : ∀ x, (∀ g, bm (F x) g → bm bunit g) ∧ bm (F x) (aunit x)) :
    ∃ xs : List X, ∀ y : X, ∃ x, x ∈ xs ∧ bm (F x) (aunit y) := by
  have key : ∀ x y, agree (F x).n y x → bm (F x) (aunit y) := by
    intro x y hy
    have hd : (F x).dom y := ((F x).dom_loc _ _ hy).mpr (hF x).2.1
    have hu := (hF x).1 _ (bm_ofB (F x) y hd)
    obtain ⟨z, hz⟩ := (bm_bunit _).mp hu
    have hzy : z = y := (congrArg Arr.x hz).symm
    subst hzy
    rw [← hz]; exact bm_ofB (F x) _ hd
  apply Classical.byContradiction
  intro hn
  apply compact_cantor (fun x => (F x).n)
  rintro ⟨xs, hxs⟩
  apply hn
  refine ⟨xs, fun y => ?_⟩
  obtain ⟨x, hx, hc⟩ := hxs y (fun i hi => absurd hi (Nat.not_lt_zero _))
  exact ⟨x, hx, key x y hc⟩

end D217.P3

namespace D217.P3

noncomputable def G3 : AmpleGroupoid where
  G := Arr
  U := X
  src := Arr.x
  rng := Arr.y
  unit := aunit
  mul := amul
  inv := ainv
  src_unit := fun _ => rfl
  rng_unit := fun _ => rfl
  src_mul := fun _ _ _ => rfl
  rng_mul := fun _ _ _ => rfl
  mul_assoc := fun a b c _ _ => Arr.ext' rfl rfl (by simp [amul, Bool.xor_assoc])
  unit_mul := fun a _ => Arr.ext' rfl rfl (by simp [amul, aunit])
  mul_unit := fun a _ => Arr.ext' rfl rfl (by simp [amul, aunit])
  src_inv := fun _ => rfl
  rng_inv := fun _ => rfl
  inv_mul := fun a => Arr.ext' rfl rfl (by simp [amul, ainv, aunit])
  mul_inv := fun a => Arr.ext' rfl rfl (by simp [amul, ainv, aunit])
  Bisect := Bis
  bmem := bm
  bisect_src_inj := bm_src_inj
  bisect_rng_inj := bm_rng_inj
  bempty := bempty
  bmem_empty := fun g h => h.1
  bunit := bunit
  bmem_bunit := bm_bunit
  bmul := bmulB
  bmem_bmul := bm_bmul
  binv := binvB
  bmem_binv := bm_binv
  bsrc := bsrcB
  bmem_bsrc := bm_bsrc
  brng := brngB
  bmem_brng := bm_brng
  bcompl_unit := fun W _ => bcomplB W
  bmem_bcompl_unit := fun W hW g => bm_bcompl W hW g
  bisect_inter := fun B1 B2 g h1 h2 => ⟨interB B1 B2 g, (inter_spec B1 B2 g h1 h2).1, (inter_spec B1 B2 g h1 h2).2⟩
  bisect_cover := fun g => ⟨coverB g, bm_cover g⟩
  unit_hausdorff := unit_haus
  unit_compact := unit_cpt

end D217.P3

namespace D217.P3

def z0 : X := fun _ => false
def ones : X := fun _ => true

theorem tz_z0 : Tz z0 := ⟨0, fun _ _ => rfl⟩

theorem not_tz_splice (N : Nat) (x : X) : ¬ Tz (splice N x ones) := by
  rintro ⟨M, hM⟩
  have := hM (max M N) (Nat.le_max_left _ _)
  rw [splice_tail N x ones _ (Nat.le_max_right _ _)] at this
  exact Bool.noConfusion this

theorem splice_ne_z0 (N : Nat) (x : X) : splice N x ones ≠ z0 := by
  intro h; apply not_tz_splice N x; rw [h]; exact tz_z0

/-- a locally-identity point of a bisection: units nearby (eventually-one tails) are in it -/
theorem loc_unit (B : Bis) (z : X) (hd : B.dom z) (hf : B.f z = z) (N : Nat) (hN : B.n ≤ N) :
    bm B (aunit (splice N z ones)) := by
  have hag : agree B.n (splice N z ones) z := agree_mono (agree_splice N z ones) hN
  refine ⟨(B.dom_loc _ _ hag).mpr hd, ?_, ?_⟩
  · show splice N z ones = B.f (splice N z ones)
    funext i
    by_cases hi : i < B.n
    · rw [B.f_loc _ z hag i hi, hf]; exact hag i hi
    · rw [B.f_tail _ i (by omega)]
  · show false = true ↔ B.tw (splice N z ones)
    constructor
    · intro h; exact Bool.noConfusion h
    · intro h; exact absurd (B.tw_dom _ h).2 (not_tz_splice N z)

def Dtw : Bis where
  n := 0
  dom := fun _ => True
  f := id
  tw := fun z => z = z0
  dom_loc := fun _ _ _ => Iff.rfl
  f_tail := fun _ _ _ => rfl
  f_loc := fun _ _ _ _ hi => absurd hi (Nat.not_lt_zero _)
  f_inj := fun _ _ _ _ h => h
  tw_dom := fun z h => ⟨trivial, h ▸ tz_z0⟩
  tw_fin := ⟨[z0], fun z h => by rw [h]; exact List.mem_cons_self⟩

def tau : Arr := ⟨z0, z0, true, teq_refl z0, fun _ => tz_z0⟩

noncomputable def fS : SteinbergElem G3 := Quot.mk _ [((1 : Rat), Dtw), ((-1 : Rat), bunit)]

theorem fS_eval (g : Arr) : sEval G3 fS g =
    (open Classical in (if bm Dtw g then (1 : Rat) else 0) + ((if bm bunit g then (-1 : Rat) else 0) + 0)) := rfl

theorem fS_zero (g : Arr) (hx : g.x ≠ z0) : sEval G3 fS g = 0 := by
  rw [fS_eval]
  have hiff : bm Dtw g ↔ bm bunit g := by
    show (True ∧ g.y = g.x ∧ (g.e = true ↔ g.x = z0)) ↔ (True ∧ g.y = g.x ∧ (g.e = true ↔ False))
    simp only [hx]
  by_cases hb : bm bunit g
  · rw [if_pos (hiff.mpr hb), if_pos hb, Rat.add_zero]; exact Rat.add_neg_cancel 1
  · rw [if_neg (fun h => hb (hiff.mp h)), if_neg hb, Rat.add_zero, Rat.add_zero]

theorem fS_tau : sEval G3 fS tau = 1 := by
  rw [fS_eval]
  have h1 : bm Dtw tau := ⟨trivial, rfl, Iff.intro (fun _ => rfl) (fun _ => rfl)⟩
  have h2 : ¬ bm bunit tau := fun h => by
    have := h.2.2.mp rfl; exact this
  rw [if_pos h1, if_neg h2, Rat.add_zero, Rat.add_zero]

theorem fS_sing : IsSingular G3 fS := by
  intro B hB g hg
  let w := splice B.n z0 ones
  have hd : B.dom w := (B.dom_loc _ _ (agree_splice B.n z0 ones)).mpr ?_
  · have hw := hB (ofB B w) (bm_ofB B w hd)
    exact hw (fS_zero _ (splice_ne_z0 B.n z0))
  · by_cases hx : g.x = z0
    · rw [← hx]; exact hg.1
    · exact absurd (fS_zero g hx) (hB g hg)

theorem fS_ne : fS ≠ sZero G3 := by
  intro h
  have := fS_tau
  rw [h] at this
  exact absurd this (by decide)

theorem fS_lrv : ¬ LeftRegVanishes G3 z0 fS := by
  intro h
  have e := h tau (aunit z0) rfl rfl
  have ht : G3.mul tau (G3.inv (aunit z0)) rfl = tau := Arr.ext' rfl rfl rfl
  rw [ht, fS_tau] at e
  exact absurd e (by decide)

theorem G3_not_haus : ¬ IsHausdorff G3 := by
  intro hH
  have hne : tau ≠ aunit z0 := fun h => Bool.noConfusion (congrArg Arr.e h)
  obtain ⟨B1, B2, h1, h2, hdis⟩ := hH tau (aunit z0) hne
  have h1' : bm B1 tau := h1
  have h2' : bm B2 (aunit z0) := h2
  exact hdis (aunit (splice (max B1.n B2.n) z0 ones))
    ⟨loc_unit B1 z0 h1'.1 h1'.2.1.symm _ (Nat.le_max_left _ _),
     loc_unit B2 z0 h2'.1 h2'.2.1.symm _ (Nat.le_max_right _ _)⟩

theorem unit_mem_nbhd (W : Bis) (hW : IsUnitBisect G3 W) (x : X) (hx : bm W (aunit x)) (y : X) :
    bm W (aunit (splice W.n x y)) := by
  have hd : W.dom (splice W.n x y) := (W.dom_loc _ _ (agree_splice W.n x y)).mpr hx.1
  have hm := bm_ofB W _ hd
  obtain ⟨z, hz⟩ := (bm_bunit _).mp (hW _ hm)
  have hzx : z = splice W.n x y := (congrArg Arr.x hz).symm
  rw [hzx] at hz
  rw [← hz]; exact hm

theorem G3_min : IsMinimal G3 := by
  intro W hW ⟨x, hx⟩ y
  refine ⟨⟨y, splice W.n x y, false, ?_, fun h => Bool.noConfusion h⟩, rfl, unit_mem_nbhd W hW x hx y⟩
  exact ⟨W.n, fun i hi => (splice_tail W.n x y i hi).symm⟩

theorem G3_tp : IsTopologicallyPrincipal G3 := by
  intro W hW ⟨x, hx⟩
  refine ⟨splice W.n x ones, unit_mem_nbhd W hW x hx ones, ?_⟩
  intro g hs hr
  have hs' : g.x = splice W.n x ones := hs
  have hr' : g.y = splice W.n x ones := hr
  refine Arr.ext' (a := g) (b := aunit _) hr' hs' ?_
  show g.e = false
  cases he : g.e
  · rfl
  · exact absurd (hs' ▸ g.he he) (not_tz_splice W.n x)

theorem part3 : ∃ G : AmpleGroupoid,
  (∃ _ : G.U, True) ∧ IsMinimal G ∧ IsTopologicallyPrincipal G ∧ ¬ IsHausdorff G ∧ ¬ IsSimpleSteinberg G ∧
  ∃ f : SteinbergElem G, IsSingular G f ∧ f ≠ sZero G ∧ (∃ x0 : G.U, ¬ LeftRegVanishes G x0 f) ∧
    (∀ x : G.U, TrivialIsotropy G x → (∀ g, IsSingular G g → LeftRegVanishes G x g) ∧ ¬ LeftRegVanishes G x (sOne G)) := by
  refine ⟨G3, ⟨z0, trivial⟩, G3_min, G3_tp, G3_not_haus, ?_, fS, fS_sing, fS_ne, ⟨z0, fS_lrv⟩, ?_⟩
  · intro hS
    exact fS_ne (D217.simple_no_sing G3 ⟨z0, trivial⟩ hS fS fS_sing)
  · intro x hx
    exact ⟨fun g hg => D217.lrv_triv G3 x hx g hg, D217.lrv_one G3 x⟩

end D217.P3

end OMA.S_mo_106441

open OMA.S_mo_106441 in
theorem OMA.solution : type_of% @OMA.S_mo_106441.main :=
  ⟨D217.part1, D217.part2, D217.P3.part3⟩
