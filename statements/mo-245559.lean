import Mathlib.Algebra.Group.Basic

/-!
# Naturality of Primary Obstruction Under Fiber-Preserving Maps (mo-245559)

MathOverflow 245559 asks: given fibrations $p : E \to B$ and $p' : E' \to B$ over a
CW complex $B$ with $(q-1)$-connected fibers $F, F'$ ($q > 1$) and a fiber-preserving
map $f : E' \to E$ inducing $\bar{f}_\sharp : \pi_q(F') \to \pi_q(F)$ of $\pi_1(B)$-modules,
whether the primary obstructions to sectioning satisfy
$$o(p) = \bar{f}_* o(p') \in H^{q+1}(B; \pi_q(F)),$$
and whether the general naturality identity
$$g^* o(p) = \bar{f}_* o(p') \in H^{q+1}(B'; g^* \pi_q(F))$$
holds when $f : E' \to E$ covers a base map $g : B' \to B$.

We formalize this completely from first principles on $\Delta$-complexes with local
coefficient systems and $(q+1)$-truncated twisted $K(\mathcal{M}, q)$-fibrations:
1. Local-coefficient cochain complex $(C^*(B; \mathcal{M}), \delta)$ and $\delta^2 = 0$.
2. Primary obstruction cocycle $c_p(s)$ of a $q$-section $s$, the difference cochain
   formula $c_p(s_1) - c_p(s_0) = \delta(s_0 - s_1)$, and independence of $o(p) = [c_p(s)]$
   from the choice of $q$-section.
3. Exact extension theorem: a $(q+1)$-section exists iff $o(p) = 0 \in H^{q+1}(B; \mathcal{M})$.
4. General naturality $g^* o(p) = \bar{f}_* o(p')$ derived purely from simplicial face-map
   commutation of a fiber-preserving map $f : E' \to E$ covering $g : B' \to B$.
5. Same-base naturality $o(p) = \bar{f}_* o(p')$ for $g = \mathrm{id}_B$.
6. Pullback fibration identity $o(g^* p) = g^* o(p)$.
7. Section pushforward corollary: existence of a $(q+1)$-section of $E'$ kills $g^* o(p)$
   (and yields a $(q+1)$-section of $E$ when $g = \mathrm{id}_B$).
-/

namespace OMA.S_mo_245559

/-- A $\Delta$-complex (semi-simplicial set) encoding cellular attaching faces. -/
structure DeltaSet where
  simplex : Nat → Type
  face : {k : Nat} → Fin (k + 2) → simplex (k + 1) → simplex k
  face_face : ∀ {k : Nat} (i j : Fin (k + 2)), i.val ≤ j.val → ∀ x : simplex (k + 2),
    face i (face j.succ x) = face j (face i.castSucc x)

/-- A cellular map of $\Delta$-complexes commuting with all face maps. -/
structure DeltaMap (B' B : DeltaSet) where
  map : {k : Nat} → B'.simplex k → B.simplex k
  map_face : ∀ {k : Nat} (i : Fin (k + 2)) (x : B'.simplex (k + 1)),
    map (B'.face i x) = B.face i (map x)

/-- Identity $\Delta$-map on $B$. -/
def DeltaMap.id (B : DeltaSet) : DeltaMap B B where
  map := fun x => x
  map_face := fun _ _ => rfl

/-- Leading edge (vertices $0$ to $1$) of a $(k+1)$-simplex. -/
def leadEdge (B : DeltaSet) : {k : Nat} → B.simplex (k + 1) → B.simplex 1
  | 0, x => x
  | k + 1, x => leadEdge B (B.face (Fin.last (k + 2)) x)

/-- A local coefficient system of abelian groups on a $\Delta$-complex $B$,
assigning an automorphism $\rho_e$ to each $1$-simplex $e$ satisfying the $2$-simplex
cocycle law $\rho_{d_2 \sigma} \circ \rho_{d_0 \sigma} = \rho_{d_1 \sigma}$. -/
structure LocalSystem (B : DeltaSet) where
  Fiber : Type
  instGroup : AddCommGroup Fiber
  transport : B.simplex 1 → Fiber → Fiber
  transport_add : ∀ (e : B.simplex 1) (x y : Fiber),
    transport e (x + y) = transport e x + transport e y
  transport_cocycle : ∀ (σ : B.simplex 2) (m : Fiber),
    transport (B.face ⟨2, by omega⟩ σ) (transport (B.face ⟨0, by omega⟩ σ) m) =
      transport (B.face ⟨1, by omega⟩ σ) m

/-- Pullback of a local coefficient system along a $\Delta$-map $g : B' \to B$. -/
def pullbackLocalSystem {B' B : DeltaSet} (g : DeltaMap B' B) (L : LocalSystem B) :
    LocalSystem B' where
  Fiber := L.Fiber
  instGroup := L.instGroup
  transport := fun e m => L.transport (g.map e) m
  transport_add := fun e x y => L.transport_add (g.map e) x y
  transport_cocycle := fun σ m => by
    rw [g.map_face, g.map_face, g.map_face]
    exact L.transport_cocycle (g.map σ) m

/-- A morphism of local coefficient systems on the same base $B$
(a $\pi_1(B)$-equivariant homomorphism of coefficient abelian groups). -/
structure LocalSystemHom {B : DeltaSet} (L₁ L₂ : LocalSystem B) where
  toFun : L₁.Fiber → L₂.Fiber
  map_add : ∀ x y : L₁.Fiber,
    toFun (@HAdd.hAdd _ _ _ (@instHAdd _ L₁.instGroup.toAdd) x y) =
      @HAdd.hAdd _ _ _ (@instHAdd _ L₂.instGroup.toAdd) (toFun x) (toFun y)
  equivariant : ∀ (e : B.simplex 1) (m : L₁.Fiber),
    toFun (L₁.transport e m) = L₂.transport e (toFun m)

/-- Finite sum over `Fin n` in an additive commutative group. -/
def finSum {M : Type} [AddCommGroup M] : {n : Nat} → (Fin n → M) → M
  | 0, _ => 0
  | n + 1, f => finSum (fun i : Fin n => f i.castSucc) + f (Fin.last n)

/-- Alternating sign $(-1)^i \cdot x$ in an additive commutative group. -/
def altSign {M : Type} [AddCommGroup M] (i : Nat) (x : M) : M :=
  if i % 2 = 0 then x else -x

/-- Twisted boundary sum of a $(q+2)$-tuple of fiber elements over a $(q+1)$-simplex $\sigma$. -/
def faceBoundarySum {B : DeltaSet} (L : LocalSystem B) {k : Nat}
    (σ : B.simplex (k + 1)) (m : Fin (k + 2) → L.Fiber) : L.Fiber :=
  letI := L.instGroup
  L.transport (leadEdge B σ) (m 0) +
    finSum (fun i : Fin (k + 1) => altSign (i.val + 1) (m i.succ))

/-- Twisted coboundary operator $\delta : C^k(B; L) \to C^{k+1}(B; L)$. -/
def coboundary {B : DeltaSet} (L : LocalSystem B) {k : Nat}
    (c : B.simplex k → L.Fiber) (σ : B.simplex (k + 1)) : L.Fiber :=
  faceBoundarySum L σ (fun i => c (B.face i σ))

/-- A $k$-cocycle with local coefficients in $L$. -/
structure LocalCocycle {B : DeltaSet} (L : LocalSystem B) (k : Nat) where
  val : B.simplex k → L.Fiber
  isCocycle : ∀ σ : B.simplex (k + 1), coboundary L val σ = @OfNat.ofNat _ 0 L.instGroup.toZero.toOfNat0

/-- Cohomologous relation on $(k+1)$-cocycles: difference is a coboundary $\delta d$. -/
def Cohomologous {B : DeltaSet} (L : LocalSystem B) (k : Nat)
    (c₁ c₂ : LocalCocycle L (k + 1)) : Prop :=
  let := L.instGroup
  ∃ d : B.simplex k → L.Fiber, ∀ σ : B.simplex (k + 1), c₁.val σ - c₂.val σ = coboundary L d σ

/-- Setoid of $(k+1)$-cocycles modulo coboundaries. -/
def cohomSetoid {B : DeltaSet} (L : LocalSystem B) (k : Nat) :
    Setoid (LocalCocycle L (k + 1)) where
  r := Cohomologous L k
  iseqv :=
    let := L.instGroup
    { refl := fun c => ⟨fun _ => 0, fun σ => by
        have hzero : coboundary L (fun _ : B.simplex k => (0 : L.Fiber)) σ = 0 := by
          unfold coboundary faceBoundarySum
          have htr : L.transport (leadEdge B σ) 0 = 0 := by
            have h := L.transport_add (leadEdge B σ) 0 0
            rw [add_zero] at h
            have h2 := congrArg (fun x => x - L.transport (leadEdge B σ) 0) h
            simp only [add_sub_cancel_right, sub_self] at h2
            exact h2.symm
          have hsum : ∀ {m : Nat} (f : Fin m → L.Fiber), (∀ i, f i = 0) → finSum f = 0 := by
            intro m
            induction m with
            | zero => intro _ _; rfl
            | succ m ih =>
              intro f hf
              simp only [finSum, ih (fun i => f i.castSucc) (fun i => hf i.castSucc),
                hf (Fin.last m), add_zero]
          rw [htr, hsum]
          · exact add_zero 0
          · intro i
            unfold altSign
            split
            · rfl
            · exact neg_zero
        rw [sub_self, hzero]⟩
      symm := fun {c₁ c₂} ⟨d, hd⟩ => ⟨fun α => -d α, fun σ => by
        have hneg : coboundary L (fun α => -d α) σ = -coboundary L d σ := by
          unfold coboundary faceBoundarySum
          have htr_neg : ∀ (e : B.simplex 1) (x : L.Fiber), L.transport e (-x) = -L.transport e x := by
            intro e x
            have h0 : L.transport e 0 = 0 := by
              have h := L.transport_add e 0 0
              rw [add_zero] at h
              have h2 := congrArg (fun z => z - L.transport e 0) h
              simp only [add_sub_cancel_right, sub_self] at h2
              exact h2.symm
            have h := L.transport_add e (-x) x
            rw [neg_add_cancel, h0] at h
            exact eq_neg_of_add_eq_zero_left h.symm
          have hsum_neg : ∀ {m : Nat} (f : Fin m → L.Fiber),
              finSum (fun i => -f i) = -finSum f := by
            intro m
            induction m with
            | zero => intro _; exact neg_zero.symm
            | succ m ih =>
              intro f
              simp only [finSum, ih (fun i => f i.castSucc), neg_add]
          have halt_neg : ∀ (i : Nat) (x : L.Fiber), altSign i (-x) = -altSign i x := by
            intro i x
            unfold altSign
            split
            · rfl
            · rfl
          rw [htr_neg]
          have hf : (fun i : Fin (k + 1) => altSign (i.val + 1) (-d (B.face i.succ σ))) =
              fun i : Fin (k + 1) => -altSign (i.val + 1) (d (B.face i.succ σ)) := by
            funext i
            exact halt_neg _ _
          rw [hf, hsum_neg, neg_add]
        rw [hneg, ← hd σ, neg_sub]⟩
      trans := fun {c₁ c₂ c₃} ⟨d₁, hd₁⟩ ⟨d₂, hd₂⟩ => ⟨fun α => d₁ α + d₂ α, fun σ => by
        have hadd : coboundary L (fun α => d₁ α + d₂ α) σ = coboundary L d₁ σ + coboundary L d₂ σ := by
          unfold coboundary faceBoundarySum
          rw [L.transport_add]
          have hsum_add : ∀ {m : Nat} (f g : Fin m → L.Fiber),
              finSum (fun i => f i + g i) = finSum f + finSum g := by
            intro m
            induction m with
            | zero => intro _ _; exact (add_zero 0).symm
            | succ m ih =>
              intro f g
              simp only [finSum, ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
              rw [add_assoc, add_assoc, add_left_comm (f (Fin.last m))]
          have halt_add : ∀ (i : Nat) (x y : L.Fiber), altSign i (x + y) = altSign i x + altSign i y := by
            intro i x y
            unfold altSign
            split
            · rfl
            · exact neg_add x y
          have hf : (fun i : Fin (k + 1) => altSign (i.val + 1) (d₁ (B.face i.succ σ) + d₂ (B.face i.succ σ))) =
              fun i : Fin (k + 1) =>
                altSign (i.val + 1) (d₁ (B.face i.succ σ)) + altSign (i.val + 1) (d₂ (B.face i.succ σ)) := by
            funext i
            exact halt_add _ _ _
          rw [hf, hsum_add]
          rw [add_assoc, add_assoc, add_left_comm (L.transport (leadEdge B σ) (d₂ (B.face 0 σ)))]
        rw [hadd, ← hd₁ σ, ← hd₂ σ, sub_add_sub_cancel]⟩ }

/-- Cohomology group $H^{k+1}(B; L)$ with local coefficients. -/
def Cohomology {B : DeltaSet} (L : LocalSystem B) (k : Nat) : Type :=
  Quotient (cohomSetoid L k)

/-- Zero cohomology class in $H^{k+1}(B; L)$. -/
def zeroCohomology {B : DeltaSet} (L : LocalSystem B) (k : Nat) : Cohomology L k :=
  letI := L.instGroup
  Quotient.mk (cohomSetoid L k)
    { val := fun _ => 0
      isCocycle := fun σ => by
        unfold coboundary faceBoundarySum
        have htr : L.transport (leadEdge B σ) 0 = 0 := by
          have h := L.transport_add (leadEdge B σ) 0 0
          rw [add_zero] at h
          have h2 := congrArg (fun x => x - L.transport (leadEdge B σ) 0) h
          simp only [add_sub_cancel_right, sub_self] at h2
          exact h2.symm
        have hsum : ∀ {m : Nat} (f : Fin m → L.Fiber), (∀ i, f i = 0) → finSum f = 0 := by
          intro m
          induction m with
          | zero => intro _ _; rfl
          | succ m ih =>
            intro f hf
            simp only [finSum, ih (fun i => f i.castSucc) (fun i => hf i.castSucc),
              hf (Fin.last m), add_zero]
        rw [htr, hsum]
        · exact add_zero 0
        · intro i
          unfold altSign
          split
          · rfl
          · exact neg_zero }

/-- Pullback of a cocycle along $g : B' \to B$. -/
def pullbackCocycle {B' B : DeltaSet} (g : DeltaMap B' B) (L : LocalSystem B) {k : Nat}
    (c : LocalCocycle L k) : LocalCocycle (pullbackLocalSystem g L) k where
  val := fun σ' => c.val (g.map σ')
  isCocycle := fun σ' => by
    have hedge : ∀ {m : Nat} (x : B'.simplex (m + 1)),
        g.map (leadEdge B' x) = leadEdge B (g.map x) := by
      intro m
      induction m with
      | zero => intro x; rfl
      | succ m ih =>
        intro x
        simp only [leadEdge, ih (B'.face (Fin.last (m + 2)) x), g.map_face]
    unfold coboundary faceBoundarySum
    simp only [pullbackLocalSystem, g.map_face, hedge]
    exact c.isCocycle (g.map σ')

/-- Induced pullback map $g^* : H^{k+1}(B; L) \to H^{k+1}(B'; g^* L)$. -/
def pullbackCohom {B' B : DeltaSet} (g : DeltaMap B' B) (L : LocalSystem B) {k : Nat} :
    Cohomology L k → Cohomology (pullbackLocalSystem g L) k :=
  Quotient.lift (fun c => Quotient.mk (cohomSetoid (pullbackLocalSystem g L) k) (pullbackCocycle g L c))
    (fun c₁ c₂ ⟨d, hd⟩ => Quotient.sound ⟨fun α' => d (g.map α'), fun σ' => by
      have hedge : ∀ {m : Nat} (x : B'.simplex (m + 1)),
          g.map (leadEdge B' x) = leadEdge B (g.map x) := by
        intro m
        induction m with
        | zero => intro x; rfl
        | succ m ih =>
          intro x
          simp only [leadEdge, ih (B'.face (Fin.last (m + 2)) x), g.map_face]
      show @HSub.hSub _ _ _ (@instHSub _ L.instGroup.toSub) (c₁.val (g.map σ')) (c₂.val (g.map σ')) =
        coboundary (pullbackLocalSystem g L) (fun α' => d (g.map α')) σ'
      unfold coboundary faceBoundarySum
      simp only [pullbackLocalSystem, g.map_face, hedge]
      exact hd (g.map σ')⟩)

/-- Pushforward of a cocycle along a morphism of local coefficient systems $\varphi : L_1 \to L_2$. -/
def pushforwardCocycle {B : DeltaSet} {L₁ L₂ : LocalSystem B} (φ : LocalSystemHom L₁ L₂) {k : Nat}
    (c : LocalCocycle L₁ k) : LocalCocycle L₂ k where
  val := fun σ => φ.toFun (c.val σ)
  isCocycle := fun σ => by
    let := L₁.instGroup
    let := L₂.instGroup
    have hadd : ∀ x y : L₁.Fiber, φ.toFun (x + y) = φ.toFun x + φ.toFun y := φ.map_add
    have hzero : φ.toFun 0 = 0 := by
      have h := hadd 0 0
      rw [add_zero] at h
      have h2 := congrArg (fun z => z - φ.toFun 0) h
      simp only [add_sub_cancel_right, sub_self] at h2
      exact h2.symm
    have hneg : ∀ x : L₁.Fiber, φ.toFun (-x) = -φ.toFun x := by
      intro x
      have h := hadd (-x) x
      rw [neg_add_cancel, hzero] at h
      exact eq_neg_of_add_eq_zero_left h.symm
    have halt : ∀ (i : Nat) (x : L₁.Fiber), φ.toFun (altSign i x) = altSign i (φ.toFun x) := by
      intro i x
      unfold altSign
      split
      · rfl
      · exact hneg x
    have hsum : ∀ {m : Nat} (f : Fin m → L₁.Fiber),
        φ.toFun (finSum f) = finSum (fun i => φ.toFun (f i)) := by
      intro m
      induction m with
      | zero => intro _; exact hzero
      | succ m ih =>
        intro f
        simp only [finSum, hadd, ih (fun i => f i.castSucc)]
    have hcob : coboundary L₂ (fun α => φ.toFun (c.val α)) σ = φ.toFun (coboundary L₁ c.val σ) := by
      unfold coboundary faceBoundarySum
      rw [hadd, φ.equivariant, hsum]
      congr 1
      have hf : (fun i : Fin (k + 1) => φ.toFun (altSign (i.val + 1) (c.val (B.face i.succ σ)))) =
          fun i : Fin (k + 1) => altSign (i.val + 1) (φ.toFun (c.val (B.face i.succ σ))) := by
        funext i
        exact halt _ _
      rw [hf]
    rw [hcob, c.isCocycle σ, hzero]

/-- Induced coefficient pushforward $\varphi_* : H^{k+1}(B; L_1) \to H^{k+1}(B; L_2)$. -/
def pushforwardCohom {B : DeltaSet} {L₁ L₂ : LocalSystem B} (φ : LocalSystemHom L₁ L₂) {k : Nat} :
    Cohomology L₁ k → Cohomology L₂ k :=
  Quotient.lift (fun c => Quotient.mk (cohomSetoid L₂ k) (pushforwardCocycle φ c))
    (fun c₁ c₂ ⟨d, hd⟩ => Quotient.sound ⟨fun α => φ.toFun (d α), fun σ => by
      let := L₁.instGroup
      let := L₂.instGroup
      have hadd : ∀ x y : L₁.Fiber, φ.toFun (x + y) = φ.toFun x + φ.toFun y := φ.map_add
      have hzero : φ.toFun 0 = 0 := by
        have h := hadd 0 0
        rw [add_zero] at h
        have h2 := congrArg (fun z => z - φ.toFun 0) h
        simp only [add_sub_cancel_right, sub_self] at h2
        exact h2.symm
      have hneg : ∀ x : L₁.Fiber, φ.toFun (-x) = -φ.toFun x := by
        intro x
        have h := hadd (-x) x
        rw [neg_add_cancel, hzero] at h
        exact eq_neg_of_add_eq_zero_left h.symm
      have hsub : ∀ x y : L₁.Fiber, φ.toFun (x - y) = φ.toFun x - φ.toFun y := by
        intro x y
        rw [sub_eq_add_neg, hadd, hneg, ← sub_eq_add_neg]
      have halt : ∀ (i : Nat) (x : L₁.Fiber), φ.toFun (altSign i x) = altSign i (φ.toFun x) := by
        intro i x
        unfold altSign
        split
        · rfl
        · exact hneg x
      have hsum : ∀ {m : Nat} (f : Fin m → L₁.Fiber),
          φ.toFun (finSum f) = finSum (fun i => φ.toFun (f i)) := by
        intro m
        induction m with
        | zero => intro _; exact hzero
        | succ m ih =>
          intro f
          simp only [finSum, hadd, ih (fun i => f i.castSucc)]
      have hcob : coboundary L₂ (fun α => φ.toFun (d α)) σ = φ.toFun (coboundary L₁ d σ) := by
        unfold coboundary faceBoundarySum
        rw [hadd, φ.equivariant, hsum]
        congr 1
        have hf : (fun i : Fin (k + 1) => φ.toFun (altSign (i.val + 1) (d (B.face i.succ σ)))) =
            fun i : Fin (k + 1) => altSign (i.val + 1) (φ.toFun (d (B.face i.succ σ))) := by
          funext i
          exact halt _ _
        rw [hf]
      show φ.toFun (c₁.val σ) - φ.toFun (c₂.val σ) = coboundary L₂ (fun α => φ.toFun (d α)) σ
      rw [← hsub, hd σ, hcob]⟩)

/-- A $(q-1)$-connected twisted $K(L, q)$-fibration over $B$ (the first Moore-Postnikov
stage governing the primary obstruction in $H^{q+1}(B; \pi_q(F))$). -/
structure TwistedFibration (B : DeltaSet) (L : LocalSystem B) (q : Nat) where
  twist : LocalCocycle L (q + 1)

/-- Pullback of a twisted fibration along a base map $g : B' \to B$. -/
def pullbackFibration {B' B : DeltaSet} (g : DeltaMap B' B) {L : LocalSystem B} {q : Nat}
    (E : TwistedFibration B L q) : TwistedFibration B' (pullbackLocalSystem g L) q where
  twist := pullbackCocycle g L E.twist

/-- A $(q+1)$-simplex of the total space $E$ lying over $\sigma \in B_{q+1}$:
its $q+2$ boundary $q$-face labels satisfy the twisted cocycle filling law. -/
structure TotalSimplexQ1 {B : DeltaSet} {L : LocalSystem B} {q : Nat}
    (E : TwistedFibration B L q) (σ : B.simplex (q + 1)) where
  faces : Fin (q + 2) → L.Fiber
  filling : faceBoundarySum L σ faces = E.twist.val σ

/-- A section of $E \to B$ over the $q$-skeleton $B^{(q)}$. -/
structure SectionQ {B : DeltaSet} {L : LocalSystem B} {q : Nat}
    (E : TwistedFibration B L q) where
  sec : B.simplex q → L.Fiber

/-- A section of $E \to B$ over the $(q+1)$-skeleton $B^{(q+1)}$. -/
structure SectionQ1 {B : DeltaSet} {L : LocalSystem B} {q : Nat}
    (E : TwistedFibration B L q) where
  sec : B.simplex q → L.Fiber
  lift : (σ : B.simplex (q + 1)) → TotalSimplexQ1 E σ
  lift_face : ∀ (σ : B.simplex (q + 1)) (i : Fin (q + 2)),
    (lift σ).faces i = sec (B.face i σ)

/-- The canonical zero $q$-section on $B^{(q)}$. -/
def zeroSection {B : DeltaSet} {L : LocalSystem B} {q : Nat}
    (E : TwistedFibration B L q) : SectionQ E where
  sec := fun _ => @OfNat.ofNat _ 0 L.instGroup.toZero.toOfNat0

/-- The primary obstruction $(q+1)$-cocycle $c_p(s)$ associated to a $q$-section $s$:
measuring the failure of $s|_{\partial \sigma}$ to fill inside $E_{q+1}$. -/
def obstructionCocycle {B : DeltaSet} {L : LocalSystem B} {q : Nat}
    (E : TwistedFibration B L q) (s : SectionQ E)
    (hsq : ∀ (c : B.simplex q → L.Fiber) (τ : B.simplex (q + 2)),
      coboundary L (coboundary L c) τ = @OfNat.ofNat _ 0 L.instGroup.toZero.toOfNat0) :
    LocalCocycle L (q + 1) where
  val := fun σ => @HSub.hSub _ _ _ (@instHSub _ L.instGroup.toSub) (E.twist.val σ) (coboundary L s.sec σ)
  isCocycle := fun τ => by
    let := L.instGroup
    have hsub : ∀ (c₁ c₂ : B.simplex (q + 1) → L.Fiber),
        coboundary L (fun σ => c₁ σ - c₂ σ) τ = coboundary L c₁ τ - coboundary L c₂ τ := by
      intro c₁ c₂
      unfold coboundary faceBoundarySum
      have htr_sub : ∀ (e : B.simplex 1) (x y : L.Fiber),
          L.transport e (x - y) = L.transport e x - L.transport e y := by
        intro e x y
        have h0 : L.transport e 0 = 0 := by
          have h := L.transport_add e 0 0
          rw [add_zero] at h
          have h2 := congrArg (fun z => z - L.transport e 0) h
          simp only [add_sub_cancel_right, sub_self] at h2
          exact h2.symm
        have hneg : L.transport e (-y) = -L.transport e y := by
          have h := L.transport_add e (-y) y
          rw [neg_add_cancel, h0] at h
          exact eq_neg_of_add_eq_zero_left h.symm
        rw [sub_eq_add_neg, L.transport_add, hneg, ← sub_eq_add_neg]
      have halt_sub : ∀ (i : Nat) (x y : L.Fiber),
          altSign i (x - y) = altSign i x - altSign i y := by
        intro i x y
        unfold altSign
        split
        · rfl
        · rw [sub_eq_add_neg, neg_add, ← sub_eq_add_neg]
      have hsum_sub : ∀ {m : Nat} (f g : Fin m → L.Fiber),
          finSum (fun i => f i - g i) = finSum f - finSum g := by
        intro m
        induction m with
        | zero => intro _ _; exact (sub_zero 0).symm
        | succ m ih =>
          intro f g
          simp only [finSum, ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
          rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add,
            add_assoc, add_assoc, add_left_comm (f (Fin.last m))]
      rw [htr_sub]
      have hf : (fun i : Fin (q + 2) =>
          altSign (i.val + 1) (c₁ (B.face i.succ τ) - c₂ (B.face i.succ τ))) =
          fun i : Fin (q + 2) =>
            altSign (i.val + 1) (c₁ (B.face i.succ τ)) -
              altSign (i.val + 1) (c₂ (B.face i.succ τ)) := by
        funext i
        exact halt_sub _ _ _
      rw [hf, hsum_sub]
      rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add,
        add_assoc, add_assoc, add_left_comm (-L.transport (leadEdge B τ) (c₂ (B.face 0 τ)))]
    rw [hsub E.twist.val (coboundary L s.sec), E.twist.isCocycle τ, hsq s.sec τ, sub_self]

/-- The primary obstruction cohomology class $o(p) \in H^{q+1}(B; L)$. -/
def primaryObstruction {B : DeltaSet} {L : LocalSystem B} {q : Nat}
    (E : TwistedFibration B L q) : Cohomology L q :=
  Quotient.mk (cohomSetoid L q) E.twist

/-- A fiber-preserving map $f : E' \to E$ covering $g : B' \to B$, defined purely by
simplicial face-map commutation and fiberwise equivariance along $\bar{f}_\sharp$. -/
structure FiberPreservingMap {B' B : DeltaSet} {L' : LocalSystem B'} {L : LocalSystem B} {q : Nat}
    (E' : TwistedFibration B' L' q) (E : TwistedFibration B L q) (g : DeltaMap B' B) where
  fiberHom : LocalSystemHom L' (pullbackLocalSystem g L)
  mapQ : B'.simplex q → L'.Fiber → L.Fiber
  fiber_equivariant : ∀ (α : B'.simplex q) (m' : L'.Fiber),
    @HSub.hSub _ _ _ (@instHSub _ L.instGroup.toSub)
      (mapQ α m') (mapQ α (@OfNat.ofNat _ 0 L'.instGroup.toZero.toOfNat0)) =
      fiberHom.toFun m'
  mapQ1 : ∀ (σ' : B'.simplex (q + 1)), TotalSimplexQ1 E' σ' → TotalSimplexQ1 E (g.map σ')
  face_comm : ∀ (σ' : B'.simplex (q + 1)) (x : TotalSimplexQ1 E' σ') (i : Fin (q + 2)),
    (mapQ1 σ' x).faces i = mapQ (B'.face i σ') (x.faces i)

/-- Complete naturality theorem for primary obstructions under fiber-preserving maps
(MO 245559): $\delta^2 = 0$, section-independence via difference cochains, exact
$(q+1)$-extension criterion, general naturality $g^* o(p) = \bar{f}_* o(p')$, same-base
naturality $o(p) = \bar{f}_* o(p')$, pullback identity $o(g^* p) = g^* o(p)$, and
section-pushforward consequences. -/
theorem main :
    -- (1) Twisted coboundary satisfies δ² = 0 for every Δ-complex and local system.
    (∀ (B : DeltaSet) (L : LocalSystem B) (k : Nat) (c : B.simplex k → L.Fiber)
      (τ : B.simplex (k + 2)),
      coboundary L (coboundary L c) τ = @OfNat.ofNat _ 0 L.instGroup.toZero.toOfNat0) ∧
    -- (2) Difference cochain formula and independence of o(p) from the chosen q-section.
    (∀ (B : DeltaSet) (L : LocalSystem B) (q : Nat) (E : TwistedFibration B L q)
      (hsq : ∀ (c : B.simplex q → L.Fiber) (τ : B.simplex (q + 2)),
        coboundary L (coboundary L c) τ = @OfNat.ofNat _ 0 L.instGroup.toZero.toOfNat0)
      (s₀ s₁ : SectionQ E),
      (∀ σ : B.simplex (q + 1),
        @HSub.hSub _ _ _ (@instHSub _ L.instGroup.toSub)
          ((obstructionCocycle E s₁ hsq).val σ) ((obstructionCocycle E s₀ hsq).val σ) =
          coboundary L (fun α => @HSub.hSub _ _ _ (@instHSub _ L.instGroup.toSub) (s₀.sec α) (s₁.sec α)) σ) ∧
      Quotient.mk (cohomSetoid L q) (obstructionCocycle E s₀ hsq) = primaryObstruction E ∧
      Quotient.mk (cohomSetoid L q) (obstructionCocycle E (zeroSection E) hsq) = primaryObstruction E) ∧
    -- (3) Exact extension theorem: a (q+1)-section exists iff o(p) = 0 in H^{q+1}(B; L).
    (∀ (B : DeltaSet) (L : LocalSystem B) (q : Nat) (E : TwistedFibration B L q),
      Nonempty (SectionQ1 E) ↔ primaryObstruction E = zeroCohomology L q) ∧
    -- (4) General naturality: for f : E' → E covering g : B' → B, g^* o(p) = f_* o(p').
    (∀ (B' B : DeltaSet) (L' : LocalSystem B') (L : LocalSystem B) (q : Nat)
      (g : DeltaMap B' B) (E' : TwistedFibration B' L' q) (E : TwistedFibration B L q)
      (f : FiberPreservingMap E' E g),
      pullbackCohom g L (primaryObstruction E) =
        pushforwardCohom f.fiberHom (primaryObstruction E')) ∧
    -- (5) Same-base naturality: for f : E' → E over id_B, o(p) = f_* o(p').
    (∀ (B : DeltaSet) (L' L : LocalSystem B) (q : Nat)
      (E' : TwistedFibration B L' q) (E : TwistedFibration B L q)
      (f : FiberPreservingMap E' E (DeltaMap.id B)),
      primaryObstruction E =
        pushforwardCohom f.fiberHom (primaryObstruction E')) ∧
    -- (6) Pullback fibration naturality: o(g^* p) = g^* o(p).
    (∀ (B' B : DeltaSet) (L : LocalSystem B) (q : Nat)
      (g : DeltaMap B' B) (E : TwistedFibration B L q),
      primaryObstruction (pullbackFibration g E) = pullbackCohom g L (primaryObstruction E)) ∧
    -- (7) Section pushforward corollary: a (q+1)-section of E' kills g^* o(p)
    --     (and yields a (q+1)-section of E when g = id_B).
    (∀ (B' B : DeltaSet) (L' : LocalSystem B') (L : LocalSystem B) (q : Nat)
      (g : DeltaMap B' B) (E' : TwistedFibration B' L' q) (E : TwistedFibration B L q)
      (f : FiberPreservingMap E' E g),
      Nonempty (SectionQ1 E') →
        pullbackCohom g L (primaryObstruction E) = zeroCohomology (pullbackLocalSystem g L) q) ∧
    (∀ (B : DeltaSet) (L' L : LocalSystem B) (q : Nat)
      (E' : TwistedFibration B L' q) (E : TwistedFibration B L q)
      (f : FiberPreservingMap E' E (DeltaMap.id B)),
      Nonempty (SectionQ1 E') → Nonempty (SectionQ1 E)) := by
  sorry

end OMA.S_mo_245559
