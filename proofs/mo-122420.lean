import OMAStatements.S_mo_122420
import Mathlib
-- Credit: @pankajarm

namespace X122420

open OMA.S_mo_122420 (FieldS kSum kSub LocFinGradedAlg FlatGradedDef PosWord IsCochain
  barCoboundary IsKoszul IsDefCochain defBarCoboundary IsDefKoszul a0Dim atDim hilbertAltSum
  AssocAlg algSum eval1 eval2 eval3L eval3R bgAlphaDiff bgBetaDiff)

noncomputable instance crK (K : FieldS) : CommRing K.Carrier :=
  @CommRing.ofMinimalAxioms K.Carrier ⟨K.add⟩ ⟨K.mul⟩ ⟨K.neg⟩ ⟨K.zero⟩ ⟨K.one⟩ K.add_assoc
    K.zero_add (fun a => by
      show K.add (K.neg a) a = K.zero
      rw [K.add_comm]; exact K.add_neg_cancel a) K.mul_assoc K.mul_comm K.one_mul K.left_distrib

section
variable {K : FieldS}
@[simp] theorem kadd (a b : K.Carrier) : K.add a b = a + b := rfl
@[simp] theorem kmul (a b : K.Carrier) : K.mul a b = a * b := rfl
@[simp] theorem kneg (a : K.Carrier) : K.neg a = -a := rfl
@[simp] theorem kzero : K.zero = (0 : K.Carrier) := rfl
@[simp] theorem kone : K.one = (1 : K.Carrier) := rfl
@[simp] theorem ksub (a b : K.Carrier) : kSub K a b = a - b := (sub_eq_add_neg a b).symm

theorem kSum_eq : ∀ {n : Nat} (f : Fin n → K.Carrier), kSum K f = ∑ i, f i
  | 0, _ => rfl
  | n + 1, f => by
    rw [Fin.sum_univ_castSucc, ← kSum_eq]; rfl

abbrev Mu (K : FieldS) (dim : Nat → Nat) :=
  ∀ d1 d2 : Nat, Fin (dim d1) → Fin (dim d2) → Fin (dim (d1 + d2)) → K.Carrier

variable {dim : Nat → Nat}

theorem bc_nil (μ : Mu K dim) (f : PosWord dim → K.Carrier) :
    barCoboundary K dim μ f .nil = 0 := rfl

theorem bc_one (μ : Mu K dim) (f : PosWord dim → K.Carrier) (d : Nat) (hd : 0 < d)
    (b : Fin (dim d)) : barCoboundary K dim μ f (.cons d hd b .nil) = 0 := rfl

theorem bc_cons2 (μ : Mu K dim) (f : PosWord dim → K.Carrier) (d1 : Nat) (hd1 : 0 < d1)
    (b1 : Fin (dim d1)) (d2 : Nat) (hd2 : 0 < d2) (b2 : Fin (dim d2)) (rest : PosWord dim) :
    barCoboundary K dim μ f (.cons d1 hd1 b1 (.cons d2 hd2 b2 rest)) =
      (∑ c, μ d1 d2 b1 b2 c * f (.cons (d1 + d2) (Nat.add_pos_left hd1 d2) c rest)) -
      barCoboundary K dim μ (fun r => f (.cons d1 hd1 b1 r)) (.cons d2 hd2 b2 rest) := by
  rw [barCoboundary, ksub, kSum_eq]; rfl

theorem bc_lin (μ : Mu K dim) (w : PosWord dim) : ∀ (a b : K.Carrier)
    (f g : PosWord dim → K.Carrier),
    barCoboundary K dim μ (fun w => a * f w + b * g w) w =
      a * barCoboundary K dim μ f w + b * barCoboundary K dim μ g w := by
  induction w with
  | nil => intro a b f g; simp [bc_nil]
  | cons d1 hd1 b1 rest ih =>
    intro a b f g
    cases rest with
    | nil => simp [bc_one]
    | cons d2 hd2 b2 rest' =>
      rw [bc_cons2, bc_cons2, bc_cons2]
      have := ih a b (fun r => f (.cons d1 hd1 b1 r)) (fun r => g (.cons d1 hd1 b1 r))
      rw [this, mul_sub, mul_sub, Finset.mul_sum, Finset.mul_sum]
      simp only [mul_add, Finset.sum_add_distrib]
      have e1 : ∀ x : Fin (dim (d1 + d2)), μ d1 d2 b1 b2 x * (a * f (.cons (d1 + d2)
          (Nat.add_pos_left hd1 d2) x rest')) = a * (μ d1 d2 b1 b2 x * f (.cons (d1 + d2)
          (Nat.add_pos_left hd1 d2) x rest')) := fun x => by ring
      have e2 : ∀ x : Fin (dim (d1 + d2)), μ d1 d2 b1 b2 x * (b * g (.cons (d1 + d2)
          (Nat.add_pos_left hd1 d2) x rest')) = b * (μ d1 d2 b1 b2 x * g (.cons (d1 + d2)
          (Nat.add_pos_left hd1 d2) x rest')) := fun x => by ring
      simp only [e1, e2]
      ring

theorem bc_sum (μ : Mu K dim) (w : PosWord dim) : ∀ {ι : Type} (s : Finset ι)
    (F : ι → PosWord dim → K.Carrier),
    barCoboundary K dim μ (fun w => ∑ i ∈ s, F i w) w = ∑ i ∈ s, barCoboundary K dim μ (F i) w := by
  induction w with
  | nil => intro ι s F; simp [bc_nil]
  | cons d1 hd1 b1 rest ih =>
    intro ι s F
    cases rest with
    | nil => simp [bc_one]
    | cons d2 hd2 b2 rest' =>
      rw [bc_cons2]
      simp only [bc_cons2]
      have := ih s (fun i r => F i (.cons d1 hd1 b1 r))
      rw [this, Finset.sum_sub_distrib]
      congr 1
      simp only [Finset.mul_sum]
      exact Finset.sum_comm

theorem bc_congr (μ : Mu K dim) {f g : PosWord dim → K.Carrier} (h : ∀ w, f w = g w)
    (w : PosWord dim) : barCoboundary K dim μ f w = barCoboundary K dim μ g w := by
  rw [funext h]

theorem bc_zero (μ : Mu K dim) (w : PosWord dim) :
    barCoboundary K dim μ (fun _ => 0) w = 0 := by
  have := bc_lin μ w 0 0 (fun _ => 0) (fun _ => 0)
  simp only [zero_mul, add_zero] at this
  exact this

theorem bc_sub (μ : Mu K dim) (f g : PosWord dim → K.Carrier) (w : PosWord dim) :
    barCoboundary K dim μ (fun w => f w - g w) w =
      barCoboundary K dim μ f w - barCoboundary K dim μ g w := by
  have := bc_lin μ w 1 (-1) f g
  rw [bc_congr μ (g := fun w => 1 * f w + -1 * g w) (fun w => by ring)]
  rw [this]; ring

theorem bc_add (μ : Mu K dim) (f g : PosWord dim → K.Carrier) (w : PosWord dim) :
    barCoboundary K dim μ (fun w => f w + g w) w =
      barCoboundary K dim μ f w + barCoboundary K dim μ g w := by
  have := bc_lin μ w 1 1 f g
  rw [bc_congr μ (g := fun w => 1 * f w + 1 * g w) (fun w => by ring)]
  rw [this]; ring

theorem bc_smul (μ : Mu K dim) (a : K.Carrier) (f : PosWord dim → K.Carrier) (w : PosWord dim) :
    barCoboundary K dim μ (fun w => a * f w) w = a * barCoboundary K dim μ f w := by
  have := bc_lin μ w a 0 f f
  rw [bc_congr μ (g := fun w => a * f w + 0 * f w) (fun w => by ring)]
  rw [this]; ring

theorem bc_ne (μ : Mu K dim) (w : PosWord dim) : ∀ (f : PosWord dim → K.Carrier),
    barCoboundary K dim μ f w ≠ 0 →
      ∃ w' : PosWord dim, w'.len + 1 = w.len ∧ w'.deg = w.deg ∧ f w' ≠ 0 := by
  induction w with
  | nil => intro f h; exact absurd (bc_nil μ f) h
  | cons d1 hd1 b1 rest ih =>
    intro f h
    cases rest with
    | nil => exact absurd (bc_one μ f _ _ _) h
    | cons d2 hd2 b2 rest' =>
      rw [bc_cons2] at h
      by_cases h1 : (∑ c, μ d1 d2 b1 b2 c * f (.cons (d1 + d2) (Nat.add_pos_left hd1 d2) c rest')) = 0
      · rw [h1, zero_sub, neg_ne_zero] at h
        obtain ⟨w', hl, hd, hw'⟩ := ih _ h
        refine ⟨.cons d1 hd1 b1 w', ?_, ?_, hw'⟩
        · simp only [PosWord.len] at hl ⊢; omega
        · simp only [PosWord.deg] at hd ⊢; omega
      · obtain ⟨c, _, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
        refine ⟨.cons (d1 + d2) (Nat.add_pos_left hd1 d2) c rest', ?_, ?_, right_ne_zero_of_mul hc⟩
        · simp only [PosWord.len]
        · simp only [PosWord.deg]; omega

theorem bc_cochain (μ : Mu K dim) {p q : Nat} {f : PosWord dim → K.Carrier}
    (hf : IsCochain K dim p q f) : IsCochain K dim (p + 1) q (barCoboundary K dim μ f) := by
  intro w hw
  by_contra h
  obtain ⟨w', hl, hd, hw'⟩ := bc_ne μ w f h
  apply hw'
  apply hf
  omega

end

section
variable {K : FieldS} {dim : Nat → Nat}

noncomputable def Lfun (ν : Mu K dim) (d1 : Nat) (hd1 : 0 < d1) (b1 : Fin (dim d1))
    (g : PosWord dim → K.Carrier) : PosWord dim → K.Carrier := fun t =>
  match t with
  | .nil => 0
  | .cons d2 _ b2 r => ∑ e, ν d1 d2 b1 b2 e * g (.cons (d1 + d2) (Nat.add_pos_left hd1 d2) e r)

theorem two_step (μ ν : Mu K dim) (g : PosWord dim → K.Carrier) (d1 : Nat) (hd1 : 0 < d1)
    (b1 : Fin (dim d1)) (d2 : Nat) (hd2 : 0 < d2) (b2 : Fin (dim d2)) (d3 : Nat) (hd3 : 0 < d3)
    (b3 : Fin (dim d3)) (r : PosWord dim) :
    barCoboundary K dim μ (barCoboundary K dim ν g)
      (.cons d1 hd1 b1 (.cons d2 hd2 b2 (.cons d3 hd3 b3 r))) =
    (∑ c, μ d1 d2 b1 b2 c * ∑ e, ν (d1 + d2) d3 c b3 e *
        g (.cons (d1 + d2 + d3) (Nat.add_pos_left (Nat.add_pos_left hd1 d2) d3) e r))
    - (∑ c, μ d1 d2 b1 b2 c * barCoboundary K dim ν
        (fun t => g (.cons (d1 + d2) (Nat.add_pos_left hd1 d2) c t)) (.cons d3 hd3 b3 r))
    - (∑ c, μ d2 d3 b2 b3 c * ∑ e, ν d1 (d2 + d3) b1 c e *
        g (.cons (d1 + (d2 + d3)) (Nat.add_pos_left hd1 (d2 + d3)) e r))
    + (∑ e, ν d1 d2 b1 b2 e * barCoboundary K dim μ
        (fun t => g (.cons (d1 + d2) (Nat.add_pos_left hd1 d2) e t)) (.cons d3 hd3 b3 r))
    + barCoboundary K dim μ (barCoboundary K dim ν (fun t => g (.cons d1 hd1 b1 t)))
        (.cons d2 hd2 b2 (.cons d3 hd3 b3 r)) := by
  rw [bc_cons2 μ (barCoboundary K dim ν g)]
  have h1 : ∀ c : Fin (dim (d1 + d2)), barCoboundary K dim ν g
      (.cons (d1 + d2) (Nat.add_pos_left hd1 d2) c (.cons d3 hd3 b3 r)) =
      (∑ e, ν (d1 + d2) d3 c b3 e *
        g (.cons (d1 + d2 + d3) (Nat.add_pos_left (Nat.add_pos_left hd1 d2) d3) e r)) -
      barCoboundary K dim ν (fun t => g (.cons (d1 + d2) (Nat.add_pos_left hd1 d2) c t))
        (.cons d3 hd3 b3 r) := fun c => bc_cons2 _ _ _ _ _ _ _ _ _
  have h2 : (fun t => barCoboundary K dim ν g (.cons d1 hd1 b1 t)) =
      fun t => Lfun ν d1 hd1 b1 g t - barCoboundary K dim ν (fun t => g (.cons d1 hd1 b1 t)) t := by
    funext t
    cases t with
    | nil => simp [bc_one, bc_nil, Lfun]
    | cons d2' hd2' b2' r' => rw [bc_cons2]; rfl
  have h3 : barCoboundary K dim μ (Lfun ν d1 hd1 b1 g) (.cons d2 hd2 b2 (.cons d3 hd3 b3 r)) =
      (∑ c, μ d2 d3 b2 b3 c * ∑ e, ν d1 (d2 + d3) b1 c e *
        g (.cons (d1 + (d2 + d3)) (Nat.add_pos_left hd1 (d2 + d3)) e r)) -
      (∑ e, ν d1 d2 b1 b2 e * barCoboundary K dim μ
        (fun t => g (.cons (d1 + d2) (Nat.add_pos_left hd1 d2) e t)) (.cons d3 hd3 b3 r)) := by
    rw [bc_cons2]
    congr 1
    have e : ∀ t, Lfun ν d1 hd1 b1 g (.cons d2 hd2 b2 t) = ∑ e, ν d1 d2 b1 b2 e *
        g (.cons (d1 + d2) (Nat.add_pos_left hd1 d2) e t) := fun t => rfl
    rw [bc_congr μ e, bc_sum]
    exact Finset.sum_congr rfl (fun e _ => bc_smul μ _ _ _)
  simp only [h1, h2]
  rw [bc_sub, h3]
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

end

section
variable {K : FieldS} {dim : Nat → Nat}

theorem sum_recast {D D' : Nat} (h : D = D') (hD : 0 < D) (hD' : 0 < D')
    (Φ : Fin (dim D) → K.Carrier) (r : PosWord dim) (g : PosWord dim → K.Carrier) :
    ∑ e : Fin (dim D), Φ e * g (.cons D hD e r) =
      ∑ e : Fin (dim D'), Φ ⟨e.val, by rw [h]; exact e.isLt⟩ * g (.cons D' hD' e r) := by
  subst h; rfl

theorem sum_refl (s : Nat) (F : Nat → K.Carrier) :
    ∑ j ∈ Finset.range (s + 1), F j = ∑ j ∈ Finset.range (s + 1), F (s - j) := by
  rw [← Finset.sum_range_reflect F (s + 1)]
  apply Finset.sum_congr rfl
  intro j _
  simp

theorem dsq (μN : Nat → Mu K dim) (s : Nat)
    (hA : ∀ (d1 d2 d3 : Nat) (a : Fin (dim d1)) (b : Fin (dim d2)) (c : Fin (dim d3))
      (e : Fin (dim (d1 + d2 + d3))),
      ∑ j ∈ Finset.range (s + 1), ∑ x, μN j d1 d2 a b x * μN (s - j) (d1 + d2) d3 x c e =
      ∑ j ∈ Finset.range (s + 1), ∑ y, μN j d2 d3 b c y *
        μN (s - j) d1 (d2 + d3) a y ⟨e.val, by rw [← Nat.add_assoc]; exact e.isLt⟩) :
    ∀ (w : PosWord dim) (g : PosWord dim → K.Carrier),
      ∑ j ∈ Finset.range (s + 1),
        barCoboundary K dim (μN j) (barCoboundary K dim (μN (s - j)) g) w = 0 := by
  intro w
  induction w with
  | nil => intro g; simp [bc_nil]
  | cons d1 hd1 b1 rest ih =>
    intro g
    cases rest with
    | nil => simp [bc_one]
    | cons d2 hd2 b2 rest2 =>
      cases rest2 with
      | nil => simp [bc_cons2, bc_one]
      | cons d3 hd3 b3 r =>
        simp only [two_step]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_sub_distrib]
        rw [ih (fun t => g (.cons d1 hd1 b1 t)), add_zero]
        have h13 : (∑ j ∈ Finset.range (s + 1), ∑ c, μN j d1 d2 b1 b2 c *
            ∑ e, μN (s - j) (d1 + d2) d3 c b3 e *
              g (.cons (d1 + d2 + d3) (Nat.add_pos_left (Nat.add_pos_left hd1 d2) d3) e r)) =
            ∑ j ∈ Finset.range (s + 1), ∑ c, μN j d2 d3 b2 b3 c *
            ∑ e, μN (s - j) d1 (d2 + d3) b1 c e *
              g (.cons (d1 + (d2 + d3)) (Nat.add_pos_left hd1 (d2 + d3)) e r) := by
          have L : ∀ (D : Nat) (hD : 0 < D) (ι : Type) [Fintype ι]
              (M : Nat → ι → K.Carrier) (N : Nat → ι → Fin (dim D) → K.Carrier),
              (∑ j ∈ Finset.range (s + 1), ∑ c, M j c * ∑ e, N j c e * g (.cons D hD e r)) =
              ∑ e, (∑ j ∈ Finset.range (s + 1), ∑ c, M j c * N j c e) * g (.cons D hD e r) := by
            intro D hD ι _ M N
            simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
            exact (Finset.sum_congr rfl (fun j _ => Finset.sum_comm)).trans Finset.sum_comm
          rw [L, L]
          rw [sum_recast (Nat.add_assoc d1 d2 d3).symm _
            (Nat.add_pos_left (Nat.add_pos_left hd1 d2) d3)]
          apply Finset.sum_congr rfl
          intro e _
          rw [hA]
        have h24 : (∑ j ∈ Finset.range (s + 1), ∑ c, μN j d1 d2 b1 b2 c *
            barCoboundary K dim (μN (s - j))
              (fun t => g (.cons (d1 + d2) (Nat.add_pos_left hd1 d2) c t)) (.cons d3 hd3 b3 r)) =
            ∑ j ∈ Finset.range (s + 1), ∑ e, μN (s - j) d1 d2 b1 b2 e *
            barCoboundary K dim (μN j)
              (fun t => g (.cons (d1 + d2) (Nat.add_pos_left hd1 d2) e t)) (.cons d3 hd3 b3 r) := by
          rw [sum_refl s]
          apply Finset.sum_congr rfl
          intro j hj
          rw [Finset.mem_range] at hj
          have e : s - (s - j) = j := by omega
          simp only [e]
        rw [h13, h24]
        ring

end

section
variable {K : FieldS} {A : LocFinGradedAlg K} {m : Nat}

noncomputable def muN (D : FlatGradedDef K A m) (j : Nat) : Mu K A.dim :=
  if h : j < m + 1 then D.defCoeff ⟨j, h⟩ else fun _ _ _ _ _ => 0

theorem muN_eq (D : FlatGradedDef K A m) (i : Fin (m + 1)) : D.defCoeff i = muN D i.val := by
  simp [muN, i.isLt]

noncomputable def extN (f : Fin (m + 1) → PosWord A.dim → K.Carrier) (n : Nat) :
    PosWord A.dim → K.Carrier :=
  if h : n < m + 1 then f ⟨n, h⟩ else fun _ => 0

theorem extN_eq (f : Fin (m + 1) → PosWord A.dim → K.Carrier) (i : Fin (m + 1)) :
    f i = extN f i.val := by
  simp [extN, i.isLt]

theorem hA_of (D : FlatGradedDef K A m) (s : Nat) (hs : s ≤ m) :
    ∀ (d1 d2 d3 : Nat) (a : Fin (A.dim d1)) (b : Fin (A.dim d2)) (c : Fin (A.dim d3))
      (e : Fin (A.dim (d1 + d2 + d3))),
      ∑ j ∈ Finset.range (s + 1), ∑ x, muN D j d1 d2 a b x * muN D (s - j) (d1 + d2) d3 x c e =
      ∑ j ∈ Finset.range (s + 1), ∑ y, muN D j d2 d3 b c y *
        muN D (s - j) d1 (d2 + d3) a y ⟨e.val, by rw [← Nat.add_assoc]; exact e.isLt⟩ := by
  intro d1 d2 d3 a b c e
  have := D.assoc ⟨s, by omega⟩ d1 d2 d3 a b c e
  simp only [kSum_eq, kmul, muN_eq] at this
  rw [Finset.sum_range, Finset.sum_range]
  exact this

noncomputable def PhiN (D : FlatGradedDef K A m) (gN : Nat → PosWord A.dim → K.Carrier) (n : Nat) :
    PosWord A.dim → K.Carrier := fun w =>
  ∑ j ∈ Finset.range (n + 1), barCoboundary K A.dim (muN D j) (gN (n - j)) w

theorem dbc_eq (D : FlatGradedDef K A m) (f : Fin (m + 1) → PosWord A.dim → K.Carrier)
    (r : Fin (m + 1)) (w : PosWord A.dim) :
    defBarCoboundary K A m D f r w = PhiN D (extN f) r.val w := by
  unfold defBarCoboundary PhiN
  simp only [kSum_eq, muN_eq, extN_eq f]
  rw [Finset.sum_range]

theorem dDsq (D : FlatGradedDef K A m) (gN : Nat → PosWord A.dim → K.Carrier) (n : Nat)
    (hn : n ≤ m) (w : PosWord A.dim) :
    ∑ j ∈ Finset.range (n + 1), barCoboundary K A.dim (muN D j) (PhiN D gN (n - j)) w = 0 := by
  unfold PhiN
  simp only [bc_sum]
  have e1 : ∀ j ∈ Finset.range (n + 1), (∑ k ∈ Finset.range (n - j + 1),
      barCoboundary K A.dim (muN D j) (barCoboundary K A.dim (muN D k) (gN (n - j - k))) w) =
      ∑ k ∈ Finset.range (n + 1 - j),
      barCoboundary K A.dim (muN D j) (barCoboundary K A.dim (muN D k) (gN (n - j - k))) w := by
    intro j hj
    rw [Finset.mem_range] at hj
    have : n - j + 1 = n + 1 - j := by omega
    rw [this]
  rw [Finset.sum_congr rfl e1]
  rw [← Finset.sum_range_diag_flip (n + 1)
    (fun j k => barCoboundary K A.dim (muN D j) (barCoboundary K A.dim (muN D k) (gN (n - j - k))) w)]
  apply Finset.sum_eq_zero
  intro s hs
  rw [Finset.mem_range] at hs
  have e2 : ∀ k ∈ Finset.range (s + 1),
      barCoboundary K A.dim (muN D k) (barCoboundary K A.dim (muN D (s - k)) (gN (n - k - (s - k)))) w
      = barCoboundary K A.dim (muN D k) (barCoboundary K A.dim (muN D (s - k)) (gN (n - s))) w := by
    intro k hk
    rw [Finset.mem_range] at hk
    have : n - k - (s - k) = n - s := by omega
    rw [this]
  rw [Finset.sum_congr rfl e2]
  exact dsq (muN D) s (hA_of D s (by omega)) w (gN (n - s))

theorem p1a (D : FlatGradedDef K A m) (f : Fin (m + 1) → PosWord A.dim → K.Carrier)
    (r : Fin (m + 1)) (w : PosWord A.dim) :
    defBarCoboundary K A m D (defBarCoboundary K A m D f) r w = 0 := by
  rw [dbc_eq]
  unfold PhiN
  have e : ∀ j ∈ Finset.range (r.val + 1),
      barCoboundary K A.dim (muN D j) (extN (defBarCoboundary K A m D f) (r.val - j)) w =
      barCoboundary K A.dim (muN D j) (PhiN D (extN f) (r.val - j)) w := by
    intro j hj
    rw [Finset.mem_range] at hj
    apply congrArg (fun F => barCoboundary K A.dim (muN D j) F w)
    funext w'
    have h' : r.val - j < m + 1 := by have := r.isLt; omega
    have := dbc_eq D f ⟨r.val - j, h'⟩ w'
    simp only [extN, h', dif_pos]
    exact this
  rw [Finset.sum_congr rfl e]
  exact dDsq D (extN f) r.val (by have := r.isLt; omega) w

theorem cochain_sum {dim : Nat → Nat} {p q : Nat} {ι : Type} (s : Finset ι)
    (F : ι → PosWord dim → K.Carrier) (h : ∀ i ∈ s, IsCochain K dim p q (F i)) :
    IsCochain K dim p q (fun w => ∑ i ∈ s, F i w) := by
  intro w hw
  exact Finset.sum_eq_zero (fun i hi => h i hi w hw)

theorem cochain_sub {dim : Nat → Nat} {p q : Nat} {f g : PosWord dim → K.Carrier}
    (hf : IsCochain K dim p q f) (hg : IsCochain K dim p q g) :
    IsCochain K dim p q (fun w => f w - g w) := by
  intro w hw
  show f w - g w = 0
  rw [hf w hw, hg w hw]; simp

theorem cochain_add {dim : Nat → Nat} {p q : Nat} {f g : PosWord dim → K.Carrier}
    (hf : IsCochain K dim p q f) (hg : IsCochain K dim p q g) :
    IsCochain K dim p q (fun w => f w + g w) := by
  intro w hw
  show f w + g w = 0
  rw [hf w hw, hg w hw]; simp

theorem p1b (D : FlatGradedDef K A m) (hK : IsKoszul K A) : IsDefKoszul K A m D := by
  intro p q hp hpq f hf hcoc
  have hfN : ∀ n, IsCochain K A.dim p q (extN f n) := by
    intro n w hw
    unfold extN
    split_ifs with h
    · exact hf ⟨n, h⟩ w hw
    · rfl
  have hcocN : ∀ n, n ≤ m → ∀ w, PhiN D (extN f) n w = 0 := by
    intro n hn w
    have := hcoc ⟨n, by omega⟩ w
    rw [dbc_eq] at this
    exact this
  have mu0 : muN D 0 = A.mulCoeff := by rw [← D.zero_eq, muN_eq]
  have key : ∀ n, n ≤ m + 1 → ∃ gN : Nat → PosWord A.dim → K.Carrier,
      (∀ i, IsCochain K A.dim (p - 1) q (gN i)) ∧
      ∀ r, r < n → ∀ w, PhiN D gN r w = extN f r w := by
    intro n
    induction n with
    | zero =>
      intro _
      exact ⟨fun _ _ => 0, fun _ _ _ => rfl, fun r hr => absurd hr (Nat.not_lt_zero r)⟩
    | succ n ih =>
      intro hn
      obtain ⟨gN, hgc, hgΦ⟩ := ih (by omega)
      have hΦc : ∀ k, IsCochain K A.dim p q (PhiN D gN k) := by
        intro k
        apply cochain_sum
        intro j _
        have := bc_cochain (muN D j) (hgc (k - j))
        rw [Nat.sub_add_cancel hp] at this
        exact this
      let h : PosWord A.dim → K.Carrier := fun w => extN f n w - PhiN D gN n w
      have hhc : IsCochain K A.dim p q h := cochain_sub (hfN n) (hΦc n)
      have hhz : ∀ w, barCoboundary K A.dim A.mulCoeff h w = 0 := by
        intro w
        have h1 := hcocN n (by omega) w
        have h2 := dDsq D gN n (by omega) w
        unfold PhiN at h1
        have h3 : ∑ j ∈ Finset.range (n + 1), barCoboundary K A.dim (muN D j)
            (fun w' => extN f (n - j) w' - PhiN D gN (n - j) w') w = 0 := by
          simp only [bc_sub, Finset.sum_sub_distrib]
          rw [h1, h2, sub_zero]
        rw [Finset.sum_range_succ'] at h3
        rw [Finset.sum_eq_zero, zero_add] at h3
        · rw [← mu0]; exact h3
        · intro j hj
          rw [Finset.mem_range] at hj
          rw [bc_congr (muN D (j + 1)) (g := fun _ => 0)]
          · exact bc_zero _ _
          · intro w'
            rw [hgΦ (n - (j + 1)) (by omega) w', sub_self]
      obtain ⟨G, hGc, hGd⟩ := hK p q hp hpq h hhc hhz
      refine ⟨fun i => if i = n then (fun w => gN n w + G w) else gN i, ?_, ?_⟩
      · intro i
        by_cases hi : i = n
        · simp only [hi, if_true]
          exact cochain_add (hgc n) hGc
        · simp only [hi, if_false]; exact hgc i
      · intro r hr w
        by_cases hrn : r = n
        · subst hrn
          unfold PhiN
          rw [Finset.sum_range_succ']
          have e1 : ∀ j ∈ Finset.range r, barCoboundary K A.dim (muN D (j + 1))
              ((fun i => if i = r then (fun w => gN r w + G w) else gN i) (r - (j + 1))) w =
              barCoboundary K A.dim (muN D (j + 1)) (gN (r - (j + 1))) w := by
            intro j hj
            rw [Finset.mem_range] at hj
            have : r - (j + 1) ≠ r := by omega
            simp only [this, if_false]
          rw [Finset.sum_congr rfl e1]
          simp only [Nat.sub_zero, if_true]
          rw [bc_add, mu0, hGd]
          have := hgΦ
          show _ + (_ + (extN f r w - PhiN D gN r w)) = _
          unfold PhiN
          rw [Finset.sum_range_succ' _ r, mu0]
          simp only [Nat.sub_zero]
          ring
        · have hr' : r < n := by omega
          rw [← hgΦ r hr' w]
          unfold PhiN
          apply Finset.sum_congr rfl
          intro j hj
          rw [Finset.mem_range] at hj
          have : r - j ≠ n := by omega
          simp only [this, if_false]
  obtain ⟨gN, hgc, hgΦ⟩ := key (m + 1) le_rfl
  refine ⟨fun r => gN r.val, fun r => hgc r.val, ?_⟩
  intro r w
  rw [dbc_eq, extN_eq f r, ← hgΦ r.val r.isLt w]
  unfold PhiN
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  apply congrArg (fun F => barCoboundary K A.dim (muN D j) F w)
  have h' : r.val - j < m + 1 := by have := r.isLt; omega
  simp only [extN, h', dif_pos]

end

section
variable {K : FieldS}

noncomputable def interp (K : FieldS) (t : K.Carrier) : Option Nat → K.Carrier
  | none => 0
  | some k => t ^ k

def omul : Option Nat → Option Nat → Option Nat
  | some a, some b => some (a + b)
  | _, _ => none

theorem interp_omul (t : K.Carrier) (x y : Option Nat) :
    interp K t (omul x y) = interp K t x * interp K t y := by
  cases x <;> cases y <;> simp [omul, interp, pow_add]

theorem interp_ite (t : K.Carrier) (P : Prop) [Decidable P] (x : Option Nat) :
    interp K t (if P then x else none) = if P then interp K t x else 0 := by
  split_ifs <;> simp [interp]

noncomputable def monoCoeff (K : FieldS) (t : K.Carrier) (dim : Nat → Nat) (cl : Nat → Nat)
    (Tc : Nat → Nat → Nat → Nat → Nat) (κc : Nat → Nat → Nat → Nat → Option Nat) :
    ∀ d1 d2 : Nat, Fin (dim d1) → Fin (dim d2) → Fin (dim (d1 + d2)) → K.Carrier :=
  fun d1 d2 a b c => if c.val = Tc (cl d1) (cl d2) a.val b.val then
    interp K t (κc (cl d1) (cl d2) a.val b.val) else 0

theorem sum_ind {n : Nat} (T : Nat) (hT : T < n) (k : K.Carrier) (G : Fin n → K.Carrier) :
    ∑ x : Fin n, (if x.val = T then k else 0) * G x = k * G ⟨T, hT⟩ := by
  rw [Finset.sum_eq_single ⟨T, hT⟩]
  · simp
  · intro x _ hx
    have : x.val ≠ T := fun h => hx (Fin.ext h)
    simp [this]
  · simp

theorem mono_assoc (t : K.Carrier) (dim dimC cl : Nat → Nat) (Tc : Nat → Nat → Nat → Nat → Nat)
    (κc : Nat → Nat → Nat → Nat → Option Nat) (hdim : ∀ d, dim d = dimC (cl d))
    (hcl : ∀ d1 d2, cl (d1 + d2) = cl (cl d1 + cl d2)) (N : Nat) (hN : ∀ d, cl d < N)
    (hcheck : ∀ c1 < N, ∀ c2 < N, ∀ c3 < N, ∀ a < dimC c1, ∀ b < dimC c2, ∀ c < dimC c3,
      Tc c1 c2 a b < dimC (cl (c1 + c2)) ∧ Tc c2 c3 b c < dimC (cl (c2 + c3)) ∧
      ∀ e < dimC (cl (cl (c1 + c2) + c3)),
        omul (κc c1 c2 a b) (if e = Tc (cl (c1 + c2)) c3 (Tc c1 c2 a b) c then
          κc (cl (c1 + c2)) c3 (Tc c1 c2 a b) c else none) =
        omul (κc c2 c3 b c) (if e = Tc c1 (cl (c2 + c3)) a (Tc c2 c3 b c) then
          κc c1 (cl (c2 + c3)) a (Tc c2 c3 b c) else none))
    (d1 d2 d3 : Nat) (a : Fin (dim d1)) (b : Fin (dim d2)) (c : Fin (dim d3))
    (e : Fin (dim (d1 + d2 + d3))) :
    kSum K (fun x : Fin (dim (d1 + d2)) =>
      K.mul (monoCoeff K t dim cl Tc κc d1 d2 a b x) (monoCoeff K t dim cl Tc κc (d1 + d2) d3 x c e)) =
    kSum K (fun y : Fin (dim (d2 + d3)) =>
      K.mul (monoCoeff K t dim cl Tc κc d2 d3 b c y)
        (monoCoeff K t dim cl Tc κc d1 (d2 + d3) a y
          ⟨e.val, by rw [← Nat.add_assoc]; exact e.isLt⟩)) := by
  have ha := lt_of_lt_of_eq a.isLt (hdim d1)
  have hb := lt_of_lt_of_eq b.isLt (hdim d2)
  have hc := lt_of_lt_of_eq c.isLt (hdim d3)
  have he := lt_of_lt_of_eq e.isLt (hdim (d1 + d2 + d3))
  obtain ⟨h1, h2, h3⟩ := hcheck (cl d1) (hN d1) (cl d2) (hN d2) (cl d3) (hN d3) a.val ha b.val hb
    c.val hc
  simp only [kSum_eq, kmul]
  unfold monoCoeff
  rw [sum_ind _ (lt_of_lt_of_eq h1 (by rw [← hcl, ← hdim])),
    sum_ind _ (lt_of_lt_of_eq h2 (by rw [← hcl, ← hdim]))]
  dsimp only
  simp only [hcl d1 d2, hcl d2 d3]
  have he' : e.val < dimC (cl (cl (cl d1 + cl d2) + cl d3)) := by
    have h4 : cl (cl (cl d1 + cl d2) + cl d3) = cl (d1 + d2 + d3) := by
      rw [← hcl d1 d2, ← hcl]
    rw [h4]; exact he
  have := congrArg (interp K t) (h3 e.val he')
  rw [interp_omul, interp_omul, interp_ite, interp_ite] at this
  exact this

def clamp (d : Nat) : Nat := min d 3

theorem clamp_add (d1 d2 : Nat) : clamp (d1 + d2) = clamp (clamp d1 + clamp d2) := by
  unfold clamp; omega

theorem clamp_lt (d : Nat) : clamp d < 4 := by unfold clamp; omega

def dimC0 (c : Nat) : Nat := if c = 0 then 1 else 2

def dimCt (c : Nat) : Nat := if c = 0 then 1 else if c ≤ 2 then 2 else 1

theorem a0Dim_eq (d : Nat) : a0Dim d = dimC0 (clamp d) := by
  rcases d with _ | d
  · rfl
  · simp [a0Dim, dimC0, clamp]

theorem atDim_eq (d : Nat) : atDim d = dimCt (clamp d) := by
  rcases d with _ | _ | _ | d
  · rfl
  · rfl
  · rfl
  · simp [atDim, dimCt, clamp]

def Tc0 (c1 c2 a b : Nat) : Nat := if c1 = 0 then b else if c2 = 0 then a else b

def kc0 (c1 c2 a _b : Nat) : Option Nat :=
  if c1 = 0 then some 0 else if c2 = 0 then some 0 else if a = 1 then some 0 else none

def isY (c i : Nat) : Prop := ((c = 1 ∨ c = 2) ∧ i = 1) ∨ (c = 3 ∧ i = 0)

instance (c i : Nat) : Decidable (isY c i) := by unfold isY; infer_instance

def Yidx (c : Nat) : Nat := if c ≤ 2 then 1 else 0

def Tct (c1 c2 a b : Nat) : Nat :=
  if c1 = 0 then b else if c2 = 0 then a else
  if isY c1 a ∧ isY c2 b then Yidx (clamp (c1 + c2)) else 0

def kct (c1 c2 a b : Nat) : Option Nat :=
  if c1 = 0 then some 0 else if c2 = 0 then some 0 else
  if isY c1 a ∧ isY c2 b then some 0 else
  if c1 = 1 ∧ a = 1 ∧ c2 = 1 ∧ b = 0 then some 0 else
  if c1 = 1 ∧ a = 0 ∧ c2 = 1 ∧ b = 0 then some 1 else none

def chkB (dimC cl : Nat → Nat) (Tc : Nat → Nat → Nat → Nat → Nat)
    (κc : Nat → Nat → Nat → Nat → Option Nat) (N : Nat) : Bool :=
  (List.range N).all fun c1 => (List.range N).all fun c2 => (List.range N).all fun c3 =>
  (List.range (dimC c1)).all fun a => (List.range (dimC c2)).all fun b =>
  (List.range (dimC c3)).all fun c =>
  decide (Tc c1 c2 a b < dimC (cl (c1 + c2))) && decide (Tc c2 c3 b c < dimC (cl (c2 + c3))) &&
  (List.range (dimC (cl (cl (c1 + c2) + c3)))).all fun e =>
    decide (omul (κc c1 c2 a b) (if e = Tc (cl (c1 + c2)) c3 (Tc c1 c2 a b) c then
          κc (cl (c1 + c2)) c3 (Tc c1 c2 a b) c else none) =
        omul (κc c2 c3 b c) (if e = Tc c1 (cl (c2 + c3)) a (Tc c2 c3 b c) then
          κc c1 (cl (c2 + c3)) a (Tc c2 c3 b c) else none))

theorem chkB_spec {dimC cl : Nat → Nat} {Tc : Nat → Nat → Nat → Nat → Nat}
    {κc : Nat → Nat → Nat → Nat → Option Nat} {N : Nat} (h : chkB dimC cl Tc κc N = true) :
    ∀ c1 < N, ∀ c2 < N, ∀ c3 < N, ∀ a < dimC c1, ∀ b < dimC c2, ∀ c < dimC c3,
      Tc c1 c2 a b < dimC (cl (c1 + c2)) ∧ Tc c2 c3 b c < dimC (cl (c2 + c3)) ∧
      ∀ e < dimC (cl (cl (c1 + c2) + c3)),
        omul (κc c1 c2 a b) (if e = Tc (cl (c1 + c2)) c3 (Tc c1 c2 a b) c then
          κc (cl (c1 + c2)) c3 (Tc c1 c2 a b) c else none) =
        omul (κc c2 c3 b c) (if e = Tc c1 (cl (c2 + c3)) a (Tc c2 c3 b c) then
          κc c1 (cl (c2 + c3)) a (Tc c2 c3 b c) else none) := by
  simp only [chkB, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at h
  intro c1 h1 c2 h2 c3 h3 a ha b hb c hc
  obtain ⟨⟨x, y⟩, z⟩ := h c1 h1 c2 h2 c3 h3 a ha b hb c hc
  exact ⟨x, y, z⟩

theorem check0 : chkB dimC0 clamp Tc0 kc0 4 = true := by decide

theorem checkt : chkB dimCt clamp Tct kct 4 = true := by decide

noncomputable def mu0 (K : FieldS) : Mu K a0Dim := monoCoeff K 1 a0Dim clamp Tc0 kc0

noncomputable def mutt (K : FieldS) (t : K.Carrier) : Mu K atDim :=
  monoCoeff K t atDim clamp Tct kct

noncomputable def A0 (K : FieldS) : LocFinGradedAlg K where
  dim := a0Dim
  dim_zero := rfl
  mulCoeff := mu0 K
  assoc := mono_assoc 1 a0Dim dimC0 clamp Tc0 kc0 a0Dim_eq clamp_add 4 clamp_lt (chkB_spec check0)

noncomputable def At (K : FieldS) (t : K.Carrier) : LocFinGradedAlg K where
  dim := atDim
  dim_zero := rfl
  mulCoeff := mutt K t
  assoc := mono_assoc t atDim dimCt clamp Tct kct atDim_eq clamp_add 4 clamp_lt (chkB_spec checkt)

end

section
variable {K : FieldS}

theorem a0Dim_pos {d : Nat} (h : 0 < d) : a0Dim d = 2 := by
  cases d with
  | zero => omega
  | succ n => rfl

def a0c {d d' : Nat} (hd : 0 < d) (hd' : 0 < d') (b : Fin (a0Dim d)) : Fin (a0Dim d') :=
  ⟨b.val, by rw [a0Dim_pos hd']; exact lt_of_lt_of_eq b.isLt (a0Dim_pos hd)⟩

theorem cons_cast {dim : Nat → Nat} {d d' : Nat} (h : d = d') (hd : 0 < d) (hd' : 0 < d')
    (b : Fin (dim d)) (b' : Fin (dim d')) (hb : b.val = b'.val) (r : PosWord dim) :
    PosWord.cons d hd b r = PosWord.cons d' hd' b' r := by
  subst h
  rw [Fin.ext hb]

theorem A0sum (d1 d2 : Nat) (h1 : 0 < d1) (h2 : 0 < d2) (b1 : Fin (a0Dim d1))
    (b2 : Fin (a0Dim d2)) (F : Fin (a0Dim (d1 + d2)) → K.Carrier) :
    ∑ c, (mu0 K) d1 d2 b1 b2 c * F c =
      if b1.val = 1 then F (a0c h2 (by omega) b2) else 0 := by
  unfold mu0 monoCoeff
  have hc1 : clamp d1 ≠ 0 := by unfold clamp; omega
  have hc2 : clamp d2 ≠ 0 := by unfold clamp; omega
  simp only [Tc0, kc0, hc1, hc2, if_false]
  rw [sum_ind b2.val (lt_of_lt_of_eq (lt_of_lt_of_eq b2.isLt (a0Dim_pos h2))
    (a0Dim_pos (by omega)).symm)]
  by_cases hb : b1.val = 1
  · simp only [hb, if_true, interp, pow_zero, one_mul]; rfl
  · simp [hb, interp]

def Y1 : Fin (a0Dim 1) := ⟨1, by decide⟩
def X1 : Fin (a0Dim 1) := ⟨0, by decide⟩

noncomputable def sH (f : PosWord a0Dim → K.Carrier) : PosWord a0Dim → K.Carrier
  | .nil => 0
  | .cons d hd b r => if h : 2 ≤ d then
      f (.cons 1 Nat.one_pos Y1 (.cons (d - 1) (by omega) (a0c hd (by omega) b) r)) else 0

theorem sH_big (f : PosWord a0Dim → K.Carrier) (d : Nat) (hd : 0 < d) (h : 2 ≤ d)
    (b : Fin (a0Dim d)) (r : PosWord a0Dim) :
    sH f (.cons d hd b r) =
      f (.cons 1 Nat.one_pos Y1 (.cons (d - 1) (by omega) (a0c hd (by omega) b) r)) := by
  simp only [sH, dif_pos h]

theorem sH_one (f : PosWord a0Dim → K.Carrier) (hd : 0 < 1) (b : Fin (a0Dim 1))
    (r : PosWord a0Dim) : sH f (.cons 1 hd b r) = 0 := by
  simp [sH]

theorem L1 (f : PosWord a0Dim → K.Carrier) (d : Nat) (hd : 0 < d) (h : 2 ≤ d)
    (b : Fin (a0Dim d)) (r : PosWord a0Dim) :
    barCoboundary K a0Dim (mu0 K) (sH f) (.cons d hd b r) +
      sH (barCoboundary K a0Dim (mu0 K) f) (.cons d hd b r) = f (.cons d hd b r) := by
  rw [sH_big _ _ _ h]
  cases r with
  | nil =>
    rw [bc_one, zero_add, bc_cons2, A0sum 1 (d - 1) Nat.one_pos (by omega), bc_one, sub_zero]
    simp only [Y1, if_true]
    apply congrArg f
    apply cons_cast <;> first | omega | rfl
  | cons d2 hd2 b2 r' =>
    rw [bc_cons2 _ (sH f), A0sum d d2 hd hd2, sH_big f (d + d2) (by omega) (by omega)]
    rw [bc_cons2 _ f, A0sum 1 (d - 1) Nat.one_pos (by omega)]
    rw [bc_cons2 _ (fun t => f (.cons 1 Nat.one_pos Y1 t)), A0sum (d - 1) d2 (by omega) hd2]
    have e1 : (fun t => sH f (.cons d hd b t)) = fun t => f (.cons 1 Nat.one_pos Y1
        (.cons (d - 1) (by omega) (a0c hd (by omega) b) t)) := by
      funext t; exact sH_big _ _ _ h _ _
    rw [e1]
    have e2 : f (.cons 1 Nat.one_pos Y1 (.cons (d + d2 - 1) (by omega)
        (a0c (by omega : 0 < d + d2) (by omega : 0 < d + d2 - 1)
          (a0c hd2 (by omega : 0 < d + d2) b2)) r')) =
        f (.cons 1 Nat.one_pos Y1 (.cons (d - 1 + d2) (by omega)
        (a0c hd2 (by omega : 0 < d - 1 + d2) b2) r')) := by
      apply congrArg f; apply congrArg; apply cons_cast <;> first | omega | rfl
    have e3 : f (.cons (1 + (d - 1)) (by omega) (a0c (by omega : 0 < d - 1)
        (by omega : 0 < 1 + (d - 1)) (a0c hd (by omega : 0 < d - 1) b))
        (.cons d2 hd2 b2 r')) = f (.cons d hd b (.cons d2 hd2 b2 r')) := by
      apply congrArg f; apply cons_cast <;> first | omega | rfl
    have e4 : (a0c hd (by omega : 0 < d - 1) b).val = b.val := rfl
    have e5 : Y1.val = 1 := rfl
    rw [if_pos e5, e3, e4]
    split_ifs
    · rw [e2]; ring
    · ring

theorem L2 (f : PosWord a0Dim → K.Carrier) (hd : 0 < 1) (b : Fin (a0Dim 1)) (hb : b.val = 1)
    (d2 : Nat) (hd2 : 0 < d2) (b2 : Fin (a0Dim d2)) (r : PosWord a0Dim) :
    barCoboundary K a0Dim (mu0 K) (sH f) (.cons 1 hd b (.cons d2 hd2 b2 r)) =
      f (.cons 1 hd b (.cons d2 hd2 b2 r)) := by
  rw [bc_cons2, A0sum 1 d2 hd hd2, if_pos hb, sH_big f (1 + d2) (by omega) (by omega)]
  have e1 : (fun t => sH f (.cons 1 hd b t)) = fun _ => 0 := by
    funext t; exact sH_one _ _ _ _
  rw [e1, bc_zero, sub_zero]
  apply congrArg f
  have hb' : b = Y1 := Fin.ext hb
  subst hb'
  apply congrArg
  apply cons_cast <;> first | omega | rfl

theorem L3 (f : PosWord a0Dim → K.Carrier) (hd : 0 < 1) (b : Fin (a0Dim 1)) (hb : b.val = 0)
    (u : PosWord a0Dim) : barCoboundary K a0Dim (mu0 K) (sH f) (.cons 1 hd b u) = 0 := by
  cases u with
  | nil => exact bc_one _ _ _ _ _
  | cons d2 hd2 b2 r =>
    rw [bc_cons2, A0sum 1 d2 hd hd2, if_neg (by omega)]
    have e1 : (fun t => sH f (.cons 1 hd b t)) = fun _ => 0 := by
      funext t; exact sH_one _ _ _ _
    rw [e1, bc_zero, sub_zero]

end

section
variable {K : FieldS}

theorem len_le_deg {dim : Nat → Nat} (w : PosWord dim) : w.len ≤ w.deg := by
  induction w with
  | nil => simp [PosWord.len, PosWord.deg]
  | cons d hd b r ih => simp only [PosWord.len, PosWord.deg]; omega

noncomputable def Gx (g : PosWord a0Dim → K.Carrier) : PosWord a0Dim → K.Carrier
  | .nil => 0
  | .cons d _ b u => if d = 1 ∧ b.val = 0 then -g u else 0

theorem Gx_other (g : PosWord a0Dim → K.Carrier) (d : Nat) (hd : 0 < d) (b : Fin (a0Dim d))
    (u : PosWord a0Dim) (h : ¬ (d = 1 ∧ b.val = 0)) :
    barCoboundary K a0Dim (mu0 K) (Gx g) (.cons d hd b u) = 0 := by
  cases u with
  | nil => exact bc_one _ _ _ _ _
  | cons d2 hd2 b2 r =>
    rw [bc_cons2]
    have e1 : (fun t => Gx g (.cons d hd b t)) = fun _ => 0 := by
      funext t; simp [Gx, h]
    rw [e1, bc_zero, sub_zero]
    apply Finset.sum_eq_zero
    intro c _
    have : ¬ (d + d2 = 1 ∧ c.val = 0) := by omega
    simp [Gx, this]

theorem Gx_X (g : PosWord a0Dim → K.Carrier) (hd : 0 < 1) (b : Fin (a0Dim 1)) (hb : b.val = 0)
    (d2 : Nat) (hd2 : 0 < d2) (b2 : Fin (a0Dim d2)) (r : PosWord a0Dim) :
    barCoboundary K a0Dim (mu0 K) (Gx g) (.cons 1 hd b (.cons d2 hd2 b2 r)) =
      barCoboundary K a0Dim (mu0 K) g (.cons d2 hd2 b2 r) := by
  rw [bc_cons2, A0sum 1 d2 hd hd2, if_neg (by omega), zero_sub]
  have e1 : (fun t => Gx g (.cons 1 hd b t)) = fun t => (-1) * g t := by
    funext t; simp [Gx, hb]
  rw [e1, bc_smul]; ring

theorem a0_step (p q : Nat) (hpq : p + 1 ≠ q) (f : PosWord a0Dim → K.Carrier)
    (hf : IsCochain K a0Dim (p + 1) q f)
    (hcoc : ∀ w, barCoboundary K a0Dim (mu0 K) f w = 0) (g : PosWord a0Dim → K.Carrier)
    (hgc : IsCochain K a0Dim (p - 1) (q - 1) g) (hg0 : p = 0 → ∀ u, g u = 0)
    (hgd : ∀ u, barCoboundary K a0Dim (mu0 K) g u = f (.cons 1 Nat.one_pos X1 u)) (hq : 1 ≤ q) :
    ∃ g', IsCochain K a0Dim p q g' ∧ ∀ w, barCoboundary K a0Dim (mu0 K) g' w = f w := by
  refine ⟨fun w => sH f w + Gx g w, ?_, ?_⟩
  · intro w hw
    show sH f w + Gx g w = 0
    have h1 : sH f w = 0 := by
      cases w with
      | nil => rfl
      | cons d hd b r =>
        by_cases h : 2 ≤ d
        · rw [sH_big _ _ _ h]
          apply hf
          simp only [PosWord.len, PosWord.deg] at hw ⊢
          omega
        · simp [sH, h]
    have h2 : Gx g w = 0 := by
      cases w with
      | nil => rfl
      | cons d hd b u =>
        by_cases hx : d = 1 ∧ b.val = 0
        · simp only [Gx, hx, and_self, if_true, neg_eq_zero]
          by_cases hp : p = 0
          · exact hg0 hp u
          · apply hgc
            simp only [PosWord.len, PosWord.deg] at hw ⊢
            omega
        · simp [Gx, hx]
    rw [h1, h2, add_zero]
  · have hsH0 : ∀ w', sH (barCoboundary K a0Dim (mu0 K) f) w' = 0 := by
      intro w'
      cases w' with
      | nil => rfl
      | cons d hd b r =>
        by_cases h : 2 ≤ d
        · rw [sH_big _ _ _ h]; exact hcoc _
        · simp [sH, h]
    intro w
    rw [bc_add]
    cases w with
    | nil =>
      rw [bc_nil, bc_nil, add_zero]
      exact (hf _ (Or.inl (by simp [PosWord.len]))).symm
    | cons d hd b u =>
      by_cases h2 : 2 ≤ d
      · have := L1 f d hd h2 b u
        rw [hsH0, add_zero] at this
        rw [this, Gx_other _ _ _ _ _ (by omega), add_zero]
      · obtain rfl : d = 1 := by omega
        have hb2 := lt_of_lt_of_eq b.isLt (show a0Dim 1 = 2 from rfl)
        by_cases hb : b.val = 1
        · rw [Gx_other _ _ _ _ _ (by omega), add_zero]
          cases u with
          | nil =>
            rw [bc_one]; symm; apply hf
            simp only [PosWord.len, PosWord.deg]
            omega
          | cons d2 hd2 b2 r => exact L2 f hd b hb d2 hd2 b2 r
        · have hb0 : b.val = 0 := by omega
          rw [L3 f hd b hb0, zero_add]
          cases u with
          | nil =>
            rw [bc_one]; symm; apply hf
            simp only [PosWord.len, PosWord.deg]
            omega
          | cons d2 hd2 b2 r =>
            rw [Gx_X _ hd b hb0, hgd]
            have : b = X1 := Fin.ext hb0
            subst this
            rfl

theorem a0_koszul : ∀ p q : Nat, p + 1 ≠ q → ∀ f : PosWord a0Dim → K.Carrier,
    IsCochain K a0Dim (p + 1) q f → (∀ w, barCoboundary K a0Dim (mu0 K) f w = 0) →
    ∃ g, IsCochain K a0Dim p q g ∧ ∀ w, barCoboundary K a0Dim (mu0 K) g w = f w := by
  intro p
  induction p with
  | zero =>
    intro q hpq f hf hcoc
    by_cases hq : q = 0
    · subst hq
      refine ⟨fun _ => 0, fun _ _ => rfl, fun w => ?_⟩
      rw [bc_zero]; symm; apply hf
      have := len_le_deg w
      omega
    · apply a0_step 0 q hpq f hf hcoc (fun _ => 0) (fun _ _ => rfl) (fun _ _ => rfl) _ (by omega)
      intro u
      rw [bc_zero]; symm; apply hf
      cases u with
      | nil => right; simp only [PosWord.deg]; omega
      | cons d hd b r => left; simp only [PosWord.len]; omega
  | succ p ih =>
    intro q hpq f hf hcoc
    by_cases hq : q = 0
    · subst hq
      refine ⟨fun _ => 0, fun _ _ => rfl, fun w => ?_⟩
      rw [bc_zero]; symm; apply hf
      have := len_le_deg w
      omega
    · have hfc : IsCochain K a0Dim (p + 1) (q - 1) (fun u => f (.cons 1 Nat.one_pos X1 u)) := by
        intro u hu
        apply hf
        simp only [PosWord.len, PosWord.deg]
        omega
      have hfz : ∀ u, barCoboundary K a0Dim (mu0 K) (fun u => f (.cons 1 Nat.one_pos X1 u)) u = 0 := by
        intro u
        cases u with
        | nil => exact bc_nil _ _
        | cons d2 hd2 b2 r =>
          have := hcoc (.cons 1 Nat.one_pos X1 (.cons d2 hd2 b2 r))
          rw [bc_cons2, A0sum 1 d2 Nat.one_pos hd2, if_neg (by decide), zero_sub, neg_eq_zero] at this
          exact this
      obtain ⟨g, hgc, hgd⟩ := ih (q - 1) (by omega) _ hfc hfz
      exact a0_step (p + 1) q hpq f hf hcoc g hgc (fun h => absurd h (by omega)) hgd (by omega)

end

section
variable {K : FieldS}

theorem mono_sum (t : K.Carrier) (dim cl : Nat → Nat) (Tc : Nat → Nat → Nat → Nat → Nat)
    (κc : Nat → Nat → Nat → Nat → Option Nat) (d1 d2 : Nat) (a : Fin (dim d1)) (b : Fin (dim d2))
    (hT : Tc (cl d1) (cl d2) a.val b.val < dim (d1 + d2)) (F : Fin (dim (d1 + d2)) → K.Carrier) :
    ∑ x, monoCoeff K t dim cl Tc κc d1 d2 a b x * F x =
      interp K t (κc (cl d1) (cl d2) a.val b.val) * F ⟨_, hT⟩ := by
  unfold monoCoeff
  exact sum_ind _ hT _ _

noncomputable def wt (t : K.Carrier) (d1 a d2 b d3 c : Nat) : K.Carrier :=
  if d1 = 1 ∧ a = 0 ∧ d2 = 2 ∧ b = 0 ∧ d3 = 1 ∧ c = 0 then t else
  if d1 = 1 ∧ a = 0 ∧ d2 = 1 ∧ b = 1 ∧ d3 = 2 ∧ c = 0 then 1 else
  if d1 = 1 ∧ a = 0 ∧ d2 = 2 ∧ b = 1 ∧ d3 = 1 ∧ c = 0 then 1 else
  if d1 = 1 ∧ a = 1 ∧ d2 = 2 ∧ b = 0 ∧ d3 = 1 ∧ c = 0 then 1 else
  if d1 = 2 ∧ a = 0 ∧ d2 = 1 ∧ b = 0 ∧ d3 = 1 ∧ c = 0 then t else
  if d1 = 2 ∧ a = 1 ∧ d2 = 1 ∧ b = 0 ∧ d3 = 1 ∧ c = 0 then 1 else 0

noncomputable def fA (t : K.Carrier) : PosWord atDim → K.Carrier
  | .cons d1 _ a (.cons d2 _ b (.cons d3 _ c .nil)) => wt t d1 a.val d2 b.val d3 c.val
  | _ => 0

theorem fA_cochain (t : K.Carrier) : IsCochain K atDim 3 4 (fA t) := by
  intro w hw
  match w with
  | .nil => rfl
  | .cons _ _ _ .nil => rfl
  | .cons _ _ _ (.cons _ _ _ .nil) => rfl
  | .cons _ _ _ (.cons _ _ _ (.cons _ _ _ (.cons _ _ _ _))) => rfl
  | .cons d1 _ a (.cons d2 _ b (.cons d3 _ c .nil)) =>
    simp only [PosWord.len, PosWord.deg] at hw
    show wt t d1 a.val d2 b.val d3 c.val = 0
    unfold wt
    split_ifs <;> first | rfl | omega

theorem at_bound (c1 c2 a b : Nat) (h1 : c1 < 4) (h2 : c2 < 4) (ha : a < dimCt c1)
    (hb : b < dimCt c2) : Tct c1 c2 a b < dimCt (clamp (c1 + c2)) :=
  ((chkB_spec checkt) c1 h1 c2 h2 0 (by omega) a ha b hb 0 (by decide)).1

theorem fA_cocycle (t : K.Carrier) (w : PosWord atDim) :
    barCoboundary K atDim (mutt K t) (fA t) w = 0 := by
  by_cases hw : w.len = 4 ∧ w.deg = 4
  · obtain ⟨hl, hd⟩ := hw
    match w with
    | .cons d1 h1 a (.cons d2 h2 b (.cons d3 h3 c (.cons d4 h4 e .nil))) =>
      simp only [PosWord.len, PosWord.deg] at hl hd
      obtain rfl : d1 = 1 := by omega
      obtain rfl : d2 = 1 := by omega
      obtain rfl : d3 = 1 := by omega
      obtain rfl : d4 = 1 := by omega
      rw [bc_cons2, bc_cons2, bc_cons2, bc_one, sub_zero]
      unfold mutt
      rw [mono_sum, mono_sum, mono_sum]
      all_goals try (exact at_bound _ _ _ _ (by decide) (by decide) a.isLt b.isLt)
      all_goals try (exact at_bound _ _ _ _ (by decide) (by decide) b.isLt c.isLt)
      all_goals try (exact at_bound _ _ _ _ (by decide) (by decide) c.isLt e.isLt)
      obtain ⟨a, ha⟩ := a
      obtain ⟨b, hb⟩ := b
      obtain ⟨c, hc⟩ := c
      obtain ⟨e, he⟩ := e
      change a < 2 at ha
      change b < 2 at hb
      change c < 2 at hc
      change e < 2 at he
      simp only [fA]
      interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases e <;>
        simp [wt, Tct, kct, clamp, isY, Yidx, interp]
  · rw [not_and_or] at hw
    exact bc_cochain (mutt K t) (fA_cochain t) w (by simpa using hw)

end


noncomputable instance rU {K : FieldS} (U : AssocAlg K) : Ring U.Carrier :=
  @Ring.ofMinimalAxioms U.Carrier ⟨U.add⟩ ⟨U.mul⟩ ⟨U.neg⟩ ⟨U.zero⟩ ⟨U.one⟩ U.add_assoc U.zero_add
    (fun a => by
      show U.add (U.neg a) a = U.zero
      rw [U.add_comm]; exact U.add_neg_cancel a) U.mul_assoc U.one_mul U.mul_one U.left_distrib
    U.right_distrib

noncomputable instance smU {K : FieldS} (U : AssocAlg K) : SMul K.Carrier U.Carrier := ⟨U.smul⟩

noncomputable instance mU {K : FieldS} (U : AssocAlg K) : Module K.Carrier U.Carrier :=
  Module.ofMinimalAxioms U.smul_add U.add_smul U.mul_smul U.one_smul

section
variable {K : FieldS} {U : AssocAlg K}
@[simp] theorem uadd (a b : U.Carrier) : U.add a b = a + b := rfl
@[simp] theorem umul (a b : U.Carrier) : U.mul a b = a * b := rfl
@[simp] theorem uzero : U.zero = (0 : U.Carrier) := rfl
@[simp] theorem uone : U.one = (1 : U.Carrier) := rfl
@[simp] theorem usmul (c : K.Carrier) (a : U.Carrier) : U.smul c a = c • a := rfl

theorem smul_mulL (c : K.Carrier) (x y : U.Carrier) : (c • x) * y = c • (x * y) :=
  U.smul_mul_left c x y
theorem smul_mulR (c : K.Carrier) (x y : U.Carrier) : x * (c • y) = c • (x * y) :=
  U.smul_mul_right c x y

theorem algSum_eq : ∀ {n : Nat} (f : Fin n → U.Carrier), algSum K U f = ∑ i, f i
  | 0, _ => rfl
  | n + 1, f => by
    rw [Fin.sum_univ_castSucc, ← algSum_eq]; rfl

theorem eval1_eq {n : Nat} (gen : Fin n → U.Carrier) (v : Fin n → K.Carrier) :
    eval1 K U gen v = ∑ i, v i • gen i := by
  unfold eval1; rw [algSum_eq]; rfl

theorem eval2_eq {n : Nat} (gen : Fin n → U.Carrier) (M : Fin n → Fin n → K.Carrier) :
    eval2 K U gen M = ∑ i, ∑ j, M i j • (gen i * gen j) := by
  unfold eval2; rw [algSum_eq]; simp only [algSum_eq]; rfl

theorem eval3L_eq {n : Nat} (gen : Fin n → U.Carrier) (T : Fin n → Fin n → Fin n → K.Carrier) :
    eval3L K U gen T = ∑ k, eval2 K U gen (fun i j => T i j k) * gen k := by
  unfold eval3L; rw [algSum_eq]; rfl

theorem eval3R_eq {n : Nat} (gen : Fin n → U.Carrier) (T : Fin n → Fin n → Fin n → K.Carrier) :
    eval3R K U gen T = ∑ i, gen i * eval2 K U gen (fun j k => T i j k) := by
  unfold eval3R; rw [algSum_eq]; rfl

theorem p4 (n : Nat) (R : (Fin n → Fin n → K.Carrier) → Prop)
    (α : (Fin n → Fin n → K.Carrier) → (Fin n → K.Carrier))
    (β : (Fin n → Fin n → K.Carrier) → K.Carrier) (gen : Fin n → U.Carrier)
    (hrel : ∀ M, R M → eval2 K U gen M = U.add (eval1 K U gen (α M)) (U.smul (β M) U.one))
    (hpbw : ∀ (M : Fin n → Fin n → K.Carrier) (v : Fin n → K.Carrier) (c : K.Carrier),
      U.add (eval2 K U gen M) (U.add (eval1 K U gen v) (U.smul c U.one)) = U.zero →
      R M ∧ (∀ i, K.add (v i) (α M i) = K.zero) ∧ K.add c (β M) = K.zero)
    (T : Fin n → Fin n → Fin n → K.Carrier) (hT1 : ∀ k, R (fun i j => T i j k))
    (hT2 : ∀ i, R (fun j k => T i j k)) :
    eval3L K U gen T = eval3R K U gen T ∧
    R (bgAlphaDiff K α T) ∧
    (∀ i, K.add (bgBetaDiff K β T i) (α (bgAlphaDiff K α T) i) = K.zero) ∧
    β (bgAlphaDiff K α T) = K.zero := by
  have hLR : eval3L K U gen T = eval3R K U gen T := by
    rw [eval3L_eq, eval3R_eq]
    simp only [eval2_eq, Finset.sum_mul, Finset.mul_sum, smul_mulL, smul_mulR, mul_assoc]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    exact Finset.sum_comm
  have hL : eval3L K U gen T = ∑ k, ∑ i, α (fun a b => T a b k) i • (gen i * gen k) +
      ∑ k, β (fun a b => T a b k) • gen k := by
    rw [eval3L_eq, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [hrel _ (hT1 k), eval1_eq]
    simp only [uadd, usmul, uone, add_mul, Finset.sum_mul, smul_mulL, one_mul]
  have hR : eval3R K U gen T = ∑ i, ∑ j, α (fun b c => T i b c) j • (gen i * gen j) +
      ∑ i, β (fun b c => T i b c) • gen i := by
    rw [eval3R_eq, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [hrel _ (hT2 i), eval1_eq]
    simp only [uadd, usmul, uone, mul_add, Finset.mul_sum, smul_mulR, mul_one]
  have key : U.add (eval2 K U gen (bgAlphaDiff K α T))
      (U.add (eval1 K U gen (bgBetaDiff K β T)) (U.smul K.zero U.one)) = U.zero := by
    simp only [uadd, usmul, uone, uzero, kzero, zero_smul, add_zero]
    rw [eval2_eq, eval1_eq]
    simp only [bgAlphaDiff, bgBetaDiff, ksub, sub_smul, Finset.sum_sub_distrib]
    have e : ∑ i, ∑ j, α (fun a b => T a b j) i • (gen i * gen j) =
        ∑ k, ∑ i, α (fun a b => T a b k) i • (gen i * gen k) := Finset.sum_comm
    rw [e]
    have := congrArg (fun x => x - eval3R K U gen T) hLR
    simp only [sub_self] at this
    rw [hL, hR] at this
    rw [← this]
    abel
  obtain ⟨h1, h2, h3⟩ := hpbw _ _ _ key
  refine ⟨hLR, h1, h2, ?_⟩
  simpa using h3
end

section
variable {K : FieldS}

theorem at_noncob_aux (t : K.Carrier) (g : PosWord atDim → K.Carrier)
    (hg : ∀ w, barCoboundary K atDim (mutt K t) g w = fA t w) : t = 0 := by
  have := hg ((.cons 1 Nat.one_pos ⟨0, by decide⟩ (.cons 2 (by decide) ⟨0, by decide⟩
    (.cons 1 Nat.one_pos ⟨0, by decide⟩ .nil))) : PosWord atDim)
  rw [bc_cons2, bc_cons2, bc_one, sub_zero] at this
  unfold mutt at this
  rw [mono_sum, mono_sum] at this
  all_goals try (exact at_bound _ _ _ _ (by decide) (by decide) (by decide) (by decide))
  simp [fA, wt, Tct, kct, clamp, isY, Yidx, interp] at this
  exact this.symm

theorem at_noncob (t : K.Carrier) (ht : t ≠ 0) : ¬ IsKoszul K (At K t) := by
  intro h
  obtain ⟨g, _, hg⟩ := h 3 4 (by omega) (by omega) (fA t) (fA_cochain t) (fA_cocycle t)
  exact ht (at_noncob_aux t g hg)

theorem hilb : ¬ ∃ d : Nat → Nat, d 0 = 1 ∧
    hilbertAltSum atDim d 1 = 0 ∧ hilbertAltSum atDim d 2 = 0 ∧
    hilbertAltSum atDim d 3 = 0 ∧ hilbertAltSum atDim d 4 = 0 := by
  rintro ⟨d, h0, h1, h2, h3, h4⟩
  simp [hilbertAltSum, hilbertAltSum.go, atDim] at h1 h2 h3 h4
  omega

theorem a0_isKoszul : IsKoszul K (A0 K) := by
  intro p q hp hpq f hf hcoc
  obtain ⟨p, rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
  exact a0_koszul p q hpq f hf hcoc

theorem a0_facts : (∀ c : Fin (a0Dim 2),
      mu0 K 1 1 ⟨0, by decide⟩ ⟨0, by decide⟩ c = 0 ∧ mu0 K 1 1 ⟨0, by decide⟩ ⟨1, by decide⟩ c = 0) ∧
    mu0 K 1 1 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ = 1 ∧
    mu0 K 1 1 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ = 1 := by
  refine ⟨fun c => ⟨?_, ?_⟩, ?_, ?_⟩ <;>
    simp [mu0, monoCoeff, Tc0, kc0, clamp, interp]

theorem at_facts (t : K.Carrier) :
    mutt K t 1 1 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ = t ∧
    mutt K t 1 1 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ = 0 ∧
    (∀ c : Fin (atDim 2), mutt K t 1 1 ⟨0, by decide⟩ ⟨1, by decide⟩ c = 0) ∧
    mutt K t 1 1 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ = 1 ∧
    mutt K t 1 1 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ = 1 ∧
    (∀ c : Fin (atDim 3), mutt K t 2 1 ⟨1, by decide⟩ ⟨0, by decide⟩ c = 0 ∧
      mutt K t 1 2 ⟨1, by decide⟩ ⟨0, by decide⟩ c = 0) := by
  refine ⟨?_, ?_, fun c => ?_, ?_, ?_, fun c => ⟨?_, ?_⟩⟩ <;>
    simp [mutt, monoCoeff, Tct, kct, clamp, isY, Yidx, interp]

end
end X122420

theorem OMA.solution : type_of% @OMA.S_mo_122420.main := by
  refine ⟨fun K A m D => ⟨fun f r w => X122420.p1a D f r w, X122420.p1b D⟩, ?_, ?_, ?_⟩
  · intro K
    obtain ⟨h1, h2, h3⟩ := X122420.a0_facts (K := K)
    exact ⟨X122420.A0 K, rfl, h1, h2, h3, X122420.a0_isKoszul,
      fun m D => X122420.p1b D X122420.a0_isKoszul⟩
  · intro K t ht
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := X122420.at_facts t
    exact ⟨X122420.At K t, rfl, h1, h2, h3, h4, h5, h6, X122420.at_noncob t ht, X122420.hilb⟩
  · intro K n R α β U gen hrel hpbw T h1 h2
    exact X122420.p4 n R α β gen hrel hpbw T h1 h2
