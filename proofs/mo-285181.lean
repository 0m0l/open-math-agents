import OMAStatements.S_mo_285181
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_285181

namespace OMA.X257H

def toCR {α : Type} (R : CommRingOn α) : CommRing α := by
  letI : Zero α := ⟨R.zero⟩
  letI : One α := ⟨R.one⟩
  letI : Add α := ⟨R.add⟩
  letI : Mul α := ⟨R.mul⟩
  letI : Neg α := ⟨R.neg⟩
  have add_zero' : ∀ a : α, R.add a R.zero = a := fun a => by rw [R.add_comm]; exact R.zero_add a
  have mul_one' : ∀ a : α, R.mul a R.one = a := fun a => by rw [R.mul_comm]; exact R.one_mul a
  have rd : ∀ a b c : α, R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := fun a b c => by
    rw [R.mul_comm, R.left_distrib, R.mul_comm c, R.mul_comm c]
  have mz : ∀ a : α, R.mul a R.zero = R.zero := fun a => by
    have h := R.left_distrib a R.zero R.zero
    rw [R.zero_add] at h
    have h2 := congrArg (fun t => R.add t (R.neg (R.mul a R.zero))) h
    simp only [R.add_neg_cancel, R.add_assoc] at h2
    rw [add_zero'] at h2
    exact h2.symm
  exact
  { zero := R.zero, one := R.one, add := R.add, mul := R.mul, neg := R.neg
    add_assoc := R.add_assoc, zero_add := R.zero_add, add_zero := add_zero', add_comm := R.add_comm
    neg_add_cancel := fun a => (R.add_comm _ _).trans (R.add_neg_cancel a)
    mul_assoc := R.mul_assoc, one_mul := R.one_mul, mul_one := mul_one'
    left_distrib := R.left_distrib, right_distrib := rd
    zero_mul := fun a => (R.mul_comm _ _).trans (mz a), mul_zero := mz, mul_comm := R.mul_comm
    nsmul := nsmulRec, zsmul := zsmulRec
    nsmul_zero := fun _ => rfl, nsmul_succ := fun _ _ => rfl
    zsmul_zero' := fun _ => rfl, zsmul_succ' := fun _ _ => rfl, zsmul_neg' := fun _ _ => rfl }

theorem cr_add {α : Type} (R : CommRingOn α) (a b : α) :
    R.add a b = @HAdd.hAdd α α α (@instHAdd α (toCR R).toAdd) a b := rfl

section IdealLemmas
variable {α : Type} (R : CommRingOn α) (A₀ : SubringOn R) (I : α → Prop)

theorem prod_mono {P Q : α → Prop} (hPQ : ∀ x, P x → Q x) :
    ∀ x, IdealProd R I P x → IdealProd R I Q x := by
  intro x hx
  induction hx with
  | zero => exact IdealProd.zero
  | mul_mem hg hy => exact IdealProd.mul_mem hg (hPQ _ hy)
  | add_mem _ _ ih1 ih2 => exact IdealProd.add_mem ih1 ih2
  | neg_mem _ ih => exact IdealProd.neg_mem ih

theorem pow_zero_mem : ∀ n, IdealPow R A₀ I n R.zero := by
  intro n
  cases n with
  | zero => exact A₀.zero_mem
  | succ n => exact IdealProd.zero

theorem pow_add_mem : ∀ n x y, IdealPow R A₀ I n x → IdealPow R A₀ I n y →
    IdealPow R A₀ I n (R.add x y) := by
  intro n x y hx hy
  cases n with
  | zero => exact A₀.add_mem hx hy
  | succ n => exact IdealProd.add_mem hx hy

theorem pow_neg_mem : ∀ n x, IdealPow R A₀ I n x → IdealPow R A₀ I n (R.neg x) := by
  intro n x hx
  cases n with
  | zero => exact A₀.neg_mem hx
  | succ n => exact IdealProd.neg_mem hx

variable {R A₀ I}

theorem pow_sub_A0 (hI : ∀ x, I x → A₀.mem x) : ∀ n x, IdealPow R A₀ I n x → A₀.mem x := by
  intro n
  induction n with
  | zero => intro x hx; exact hx
  | succ n ih =>
    intro x hx
    induction hx with
    | zero => exact A₀.zero_mem
    | mul_mem hg hy => exact A₀.mul_mem (hI _ hg) (ih _ hy)
    | add_mem _ _ ih1 ih2 => exact A₀.add_mem ih1 ih2
    | neg_mem _ ih1 => exact A₀.neg_mem ih1

theorem pow_absorb : ∀ n x b, IdealPow R A₀ I n x → A₀.mem b → IdealPow R A₀ I n (R.mul b x) := by
  letI := toCR R
  intro n
  induction n with
  | zero => intro x b hx hb; exact A₀.mul_mem hb hx
  | succ n ih =>
    intro x b hx hb
    induction hx with
    | zero =>
      have : R.mul b R.zero = R.zero := by show b * 0 = 0; ring
      rw [this]; exact IdealProd.zero
    | @mul_mem g y hg hy =>
      have : R.mul b (R.mul g y) = R.mul g (R.mul b y) := by show b * (g * y) = g * (b * y); ring
      rw [this]; exact IdealProd.mul_mem hg (ih _ _ hy hb)
    | @add_mem x y _ _ ih1 ih2 =>
      have : R.mul b (R.add x y) = R.add (R.mul b x) (R.mul b y) := by show b * (x + y) = b * x + b * y; ring
      rw [this]; exact IdealProd.add_mem ih1 ih2
    | @neg_mem x _ ih1 =>
      have : R.mul b (R.neg x) = R.neg (R.mul b x) := by show b * (-x) = -(b * x); ring
      rw [this]; exact IdealProd.neg_mem ih1

theorem pow_succ_le (hI : ∀ x, I x → A₀.mem x) : ∀ n x, IdealPow R A₀ I (n+1) x → IdealPow R A₀ I n x := by
  intro n
  induction n with
  | zero => intro x hx; exact pow_sub_A0 hI 1 x hx
  | succ n ih => intro x hx; exact prod_mono R I ih x hx

theorem pow_mono (hI : ∀ x, I x → A₀.mem x) : ∀ m n x, m ≤ n → IdealPow R A₀ I n x → IdealPow R A₀ I m x := by
  intro m n x hmn hx
  induction hmn with
  | refl => exact hx
  | step _ ih => exact ih (pow_succ_le hI _ _ hx)

theorem pow_mul_mem (hI : ∀ x, I x → A₀.mem x) : ∀ n x y, IdealPow R A₀ I n x → IdealPow R A₀ I n y →
    IdealPow R A₀ I n (R.mul x y) := by
  intro n x y hx hy
  have := pow_absorb n x y hx (pow_sub_A0 hI n y hy)
  rwa [R.mul_comm] at this

theorem one_pow_split : ∀ b z, IdealPow R A₀ I b z → IdealProd R A₀.mem (IdealPow R A₀ I b) z := by
  intro b z hz
  have : R.mul R.one z = z := R.one_mul z
  rw [← this]; exact IdealProd.mul_mem A₀.one_mem hz

theorem mul_into_prod (P Q : α → Prop) (g : α) (hg : I g) : ∀ y, IdealProd R P Q y →
    IdealProd R (IdealProd R I P) Q (R.mul g y) := by
  letI := toCR R
  intro y hy
  induction hy with
  | zero =>
    have : R.mul g R.zero = R.zero := by show g * 0 = 0; ring
    rw [this]; exact IdealProd.zero
  | @mul_mem x w hx hw =>
    have : R.mul g (R.mul x w) = R.mul (R.mul g x) w := by show g * (x * w) = g * x * w; ring
    rw [this]; exact IdealProd.mul_mem (IdealProd.mul_mem hg hx) hw
  | @add_mem x y _ _ ih1 ih2 =>
    have : R.mul g (R.add x y) = R.add (R.mul g x) (R.mul g y) := by show g * (x + y) = g * x + g * y; ring
    rw [this]; exact IdealProd.add_mem ih1 ih2
  | @neg_mem x _ ih1 =>
    have : R.mul g (R.neg x) = R.neg (R.mul g x) := by show g * (-x) = -(g * x); ring
    rw [this]; exact IdealProd.neg_mem ih1

theorem pow_split : ∀ a b z, IdealPow R A₀ I (a + b) z →
    IdealProd R (IdealPow R A₀ I a) (IdealPow R A₀ I b) z := by
  intro a
  induction a with
  | zero => intro b z hz; rw [Nat.zero_add] at hz; exact one_pow_split b z hz
  | succ a ih =>
    intro b z hz
    rw [Nat.succ_add] at hz
    induction hz with
    | zero => exact IdealProd.zero
    | @mul_mem g y hg hy => exact mul_into_prod _ _ g hg y (ih b y hy)
    | add_mem _ _ ih1 ih2 => exact IdealProd.add_mem ih1 ih2
    | neg_mem _ ih1 => exact IdealProd.neg_mem ih1

theorem gen_sub_A0 (gens : List α) (hg : ∀ g, g ∈ gens → A₀.mem g) :
    ∀ x, GenIdeal R A₀ gens x → A₀.mem x := by
  intro x hx
  induction hx with
  | zero => exact A₀.zero_mem
  | term a g ha hgm => exact A₀.mul_mem ha (hg g hgm)
  | add _ _ ih1 ih2 => exact A₀.add_mem ih1 ih2
  | neg _ ih1 => exact A₀.neg_mem ih1

theorem gen_mul_left (gens : List α) : ∀ x r, GenIdeal R A₀ gens x → A₀.mem r →
    GenIdeal R A₀ gens (R.mul r x) := by
  letI := toCR R
  intro x r hx hr
  induction hx with
  | zero =>
    have : R.mul r R.zero = R.zero := by show r * 0 = 0; ring
    rw [this]; exact GenIdeal.zero
  | term a g ha hgm =>
    have : R.mul r (R.mul a g) = R.mul (R.mul r a) g := by show r * (a * g) = r * a * g; ring
    rw [this]; exact GenIdeal.term _ _ (A₀.mul_mem hr ha) hgm
  | @add x y _ _ ih1 ih2 =>
    have : R.mul r (R.add x y) = R.add (R.mul r x) (R.mul r y) := by show r * (x + y) = r * x + r * y; ring
    rw [this]; exact GenIdeal.add ih1 ih2
  | @neg x _ ih1 =>
    have : R.mul r (R.neg x) = R.neg (R.mul r x) := by show r * (-x) = -(r * x); ring
    rw [this]; exact GenIdeal.neg ih1

theorem gen_of_mem (gens : List α) (g : α) (hg : g ∈ gens) : GenIdeal R A₀ gens g := by
  have : R.mul R.one g = g := R.one_mul g
  rw [← this]; exact GenIdeal.term _ _ A₀.one_mem hg

end IdealLemmas

section ValLemmas
variable {Γ : Type} (M : ValMonoidOn Γ)

theorem v_lt_irrefl (a : Γ) : ¬ M.lt a a := fun h => ((M.lt_iff a a).mp h).2 rfl
theorem v_le_of_lt {a b : Γ} (h : M.lt a b) : M.le a b := ((M.lt_iff a b).mp h).1
theorem v_lt_of_le_of_lt {a b c : Γ} (h1 : M.le a b) (h2 : M.lt b c) : M.lt a c := by
  rw [M.lt_iff] at h2 ⊢
  refine ⟨M.le_trans h1 h2.1, fun hac => ?_⟩
  subst hac
  exact h2.2 (M.le_antisymm h2.1 h1)
theorem v_lt_of_lt_of_le {a b c : Γ} (h1 : M.lt a b) (h2 : M.le b c) : M.lt a c := by
  rw [M.lt_iff] at h1 ⊢
  refine ⟨M.le_trans h1.1 h2, fun hac => ?_⟩
  subst hac
  exact h1.2 (M.le_antisymm h1.1 h2)
theorem v_lt_trans {a b c : Γ} (h1 : M.lt a b) (h2 : M.lt b c) : M.lt a c :=
  v_lt_of_le_of_lt M (v_le_of_lt M h1) h2
theorem v_not_lt {a b : Γ} (h : ¬ M.lt a b) : M.le b a := by
  rcases M.le_total a b with h1 | h1
  · by_cases hab : a = b
    · subst hab; exact h1
    · exact absurd ((M.lt_iff a b).mpr ⟨h1, hab⟩) h
  · exact h1
theorem v_not_lt_of_le {a b : Γ} (h : M.le b a) : ¬ M.lt a b := fun h2 =>
  v_lt_irrefl M a (v_lt_of_lt_of_le M h2 h)
theorem v_mul_one (a : Γ) : M.mul a M.one = a := by rw [M.mul_comm]; exact M.one_mul a
theorem v_mul_zero (a : Γ) : M.mul a M.zero = M.zero := by rw [M.mul_comm]; exact M.zero_mul a
theorem v_mul_le_mul_right {a b : Γ} (c : Γ) (h : M.le a b) : M.le (M.mul a c) (M.mul b c) := by
  rw [M.mul_comm a, M.mul_comm b]; exact M.mul_le_mul_left c h
theorem v_mul_le_mul {a b c d : Γ} (h1 : M.le a b) (h2 : M.le c d) : M.le (M.mul a c) (M.mul b d) :=
  M.le_trans (v_mul_le_mul_right M c h1) (M.mul_le_mul_left b h2)
theorem v_pos_mul {a b : Γ} (ha : M.lt M.zero a) (hb : M.lt M.zero b) : M.lt M.zero (M.mul a b) := by
  have := M.mul_lt_mul_of_pos_left ha hb
  rwa [v_mul_zero] at this
theorem v_zero_ne_one : M.zero ≠ M.one := ((M.lt_iff _ _).mp M.zero_lt_one).2
theorem v_pos_of_ne {a : Γ} (h : a ≠ M.zero) : M.lt M.zero a :=
  (M.lt_iff _ _).mpr ⟨M.zero_le a, fun e => h e.symm⟩

variable {α : Type} {R : CommRingOn α} {M}

theorem val_neg_one (v : ValuationOn R M) : v.val (R.neg R.one) = M.one := by
  letI := toCR R
  set u := v.val (R.neg R.one) with hu
  have huu : M.mul u u = M.one := by
    rw [hu, ← v.map_mul, ← v.map_one]
    congr 1
    show (-1 : α) * -1 = 1
    ring
  have hu0 : M.lt M.zero u := by
    refine v_pos_of_ne M (fun h => ?_)
    rw [h, M.zero_mul] at huu
    exact v_zero_ne_one M huu
  rcases M.le_total u M.one with h | h
  · by_contra hne
    have hlt : M.lt u M.one := (M.lt_iff _ _).mpr ⟨h, hne⟩
    have := M.mul_lt_mul_of_pos_left hu0 hlt
    rw [huu, v_mul_one] at this
    exact v_lt_irrefl M _ (v_lt_trans M this hlt)
  · by_contra hne
    have hlt : M.lt M.one u := (M.lt_iff _ _).mpr ⟨h, fun e => hne e.symm⟩
    have := M.mul_lt_mul_of_pos_left hu0 hlt
    rw [huu, v_mul_one] at this
    exact v_lt_irrefl M _ (v_lt_trans M this hlt)

theorem val_neg (v : ValuationOn R M) (x : α) : v.val (R.neg x) = v.val x := by
  letI := toCR R
  have : R.neg x = R.mul (R.neg R.one) x := by show -x = -1 * x; ring
  rw [this, v.map_mul, val_neg_one, M.one_mul]

theorem val_add_le (v : ValuationOn R M) {x y : α} {c : Γ} (hx : M.le (v.val x) c)
    (hy : M.le (v.val y) c) : M.le (v.val (R.add x y)) c := by
  rcases v.map_add_le x y with h | h
  · exact M.le_trans h hx
  · exact M.le_trans h hy

theorem val_zero_le (v : ValuationOn R M) (c : Γ) : M.le (v.val R.zero) c := by
  rw [v.map_zero]; exact M.zero_le c

end ValLemmas

theorem ringPow_mem {α : Type} {R : CommRingOn α} (A₀ : SubringOn R) {a : α} (ha : A₀.mem a) :
    ∀ k, A₀.mem (ringPow R a k) := by
  intro k
  induction k with
  | zero => exact A₀.one_mem
  | succ k ih => exact A₀.mul_mem ha ih

theorem ringPow_pow {α : Type} {R : CommRingOn α} (A₀ : SubringOn R) (I : α → Prop) {a : α}
    (ha : I a) : ∀ k, IdealPow R A₀ I k (ringPow R a k) := by
  intro k
  induction k with
  | zero => exact A₀.one_mem
  | succ k ih => exact IdealProd.mul_mem ha ih

theorem exists_max {Γ : Type} (M : ValMonoidOn Γ) {β : Type} (f : β → Γ) :
    ∀ l : List β, ∃ c, (∀ g, g ∈ l → M.le (f g) c) ∧ (c = M.zero ∨ ∃ g, g ∈ l ∧ c = f g) := by
  intro l
  induction l with
  | nil => exact ⟨M.zero, fun g hg => absurd hg List.not_mem_nil, Or.inl rfl⟩
  | cons g t ih =>
    obtain ⟨c, hc1, hc2⟩ := ih
    rcases M.le_total (f g) c with h | h
    · refine ⟨c, fun g' hg' => ?_, ?_⟩
      · rcases List.mem_cons.mp hg' with e | e
        · rw [e]; exact h
        · exact hc1 g' e
      · rcases hc2 with e | ⟨g', hg', e⟩
        · exact Or.inl e
        · exact Or.inr ⟨g', List.mem_cons_of_mem _ hg', e⟩
    · refine ⟨f g, fun g' hg' => ?_, Or.inr ⟨g, List.mem_cons_self, rfl⟩⟩
      rcases List.mem_cons.mp hg' with e | e
      · rw [e]; exact M.le_refl _
      · exact M.le_trans (hc1 g' e) h

theorem contEquiv {α Γ : Type} {R : CommRingOn α} (T : TopologicalRingOn R) (M : ValMonoidOn Γ)
    (v : ValuationOn R M) : IsContinuousVal T v ↔ IsContinuousAtZero T v := by
  constructor
  · intro hc γ hγ
    refine T.nbhd_upward _ _ (hc R.zero γ hγ) (fun x hx => ?_)
    rw [R.zero_add] at hx
    exact hx.mpr (by rw [v.map_zero]; exact hγ)
  · intro h0 a γ hγ
    by_cases hlt : M.lt (v.val a) γ
    · refine T.nbhd_upward _ _ (h0 γ hγ) (fun x hx => ⟨fun _ => hlt, fun _ => ?_⟩)
      rcases v.map_add_le a x with h | h
      · exact v_lt_of_le_of_lt M h hlt
      · exact v_lt_of_le_of_lt M h hx
    · have hva : M.le γ (v.val a) := v_not_lt M hlt
      have pos : M.lt M.zero (v.val a) := v_lt_of_lt_of_le M hγ hva
      refine T.nbhd_upward _ _ (h0 _ pos) (fun x hx => ⟨fun h => ?_, fun h => absurd h hlt⟩)
      exfalso
      letI := toCR R
      have ea : R.add (R.add a x) (R.neg x) = a := by show a + x + -x = a; ring
      rcases v.map_add_le (R.add a x) (R.neg x) with h2 | h2
      · rw [ea] at h2
        exact v_lt_irrefl M _ (v_lt_of_lt_of_le M (v_lt_of_le_of_lt M h2 h) hva)
      · rw [ea, val_neg] at h2
        exact v_lt_irrefl M _ (v_lt_of_le_of_lt M h2 hx)

theorem pillar1 {α : Type} (R : CommRingOn α) (T : TopologicalRingOn R)
        (H : HuberRingOn R T) :
      (∀ a, H.A₀.mem a → IsPowerBounded T a) ∧
      (∀ a, GenIdeal R H.A₀ H.gens a → IsTopNilpotent T a) ∧
      (∀ {Γ : Type} (M : ValMonoidOn Γ) (v : ValuationOn R M),
        IsContinuousVal T v ↔ IsContinuousAtZero T v) ∧
      (∀ {Γ : Type} (M : ValMonoidOn Γ) (v : ValuationOn R M),
        (∀ a, H.A₀.mem a → M.le (v.val a) M.one) →
        (∀ g, g ∈ H.gens → ∀ γ, M.lt M.zero γ →
          ∃ N : Nat, M.lt (monPow M (v.val g) N) γ) →
        IsContinuousVal T v) := by
  have hI : ∀ x, GenIdeal R H.A₀ H.gens x → H.A₀.mem x := gen_sub_A0 H.gens H.gens_mem
  refine ⟨?_, ?_, fun M v => contEquiv T M v, ?_⟩
  · intro a ha U hU
    obtain ⟨n, hn⟩ := (H.basis_iff U).mp hU
    refine ⟨IdealPow R H.A₀ (GenIdeal R H.A₀ H.gens) n, (H.basis_iff _).mpr ⟨n, fun x hx => hx⟩, ?_⟩
    rintro x b hx ⟨k, rfl⟩
    refine hn _ ?_
    rw [R.mul_comm]
    exact pow_absorb n x _ hx (ringPow_mem H.A₀ ha (k+1))
  · intro a ha U hU
    obtain ⟨n, hn⟩ := (H.basis_iff U).mp hU
    exact ⟨n, fun k hk => hn _ (pow_mono hI n k _ hk (ringPow_pow H.A₀ _ ha k))⟩
  · intro Γ M v hA hg
    refine (contEquiv T M v).mpr (fun γ hγ => ?_)
    obtain ⟨c, hc1, hc2⟩ := exists_max M v.val H.gens
    have hIc : ∀ x, GenIdeal R H.A₀ H.gens x → M.le (v.val x) c := by
      intro x hx
      induction hx with
      | zero => exact val_zero_le v c
      | term a g ha hgm =>
        rw [v.map_mul]
        have := v_mul_le_mul M (hA a ha) (hc1 g hgm)
        rwa [M.one_mul] at this
      | add _ _ ih1 ih2 => exact val_add_le v ih1 ih2
      | neg _ ih1 => rw [val_neg]; exact ih1
    have claim : ∀ m x, IdealPow R H.A₀ (GenIdeal R H.A₀ H.gens) m x → M.le (v.val x) (monPow M c m) := by
      intro m
      induction m with
      | zero => intro x hx; exact hA x hx
      | succ m ih =>
        intro x hx
        induction hx with
        | zero => exact val_zero_le v _
        | @mul_mem g y hg' hy => rw [v.map_mul]; exact v_mul_le_mul M (hIc g hg') (ih y hy)
        | add_mem _ _ ih1 ih2 => exact val_add_le v ih1 ih2
        | neg_mem _ ih1 => rw [val_neg]; exact ih1
    have hN : ∃ N, M.lt (monPow M c N) γ := by
      rcases hc2 with e | ⟨g, hgm, e⟩
      · refine ⟨1, ?_⟩
        show M.lt (M.mul c M.one) γ
        rw [e, M.zero_mul]; exact hγ
      · rw [e]; exact hg g hgm γ hγ
    obtain ⟨N, hN⟩ := hN
    exact (H.basis_iff _).mpr ⟨N, fun x hx => v_lt_of_le_of_lt M (claim N x hx) hN⟩

def ofCR (β : Type) [CommRing β] : CommRingOn β where
  zero := 0
  one := 1
  add := (· + ·)
  mul := (· * ·)
  neg := (- ·)
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_neg_cancel := add_neg_cancel
  mul_assoc := mul_assoc
  mul_comm := mul_comm
  one_mul := one_mul
  left_distrib := mul_add

def wtVM (G : Type) [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] :
    ValMonoidOn (WithTop G) where
  zero := ⊤
  one := 0
  mul := (· + ·)
  le a b := b ≤ a
  lt a b := b < a
  mul_assoc := add_assoc
  mul_comm := add_comm
  one_mul := zero_add
  zero_mul := top_add
  le_refl := le_refl
  le_trans := fun h1 h2 => le_trans h2 h1
  le_antisymm := fun h1 h2 => le_antisymm h2 h1
  le_total := fun a b => le_total b a
  lt_iff := fun a b => by
    rw [lt_iff_le_and_ne]
    exact ⟨fun h => ⟨h.1, fun e => h.2 e.symm⟩, fun h => ⟨h.1, fun e => h.2 e.symm⟩⟩
  zero_le := fun _ => le_top
  zero_lt_one := WithTop.coe_lt_top 0
  mul_le_mul_left := fun c h => add_le_add_right h c
  mul_lt_mul_of_pos_left := fun hc h => WithTop.add_lt_add_left (ne_top_of_lt hc) h

def ratTop : TopologicalRingOn (ofCR ℚ) where
  IsNbhdZero := ratArchNbhd
  nbhd_univ := ⟨1, one_pos, fun _ _ => trivial⟩
  nbhd_zero := fun U ⟨ε, hε, h⟩ => h 0 ⟨neg_lt_zero.mpr hε, hε⟩
  nbhd_upward := fun U V ⟨ε, hε, h⟩ hUV => ⟨ε, hε, fun q hq => hUV q (h q hq)⟩
  nbhd_inter := fun U V ⟨ε, hε, h⟩ ⟨δ, hδ, h'⟩ => ⟨min ε δ, lt_min hε hδ, fun q hq =>
    ⟨h q ⟨lt_of_le_of_lt (neg_le_neg (min_le_left ε δ)) hq.1, lt_of_lt_of_le hq.2 (min_le_left ε δ)⟩,
     h' q ⟨lt_of_le_of_lt (neg_le_neg (min_le_right ε δ)) hq.1, lt_of_lt_of_le hq.2 (min_le_right ε δ)⟩⟩⟩
  nbhd_add := fun U ⟨ε, hε, h⟩ => ⟨fun q => -(ε/2) < q ∧ q < ε/2, ⟨ε/2, by positivity, fun q hq => hq⟩,
    fun x y hx hy => h _ ⟨by show -ε < x + y; linarith [hx.1, hy.1], by show x + y < ε; linarith [hx.2, hy.2]⟩⟩
  nbhd_neg := fun U ⟨ε, hε, h⟩ => ⟨fun q => -ε < q ∧ q < ε, ⟨ε, hε, fun q hq => hq⟩,
    fun x hx => h _ ⟨by show -ε < -x; linarith [hx.2], by show -x < ε; linarith [hx.1]⟩⟩
  nbhd_mul := fun U ⟨ε, hε, h⟩ => ⟨fun q => -(min 1 ε) < q ∧ q < min 1 ε,
    ⟨min 1 ε, lt_min one_pos hε, fun q hq => hq⟩, fun x y hx hy => by
      have hm1 : min 1 ε ≤ 1 := min_le_left _ _
      have hm2 : min 1 ε ≤ ε := min_le_right _ _
      have hm0 : 0 < min 1 ε := lt_min one_pos hε
      have ax : |x| < min 1 ε := abs_lt.mpr hx
      have ay : |y| < min 1 ε := abs_lt.mpr hy
      have hxy : |x * y| < ε := by
        rw [abs_mul]
        calc |x| * |y| ≤ |x| * 1 := by
              apply mul_le_mul_of_nonneg_left (le_trans (le_of_lt ay) hm1) (abs_nonneg x)
          _ = |x| := mul_one _
          _ < ε := lt_of_lt_of_le ax hm2
      exact h _ (abs_lt.mp hxy)⟩
  nbhd_smul := fun a U ⟨ε, hε, h⟩ => ⟨fun q => -(ε / (|a| + 1)) < q ∧ q < ε / (|a| + 1),
    ⟨ε / (|a| + 1), by positivity, fun q hq => hq⟩, fun x hx => by
      have ha : 0 < |a| + 1 := by positivity
      have ax : |x| < ε / (|a| + 1) := abs_lt.mpr hx
      have hxy : |a * x| < ε := by
        rw [abs_mul]
        calc |a| * |x| ≤ (|a| + 1) * |x| := by
              apply mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg x)
          _ < (|a| + 1) * (ε / (|a| + 1)) := by
              apply mul_lt_mul_of_pos_left ax ha
          _ = ε := by field_simp
      exact h _ (abs_lt.mp hxy)⟩

theorem nat_mul_mem (A₀ : SubringOn (ofCR ℚ)) {x : ℚ} (hx : A₀.mem x) : ∀ n : ℕ, A₀.mem ((n : ℚ) * x) := by
  intro n
  induction n with
  | zero => simp only [Nat.cast_zero, zero_mul]; exact A₀.zero_mem
  | succ n ih =>
    have := A₀.add_mem ih hx
    have e : ((n + 1 : ℕ) : ℚ) * x = (n : ℚ) * x + x := by push_cast; ring
    rw [e]; exact this

theorem pillar3 : ∃ (R : CommRingOn Rat) (T : TopologicalRingOn R),
      R.zero = 0 ∧ R.one = 1 ∧ R.add = (· + ·) ∧ R.mul = (· * ·) ∧
      R.neg = (- ·) ∧
      (∀ U, T.IsNbhdZero U ↔ ratArchNbhd U) ∧
      (∀ A₀ : SubringOn R, T.IsNbhdZero A₀.mem → ∀ q : Rat, A₀.mem q) ∧
      (HuberRingOn R T → False) ∧
      (∀ {Γ : Type} (M : ValMonoidOn Γ) (v : ValuationOn R M),
        ¬ IsContinuousVal T v) := by
  have hall : ∀ A₀ : SubringOn (ofCR ℚ), ratTop.IsNbhdZero A₀.mem → ∀ q : Rat, A₀.mem q := by
    intro A₀ ⟨ε, hε, h⟩ q
    obtain ⟨n, hn⟩ := exists_nat_gt (|q| / ε)
    have hn0 : (0 : ℚ) < n := lt_of_le_of_lt (by positivity) hn
    have hq : A₀.mem (q / n) := by
      apply h
      apply abs_lt.mp
      rw [abs_div, Nat.abs_cast, div_lt_iff₀ hn0]
      rw [div_lt_iff₀ hε] at hn
      linarith
    have := nat_mul_mem A₀ hq n
    rwa [mul_div_cancel₀ q (ne_of_gt hn0)] at this
  refine ⟨ofCR ℚ, ratTop, rfl, rfl, rfl, rfl, rfl, fun U => Iff.rfl, hall, ?_, ?_⟩
  · intro H
    have hA := hall H.A₀ H.A₀_open
    obtain ⟨n, hn⟩ := (H.basis_iff (fun q => -1 < q ∧ q < 1)).mp ⟨1, one_pos, fun q hq => hq⟩
    have hz : ∀ x, IdealPow (ofCR ℚ) H.A₀ (GenIdeal (ofCR ℚ) H.A₀ H.gens) n x → x = 0 := by
      intro x hx
      by_contra hx0
      have h2 := hn _ (pow_absorb n x (2 / x) hx (hA _))
      have e : (ofCR ℚ).mul (2 / x) x = 2 := by show 2 / x * x = 2; field_simp
      rw [e] at h2
      linarith [h2.2]
    obtain ⟨ε, hε, h⟩ := (H.basis_iff (fun q => q = 0)).mpr ⟨n, hz⟩
    have := h (ε / 2) ⟨by linarith, by linarith⟩
    linarith
  · intro Γ M v hc
    have h0 := (contEquiv ratTop M v).mp hc M.one M.zero_lt_one
    obtain ⟨ε, hε, h⟩ := h0
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
    have hn0 : (0 : ℚ) < n := lt_of_le_of_lt (by positivity) hn
    have hsmall : M.lt (v.val (1 / (n : ℚ))) M.one := by
      apply h
      apply abs_lt.mp
      rw [abs_div, abs_one, Nat.abs_cast, div_lt_iff₀ hn0]
      rw [div_lt_iff₀ hε] at hn
      linarith
    have hnat : ∀ k : ℕ, M.le (v.val (k : ℚ)) M.one := by
      intro k
      induction k with
      | zero => have := val_zero_le v M.one; simp only [Nat.cast_zero]; exact this
      | succ k ih =>
        have e : ((k + 1 : ℕ) : ℚ) = (ofCR ℚ).add (k : ℚ) (ofCR ℚ).one := by
          show ((k + 1 : ℕ) : ℚ) = (k : ℚ) + 1; push_cast; ring
        rw [e]
        exact val_add_le v ih (by rw [v.map_one]; exact M.le_refl _)
    have e1 : (ofCR ℚ).one = (ofCR ℚ).mul (n : ℚ) (1 / (n : ℚ)) := by
      show (1 : ℚ) = n * (1 / n); field_simp
    have h1 := v.map_one
    rw [e1, v.map_mul] at h1
    have h2 := v_mul_le_mul_right M (v.val (1 / (n : ℚ))) (hnat n)
    rw [h1, M.one_mul] at h2
    exact v_lt_irrefl M _ (v_lt_of_le_of_lt M h2 hsmall)

def adicTop {β : Type} (S : CommRingOn β) (A : SubringOn S) (gens : List β)
    (hg : ∀ g, g ∈ gens → A.mem g)
    (hsm : ∀ a n, ∃ m, ∀ x, IdealPow S A (GenIdeal S A gens) m x →
      IdealPow S A (GenIdeal S A gens) n (S.mul a x)) : TopologicalRingOn S where
  IsNbhdZero U := ∃ n, ∀ x, IdealPow S A (GenIdeal S A gens) n x → U x
  nbhd_univ := ⟨0, fun _ _ => trivial⟩
  nbhd_zero := fun U ⟨n, hn⟩ => hn _ (pow_zero_mem S A _ n)
  nbhd_upward := fun U V ⟨n, hn⟩ hUV => ⟨n, fun x hx => hUV x (hn x hx)⟩
  nbhd_inter := fun U V ⟨n, hn⟩ ⟨m, hm⟩ => ⟨n + m, fun x hx =>
    ⟨hn x (pow_mono (gen_sub_A0 gens hg) n (n+m) x (by omega) hx),
     hm x (pow_mono (gen_sub_A0 gens hg) m (n+m) x (by omega) hx)⟩⟩
  nbhd_add := fun U ⟨n, hn⟩ => ⟨IdealPow S A (GenIdeal S A gens) n, ⟨n, fun x hx => hx⟩,
    fun x y hx hy => hn _ (pow_add_mem S A _ n x y hx hy)⟩
  nbhd_neg := fun U ⟨n, hn⟩ => ⟨IdealPow S A (GenIdeal S A gens) n, ⟨n, fun x hx => hx⟩,
    fun x hx => hn _ (pow_neg_mem S A _ n x hx)⟩
  nbhd_mul := fun U ⟨n, hn⟩ => ⟨IdealPow S A (GenIdeal S A gens) n, ⟨n, fun x hx => hx⟩,
    fun x y hx hy => hn _ (pow_mul_mem (gen_sub_A0 gens hg) n x y hx hy)⟩
  nbhd_smul := fun a U ⟨n, hn⟩ => by
    obtain ⟨m, hm⟩ := hsm a n
    exact ⟨IdealPow S A (GenIdeal S A gens) m, ⟨m, fun x hx => hx⟩, fun x hx => hn _ (hm x hx)⟩

def adicHuber {β : Type} (S : CommRingOn β) (A : SubringOn S) (gens : List β)
    (hg : ∀ g, g ∈ gens → A.mem g)
    (hsm : ∀ a n, ∃ m, ∀ x, IdealPow S A (GenIdeal S A gens) m x →
      IdealPow S A (GenIdeal S A gens) n (S.mul a x)) : HuberRingOn S (adicTop S A gens hg hsm) where
  A₀ := A
  A₀_open := ⟨0, fun x hx => hx⟩
  gens := gens
  gens_mem := hg
  basis_iff := fun U => Iff.rfl

theorem gen_prod {α : Type} (R : CommRingOn α) (ts₁ ts₂ : List α) :
    ∀ x y, GenIdeal R (univSubring R) ts₁ x → GenIdeal R (univSubring R) ts₂ y →
      GenIdeal R (univSubring R) (listProd R ts₁ ts₂) (R.mul x y) := by
  letI := toCR R
  intro x y hx hy
  induction hx with
  | zero =>
    have : R.mul R.zero y = R.zero := by show 0 * y = 0; ring
    rw [this]; exact GenIdeal.zero
  | term a t₁ _ ht₁ =>
    induction hy with
    | zero =>
      have : R.mul (R.mul a t₁) R.zero = R.zero := by show a * t₁ * 0 = 0; ring
      rw [this]; exact GenIdeal.zero
    | term b t₂ _ ht₂ =>
      have : R.mul (R.mul a t₁) (R.mul b t₂) = R.mul (R.mul a b) (R.mul t₁ t₂) := by
        show a * t₁ * (b * t₂) = a * b * (t₁ * t₂); ring
      rw [this]
      refine GenIdeal.term _ _ trivial ?_
      exact List.mem_flatMap.mpr ⟨t₁, ht₁, List.mem_map_of_mem ht₂⟩
    | @add y₁ y₂ _ _ ih1 ih2 =>
      have : R.mul (R.mul a t₁) (R.add y₁ y₂) = R.add (R.mul (R.mul a t₁) y₁) (R.mul (R.mul a t₁) y₂) := by
        show a * t₁ * (y₁ + y₂) = a * t₁ * y₁ + a * t₁ * y₂; ring
      rw [this]; exact GenIdeal.add ih1 ih2
    | @neg y₁ _ ih1 =>
      have : R.mul (R.mul a t₁) (R.neg y₁) = R.neg (R.mul (R.mul a t₁) y₁) := by
        show a * t₁ * (-y₁) = -(a * t₁ * y₁); ring
      rw [this]; exact GenIdeal.neg ih1
  | @add x₁ x₂ _ _ ih1 ih2 =>
    have : R.mul (R.add x₁ x₂) y = R.add (R.mul x₁ y) (R.mul x₂ y) := by
      show (x₁ + x₂) * y = x₁ * y + x₂ * y; ring
    rw [this]; exact GenIdeal.add ih1 ih2
  | @neg x₁ _ ih1 =>
    have : R.mul (R.neg x₁) y = R.neg (R.mul x₁ y) := by show (-x₁) * y = -(x₁ * y); ring
    rw [this]; exact GenIdeal.neg ih1

theorem v_cancel {Γ : Type} (M : ValMonoidOn Γ) {a b c : Γ} (hc : M.lt M.zero c)
    (h : M.le (M.mul a c) (M.mul b c)) : M.le a b := by
  by_contra hab
  have hlt : M.lt b a := by
    rcases M.le_total a b with h1 | h1
    · exact absurd h1 hab
    · exact (M.lt_iff _ _).mpr ⟨h1, fun e => hab (e ▸ M.le_refl _)⟩
  have := M.mul_lt_mul_of_pos_left hc hlt
  rw [M.mul_comm c b, M.mul_comm c a] at this
  exact v_not_lt_of_le M h this

theorem v_pos_left {Γ : Type} (M : ValMonoidOn Γ) {a b : Γ} (h : M.lt M.zero (M.mul a b)) :
    M.lt M.zero a := by
  by_contra ha
  have h1 : a = M.zero := M.le_antisymm (v_not_lt M ha) (M.zero_le a)
  rw [h1, M.zero_mul] at h
  exact v_lt_irrefl M _ h

theorem pillar4a : ∀ {α : Type} (R : CommRingOn α) (T : TopologicalRingOn R)
        (_H : HuberRingOn R T) (Aplus : SubringOn R)
        (ts₁ ts₂ : List α) (s₁ s₂ : α),
        s₁ ∈ ts₁ → s₂ ∈ ts₂ →
        T.IsNbhdZero (GenIdeal R (univSubring R) ts₁) →
        T.IsNbhdZero (GenIdeal R (univSubring R) ts₂) →
        T.IsNbhdZero (GenIdeal R (univSubring R) (listProd R ts₁ ts₂)) ∧
        (∀ {Γ : Type} (M : ValMonoidOn Γ) (v : ValuationOn R M),
          (InRationalSubset T Aplus ts₁ s₁ v ∧ InRationalSubset T Aplus ts₂ s₂ v) ↔
          InRationalSubset T Aplus (listProd R ts₁ ts₂) (R.mul s₁ s₂) v) := by
  intro α R T _H Aplus ts₁ ts₂ s₁ s₂ hs₁ hs₂ hJ₁ hJ₂
  refine ⟨?_, ?_⟩
  · obtain ⟨a, ha⟩ := (_H.basis_iff _).mp hJ₁
    obtain ⟨b, hb⟩ := (_H.basis_iff _).mp hJ₂
    refine (_H.basis_iff _).mpr ⟨a + b, fun z hz => ?_⟩
    have hz' := pow_split a b z hz
    clear hz
    induction hz' with
    | zero => exact GenIdeal.zero
    | mul_mem hx hy => exact gen_prod R ts₁ ts₂ _ _ (ha _ hx) (hb _ hy)
    | add_mem _ _ ih1 ih2 => exact GenIdeal.add ih1 ih2
    | neg_mem _ ih1 => exact GenIdeal.neg ih1
  · intro Γ M v
    constructor
    · rintro ⟨⟨hspa, hpos1, hle1⟩, ⟨_, hpos2, hle2⟩⟩
      refine ⟨hspa, by rw [v.map_mul]; exact v_pos_mul M hpos1 hpos2, fun t ht => ?_⟩
      obtain ⟨t₁, ht₁, ht⟩ := List.mem_flatMap.mp ht
      obtain ⟨t₂, ht₂, rfl⟩ := List.mem_map.mp ht
      rw [v.map_mul, v.map_mul]
      exact v_mul_le_mul M (hle1 t₁ ht₁) (hle2 t₂ ht₂)
    · rintro ⟨hspa, hpos, hle⟩
      rw [v.map_mul] at hpos
      have p1 : M.lt M.zero (v.val s₁) := v_pos_left M hpos
      have p2 : M.lt M.zero (v.val s₂) := by rw [M.mul_comm] at hpos; exact v_pos_left M hpos
      refine ⟨⟨hspa, p1, fun t ht => ?_⟩, ⟨hspa, p2, fun t ht => ?_⟩⟩
      · have := hle (R.mul t s₂) (List.mem_flatMap.mpr ⟨t, ht, List.mem_map_of_mem hs₂⟩)
        rw [v.map_mul, v.map_mul] at this
        exact v_cancel M p2 this
      · have := hle (R.mul s₁ t) (List.mem_flatMap.mpr ⟨s₁, hs₁, List.mem_map_of_mem ht⟩)
        rw [v.map_mul, v.map_mul, M.mul_comm (v.val s₁), M.mul_comm (v.val s₁)] at this
        exact v_cancel M p1 this

theorem ringHom_neg {α β : Type} {R : CommRingOn α} {S : CommRingOn β} (ι : RingHomOn R S) (x : α) :
    ι.toFun (R.neg x) = S.neg (ι.toFun x) := by
  letI := toCR S
  have h1 : S.add (ι.toFun x) (ι.toFun (R.neg x)) = S.zero := by
    rw [← ι.map_add, R.add_neg_cancel, ι.map_zero]
  have h2 : ι.toFun x + ι.toFun (R.neg x) = 0 := h1
  show ι.toFun (R.neg x) = -(ι.toFun x)
  exact eq_neg_of_add_eq_zero_right h2

theorem pillar4b : ∀ {α β : Type} (R : CommRingOn α) (S : CommRingOn β)
        (T : TopologicalRingOn R) (H : HuberRingOn R T)
        (ι : RingHomOn R S) (ws : List β),
        (∀ x : β, ∃ n : Nat, ∀ y : α,
          IdealPow R H.A₀ (GenIdeal R H.A₀ H.gens) n y →
          (adjoinSubring ι H.A₀ ws).mem (S.mul (ι.toFun y) x)) →
        ∃ (T_S : TopologicalRingOn S) (H_S : HuberRingOn S T_S),
          H_S.A₀ = adjoinSubring ι H.A₀ ws ∧
          H_S.gens = H.gens.map ι.toFun ∧
          IsContinuousHom T T_S ι := by
  intro α β R S T H ι ws hloc
  letI := toCR S
  have hg' : ∀ g, g ∈ H.gens.map ι.toFun → (adjoinSubring ι H.A₀ ws).mem g := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.mp hg
    exact AdjoinSubringMem.of_base (H.gens_mem g0 hg0)
  have L : ∀ k a, (∀ y, IdealPow R H.A₀ (GenIdeal R H.A₀ H.gens) k y →
      (adjoinSubring ι H.A₀ ws).mem (S.mul (ι.toFun y) a)) →
      ∀ x, IdealPow S (adjoinSubring ι H.A₀ ws)
        (GenIdeal S (adjoinSubring ι H.A₀ ws) (H.gens.map ι.toFun)) k x →
        (adjoinSubring ι H.A₀ ws).mem (S.mul x a) := by
    intro k
    induction k with
    | zero =>
      intro a ha x hx
      have := ha R.one H.A₀.one_mem
      rw [ι.map_one, S.one_mul] at this
      exact (adjoinSubring ι H.A₀ ws).mul_mem hx this
    | succ k ih =>
      intro a ha x hx
      induction hx with
      | zero =>
        have : S.mul S.zero a = S.zero := by show 0 * a = 0; ring
        rw [this]; exact (adjoinSubring ι H.A₀ ws).zero_mem
      | @mul_mem g' x' hg' hx' =>
        have e : S.mul (S.mul g' x') a = S.mul x' (S.mul g' a) := by
          show g' * x' * a = x' * (g' * a); ring
        rw [e]
        refine ih (S.mul g' a) ?_ x' hx'
        intro y hy
        clear e
        induction hg' with
        | zero =>
          have : S.mul (ι.toFun y) (S.mul S.zero a) = S.zero := by show ι.toFun y * (0 * a) = 0; ring
          rw [this]; exact (adjoinSubring ι H.A₀ ws).zero_mem
        | term c g'' hc hg'' =>
          obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hg''
          have e2 : S.mul (ι.toFun y) (S.mul (S.mul c (ι.toFun g)) a) =
              S.mul c (S.mul (ι.toFun (R.mul g y)) a) := by
            rw [ι.map_mul]
            show ι.toFun y * (c * ι.toFun g * a) = c * (ι.toFun g * ι.toFun y * a); ring
          rw [e2]
          exact (adjoinSubring ι H.A₀ ws).mul_mem hc
            (ha _ (IdealProd.mul_mem (gen_of_mem H.gens g hg) hy))
        | @add u w _ _ ih1 ih2 =>
          have : S.mul (ι.toFun y) (S.mul (S.add u w) a) =
              S.add (S.mul (ι.toFun y) (S.mul u a)) (S.mul (ι.toFun y) (S.mul w a)) := by
            show ι.toFun y * ((u + w) * a) = ι.toFun y * (u * a) + ι.toFun y * (w * a); ring
          rw [this]; exact (adjoinSubring ι H.A₀ ws).add_mem ih1 ih2
        | @neg u _ ih1 =>
          have : S.mul (ι.toFun y) (S.mul (S.neg u) a) = S.neg (S.mul (ι.toFun y) (S.mul u a)) := by
            show ι.toFun y * ((-u) * a) = -(ι.toFun y * (u * a)); ring
          rw [this]; exact (adjoinSubring ι H.A₀ ws).neg_mem ih1
      | @add_mem u w _ _ ih1 ih2 =>
        have : S.mul (S.add u w) a = S.add (S.mul u a) (S.mul w a) := by
          show (u + w) * a = u * a + w * a; ring
        rw [this]; exact (adjoinSubring ι H.A₀ ws).add_mem ih1 ih2
      | @neg_mem u _ ih1 =>
        have : S.mul (S.neg u) a = S.neg (S.mul u a) := by show (-u) * a = -(u * a); ring
        rw [this]; exact (adjoinSubring ι H.A₀ ws).neg_mem ih1
  have hsm : ∀ a n, ∃ m, ∀ x, IdealPow S (adjoinSubring ι H.A₀ ws)
        (GenIdeal S (adjoinSubring ι H.A₀ ws) (H.gens.map ι.toFun)) m x →
      IdealPow S (adjoinSubring ι H.A₀ ws)
        (GenIdeal S (adjoinSubring ι H.A₀ ws) (H.gens.map ι.toFun)) n (S.mul a x) := by
    intro a n
    obtain ⟨k, hk⟩ := hloc a
    refine ⟨k + n, fun x hx => ?_⟩
    have hx' := pow_split k n x hx
    clear hx
    induction hx' with
    | zero =>
      have : S.mul a S.zero = S.zero := by show a * 0 = 0; ring
      rw [this]; exact pow_zero_mem S _ _ n
    | @mul_mem x1 w hx1 hw =>
      have : S.mul a (S.mul x1 w) = S.mul (S.mul x1 a) w := by show a * (x1 * w) = x1 * a * w; ring
      rw [this]
      exact pow_absorb n w _ hw (L k a hk x1 hx1)
    | @add_mem u w _ _ ih1 ih2 =>
      have : S.mul a (S.add u w) = S.add (S.mul a u) (S.mul a w) := by show a * (u + w) = a * u + a * w; ring
      rw [this]; exact pow_add_mem S _ _ n _ _ ih1 ih2
    | @neg_mem u _ ih1 =>
      have : S.mul a (S.neg u) = S.neg (S.mul a u) := by show a * (-u) = -(a * u); ring
      rw [this]; exact pow_neg_mem S _ _ n _ ih1
  have mapI : ∀ g, GenIdeal R H.A₀ H.gens g →
      GenIdeal S (adjoinSubring ι H.A₀ ws) (H.gens.map ι.toFun) (ι.toFun g) := by
    intro g hg
    induction hg with
    | zero => rw [ι.map_zero]; exact GenIdeal.zero
    | term a g ha hgm =>
      rw [ι.map_mul]
      exact GenIdeal.term _ _ (AdjoinSubringMem.of_base ha) (List.mem_map_of_mem hgm)
    | add _ _ ih1 ih2 => rw [ι.map_add]; exact GenIdeal.add ih1 ih2
    | neg _ ih1 => rw [ringHom_neg]; exact GenIdeal.neg ih1
  have mapP : ∀ n y, IdealPow R H.A₀ (GenIdeal R H.A₀ H.gens) n y →
      IdealPow S (adjoinSubring ι H.A₀ ws)
        (GenIdeal S (adjoinSubring ι H.A₀ ws) (H.gens.map ι.toFun)) n (ι.toFun y) := by
    intro n
    induction n with
    | zero => intro y hy; exact AdjoinSubringMem.of_base hy
    | succ n ih =>
      intro y hy
      induction hy with
      | zero => rw [ι.map_zero]; exact IdealProd.zero
      | @mul_mem g y hg hy => rw [ι.map_mul]; exact IdealProd.mul_mem (mapI g hg) (ih y hy)
      | add_mem _ _ ih1 ih2 => rw [ι.map_add]; exact IdealProd.add_mem ih1 ih2
      | neg_mem _ ih1 => rw [ringHom_neg]; exact IdealProd.neg_mem ih1
  refine ⟨adicTop S _ _ hg' hsm, adicHuber S _ _ hg' hsm, rfl, rfl, ?_⟩
  rintro U ⟨n, hn⟩
  exact (H.basis_iff _).mpr ⟨n, fun y hy => hn _ (mapP n y hy)⟩

def ofEquiv {α β : Type} [CommRing β] (e : α ≃ β) : CommRingOn α where
  zero := e.symm 0
  one := e.symm 1
  add a b := e.symm (e a + e b)
  mul a b := e.symm (e a * e b)
  neg a := e.symm (-(e a))
  add_assoc := by intro a b c; simp [add_assoc]
  add_comm := by intro a b; rw [add_comm]
  zero_add := by intro a; simp
  add_neg_cancel := by intro a; simp
  mul_assoc := by intro a b c; simp [mul_assoc]
  mul_comm := by intro a b; rw [mul_comm]
  one_mul := by intro a; simp
  left_distrib := by intro a b c; simp [mul_add]

section OfEquiv
variable {α β : Type} [CommRing β] (e : α ≃ β)
theorem oe_add (a b : α) : e ((ofEquiv e).add a b) = e a + e b := by simp [ofEquiv]
theorem oe_mul (a b : α) : e ((ofEquiv e).mul a b) = e a * e b := by simp [ofEquiv]
theorem oe_neg (a : α) : e ((ofEquiv e).neg a) = -(e a) := by simp [ofEquiv]
theorem oe_zero : e (ofEquiv e).zero = 0 := by simp [ofEquiv]
theorem oe_one : e (ofEquiv e).one = 1 := by simp [ofEquiv]
end OfEquiv

def Dq : Subring ℚ where
  carrier := {q | ∃ a : ℤ, ∃ k : ℕ, q = a / 2^k}
  mul_mem' := by
    rintro _ _ ⟨a, k, rfl⟩ ⟨b, l, rfl⟩
    exact ⟨a * b, k + l, by push_cast; rw [pow_add, div_mul_div_comm]⟩
  one_mem' := ⟨1, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, k, rfl⟩ ⟨b, l, rfl⟩
    exact ⟨a * 2^l + b * 2^k, k + l, by push_cast; rw [pow_add]; field_simp⟩
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := by
    rintro _ ⟨a, k, rfl⟩
    exact ⟨-a, k, by push_cast; ring⟩

noncomputable def dyEquiv : S_mo_285181.Dyadic ≃ Dq where
  toFun := Quot.lift (fun p : ℤ × ℕ => (⟨(p.1 : ℚ) / 2^p.2, p.1, p.2, rfl⟩ : Dq)) (by
    intro x y h
    apply Subtype.ext
    show (x.1 : ℚ) / 2^x.2 = (y.1 : ℚ) / 2^y.2
    rw [div_eq_div_iff (by positivity) (by positivity)]
    have : ((x.1 * 2^y.2 : ℤ) : ℚ) = ((y.1 * 2^x.2 : ℤ) : ℚ) := by rw [h]
    push_cast at this
    exact this)
  invFun q := Quot.mk dyadicRel (Classical.choose q.2, Classical.choose (Classical.choose_spec q.2))
  left_inv := by
    intro x
    induction x using Quot.ind with
    | mk p =>
      apply Quot.sound
      have hs := Classical.choose_spec (Classical.choose_spec
        (⟨(p.1 : ℚ) / 2^p.2, p.1, p.2, rfl⟩ : Dq).2)
      set a := Classical.choose (⟨(p.1 : ℚ) / 2^p.2, p.1, p.2, rfl⟩ : Dq).2
      set k := Classical.choose (Classical.choose_spec (⟨(p.1 : ℚ) / 2^p.2, p.1, p.2, rfl⟩ : Dq).2)
      show a * 2^p.2 = p.1 * 2^k
      have hs' : (p.1 : ℚ) / 2^p.2 = (a : ℚ) / 2^k := hs
      rw [div_eq_div_iff (by positivity) (by positivity)] at hs'
      have : ((a * 2^p.2 : ℤ) : ℚ) = ((p.1 * 2^k : ℤ) : ℚ) := by push_cast; linarith
      exact_mod_cast this
  right_inv := by
    intro q
    apply Subtype.ext
    exact (Classical.choose_spec (Classical.choose_spec q.2)).symm

theorem eqD {x y : S_mo_285181.Dyadic} : x = y ↔ ((dyEquiv x : Dq) : ℚ) = ((dyEquiv y : Dq) : ℚ) :=
  ⟨fun h => by rw [h], fun h => dyEquiv.injective (Subtype.ext h)⟩

theorem dy_int (a : ℤ) : ((dyEquiv (dyadicOfInt a) : Dq) : ℚ) = a := by
  show (a : ℚ) / 2^0 = a
  simp

theorem dy_half : ((dyEquiv dyadicHalf : Dq) : ℚ) = 1 / 2 := by
  show ((1 : ℤ) : ℚ) / 2^1 = 1 / 2
  norm_num

noncomputable abbrev DR : CommRingOn S_mo_285181.Dyadic := ofEquiv dyEquiv

theorem dv_add (a b : S_mo_285181.Dyadic) : ((dyEquiv (DR.add a b) : Dq) : ℚ) = (dyEquiv a : ℚ) + (dyEquiv b : ℚ) := by
  rw [oe_add]; rfl
theorem dv_mul (a b : S_mo_285181.Dyadic) : ((dyEquiv (DR.mul a b) : Dq) : ℚ) = (dyEquiv a : ℚ) * (dyEquiv b : ℚ) := by
  rw [oe_mul]; rfl
theorem dv_neg (a : S_mo_285181.Dyadic) : ((dyEquiv (DR.neg a) : Dq) : ℚ) = -(dyEquiv a : ℚ) := by
  rw [oe_neg]; rfl
theorem dv_zero : ((dyEquiv DR.zero : Dq) : ℚ) = 0 := by rw [oe_zero]; rfl
theorem dv_one : ((dyEquiv DR.one : Dq) : ℚ) = 1 := by rw [oe_one]; rfl

noncomputable def DA : SubringOn DR where
  mem x := ∃ a : ℤ, x = dyadicOfInt a
  zero_mem := ⟨0, by rw [eqD, dv_zero, dy_int]; simp⟩
  one_mem := ⟨1, by rw [eqD, dv_one, dy_int]; simp⟩
  add_mem := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, by rw [eqD, dv_add, dy_int, dy_int, dy_int]; push_cast; ring⟩
  mul_mem := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a * b, by rw [eqD, dv_mul, dy_int, dy_int, dy_int]; push_cast; ring⟩
  neg_mem := by
    rintro _ ⟨a, rfl⟩
    exact ⟨-a, by rw [eqD, dv_neg, dy_int, dy_int]; push_cast; ring⟩

theorem DJ_gen : ∀ g, GenIdeal DR DA [dyadicOfInt 2] g → ∃ c : ℤ, ((dyEquiv g : Dq) : ℚ) = 2 * c := by
  intro g hg
  induction hg with
  | zero => exact ⟨0, by rw [dv_zero]; simp⟩
  | term a g' ha hg' =>
    obtain ⟨a0, rfl⟩ := ha
    rw [List.mem_singleton] at hg'
    subst hg'
    exact ⟨a0, by rw [dv_mul, dy_int, dy_int]; push_cast; ring⟩
  | add _ _ ih1 ih2 =>
    obtain ⟨c1, h1⟩ := ih1
    obtain ⟨c2, h2⟩ := ih2
    exact ⟨c1 + c2, by rw [dv_add, h1, h2]; push_cast; ring⟩
  | neg _ ih1 =>
    obtain ⟨c1, h1⟩ := ih1
    exact ⟨-c1, by rw [dv_neg, h1]; push_cast; ring⟩

theorem DJ_pow1 : ∀ n x, IdealPow DR DA (GenIdeal DR DA [dyadicOfInt 2]) n x →
    ∃ c : ℤ, ((dyEquiv x : Dq) : ℚ) = 2^n * c := by
  intro n
  induction n with
  | zero =>
    rintro x ⟨a, rfl⟩
    exact ⟨a, by rw [dy_int]; simp⟩
  | succ n ih =>
    intro x hx
    induction hx with
    | zero => exact ⟨0, by rw [dv_zero]; simp⟩
    | @mul_mem g y hg hy =>
      obtain ⟨c1, h1⟩ := DJ_gen g hg
      obtain ⟨c2, h2⟩ := ih y hy
      exact ⟨c1 * c2, by rw [dv_mul, h1, h2]; push_cast; ring⟩
    | add_mem _ _ ih1 ih2 =>
      obtain ⟨c1, h1⟩ := ih1
      obtain ⟨c2, h2⟩ := ih2
      exact ⟨c1 + c2, by rw [dv_add, h1, h2]; push_cast; ring⟩
    | neg_mem _ ih1 =>
      obtain ⟨c1, h1⟩ := ih1
      exact ⟨-c1, by rw [dv_neg, h1]; push_cast; ring⟩

theorem DJ_pow2 : ∀ n x (c : ℤ), ((dyEquiv x : Dq) : ℚ) = 2^n * c →
    IdealPow DR DA (GenIdeal DR DA [dyadicOfInt 2]) n x := by
  intro n
  induction n with
  | zero =>
    intro x c h
    refine ⟨c, ?_⟩
    rw [eqD, h, dy_int]; simp
  | succ n ih =>
    intro x c h
    have hm : ((2 : ℚ)^n * c) ∈ Dq := ⟨2^n * c, 0, by push_cast; simp⟩
    set y := dyEquiv.symm ⟨(2 : ℚ)^n * c, hm⟩ with hy
    have hyv : ((dyEquiv y : Dq) : ℚ) = 2^n * c := by rw [hy, Equiv.apply_symm_apply]
    have e : x = DR.mul (dyadicOfInt 2) y := by
      rw [eqD, dv_mul, dy_int, hyv, h]; push_cast; ring
    rw [e]
    exact IdealProd.mul_mem (gen_of_mem [dyadicOfInt 2] _ (List.mem_singleton_self _)) (ih y c hyv)

theorem D_hsm : ∀ a n, ∃ m, ∀ x, IdealPow DR DA (GenIdeal DR DA [dyadicOfInt 2]) m x →
      IdealPow DR DA (GenIdeal DR DA [dyadicOfInt 2]) n (DR.mul a x) := by
  intro a n
  obtain ⟨c, j, hc⟩ := (dyEquiv a).2
  refine ⟨n + j, fun x hx => ?_⟩
  obtain ⟨c', hc'⟩ := DJ_pow1 _ x hx
  refine DJ_pow2 n _ (c * c') ?_
  rw [dv_mul, hc, hc']
  push_cast
  rw [pow_add]
  field_simp

theorem D_hg : ∀ g, g ∈ [dyadicOfInt 2] → DA.mem g := by
  intro g hg
  rw [List.mem_singleton] at hg
  exact ⟨2, hg⟩

noncomputable def pv (q : ℚ) : WithTop ℤ := if q = 0 then ⊤ else ((padicValRat 2 q : ℤ) : WithTop ℤ)

theorem pv_mul (q r : ℚ) : pv (q * r) = pv q + pv r := by
  unfold pv
  by_cases hq : q = 0
  · simp [hq]
  by_cases hr : r = 0
  · simp [hr]
  rw [if_neg (mul_ne_zero hq hr), if_neg hq, if_neg hr, padicValRat.mul hq hr]
  rfl

theorem pv_add (q r : ℚ) : pv q ≤ pv (q + r) ∨ pv r ≤ pv (q + r) := by
  by_cases hqr : q + r = 0
  · left; unfold pv; rw [if_pos hqr]; exact le_top
  by_cases hq : q = 0
  · right; rw [hq, zero_add]
  by_cases hr : r = 0
  · left; rw [hr, add_zero]
  have hmin := padicValRat.min_le_padicValRat_add (p := 2) hqr
  unfold pv
  rw [if_neg hqr, if_neg hq, if_neg hr]
  rcases le_total (padicValRat 2 q) (padicValRat 2 r) with h | h
  · left; rw [min_eq_left h] at hmin; exact WithTop.coe_le_coe.mpr hmin
  · right; rw [min_eq_right h] at hmin; exact WithTop.coe_le_coe.mpr hmin

def DM : ValMonoidOn (WithTop ℤ) := wtVM ℤ

noncomputable def Dv : ValuationOn DR DM where
  val x := pv ((dyEquiv x : Dq) : ℚ)
  map_zero := by rw [dv_zero]; unfold pv; rw [if_pos rfl]; rfl
  map_one := by rw [dv_one]; unfold pv; rw [if_neg one_ne_zero, padicValRat.one]; rfl
  map_mul := fun a b => by rw [dv_mul, pv_mul]; rfl
  map_add_le := fun a b => by rw [dv_add]; exact pv_add _ _

theorem monPow_coe (k : ℤ) : ∀ N : ℕ, monPow DM ((k : WithTop ℤ)) N = (((N : ℤ) * k : ℤ) : WithTop ℤ) := by
  intro N
  induction N with
  | zero => simp [monPow]; rfl
  | succ N ih =>
    show (k : WithTop ℤ) + monPow DM (k : WithTop ℤ) N = _
    rw [ih]
    norm_cast
    push_cast
    ring

theorem pillar4c : ∃ (R : CommRingOn S_mo_285181.Dyadic) (T : TopologicalRingOn R)
        (H : HuberRingOn R T) (M : ValMonoidOn IntVal) (v : ValuationOn R M),
        R.mul (dyadicOfInt 2) dyadicHalf = R.one ∧
        (∀ x, H.A₀.mem x ↔ ∃ a : Int, x = dyadicOfInt a) ∧
        H.gens = [dyadicOfInt 2] ∧
        InSpa T H.A₀ v ∧
        M.lt (v.val (dyadicOfInt 2)) M.one ∧
        M.lt M.one (v.val dyadicHalf) := by
  have hv2 : Dv.val (dyadicOfInt 2) = ((1 : ℤ) : WithTop ℤ) := by
    show pv _ = _
    rw [dy_int]; unfold pv
    rw [if_neg (by norm_num)]
    have : padicValRat 2 ((2 : ℤ) : ℚ) = 1 := by
      rw [show ((2 : ℤ) : ℚ) = ((2 : ℕ) : ℚ) by norm_num, padicValRat.self (by norm_num)]
    rw [this]
  have hle : ∀ a, DA.mem a → DM.le (Dv.val a) DM.one := by
    rintro _ ⟨a, rfl⟩
    show (0 : WithTop ℤ) ≤ pv _
    rw [dy_int]; unfold pv
    split_ifs
    · exact le_top
    · rw [padicValRat.of_int]
      exact WithTop.coe_le_coe.mpr (by positivity)
  refine ⟨DR, adicTop DR DA _ D_hg D_hsm, adicHuber DR DA _ D_hg D_hsm, DM, Dv, ?_,
    fun x => Iff.rfl, rfl, ⟨?_, hle⟩, ?_, ?_⟩
  · rw [eqD, dv_mul, dy_int, dy_half, dv_one]; norm_num
  · refine (pillar1 DR _ (adicHuber DR DA _ D_hg D_hsm)).2.2.2 DM Dv hle ?_
    intro g hg γ hγ
    have hg' : g ∈ [dyadicOfInt 2] := hg
    rw [List.mem_singleton] at hg'
    have hg := hg'
    subst hg
    rw [hv2]
    have hγ' : γ < (⊤ : WithTop ℤ) := hγ
    obtain ⟨g0, rfl⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt hγ')
    refine ⟨g0.toNat + 1, ?_⟩
    rw [monPow_coe]
    show ((g0 : ℤ) : WithTop ℤ) < _
    apply WithTop.coe_lt_coe.mpr
    push_cast
    omega
  · rw [hv2]
    show ((0 : ℤ) : WithTop ℤ) < ((1 : ℤ) : WithTop ℤ)
    exact WithTop.coe_lt_coe.mpr (by norm_num)
  · show pv _ < ((0 : ℤ) : WithTop ℤ)
    rw [dy_half]; unfold pv
    rw [if_neg (by norm_num)]
    have : padicValRat 2 (1 / 2) = -1 := by
      rw [one_div, padicValRat.inv, show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num,
        padicValRat.self (by norm_num)]
    rw [this]
    exact WithTop.coe_lt_coe.mpr (by norm_num)

theorem isSorted_iff : ∀ l : List ℕ, isSorted l = true ↔ List.Pairwise (· ≤ ·) l
  | [] => by simp [isSorted]
  | [_] => by simp [isSorted]
  | a :: b :: t => by
    rw [← List.isChain_iff_pairwise, List.isChain_cons_cons, List.isChain_iff_pairwise,
      ← isSorted_iff (b :: t)]
    simp [isSorted]

noncomputable def toF (m : Monomial) : ℕ →₀ ℕ := Multiset.toFinsupp (m.val : Multiset ℕ)

noncomputable def msort (d : ℕ →₀ ℕ) : Monomial :=
  ⟨(Finsupp.toMultiset d).sort (· ≤ ·), by
    rw [isSorted_iff]
    exact Multiset.pairwise_sort _ _⟩

theorem toF_msort (d : ℕ →₀ ℕ) : toF (msort d) = d := by
  unfold toF msort
  simp only [Multiset.sort_eq]
  exact Finsupp.toMultiset_toFinsupp d

theorem msort_toF (m : Monomial) : msort (toF m) = m := by
  apply Subtype.ext
  unfold toF msort
  simp only [Multiset.toFinsupp_toMultiset]
  have hs : List.Pairwise (· ≤ ·) m.val := by
    rw [← isSorted_iff]; exact m.2
  apply List.Perm.eq_of_pairwise' (Multiset.pairwise_sort _ _) hs
  rw [← Multiset.coe_eq_coe, Multiset.sort_eq]

theorem toF_inj {m m' : Monomial} (h : toF m = toF m') : m = m' := by
  rw [← msort_toF m, h, msort_toF]

noncomputable def degF (d : ℕ →₀ ℕ) : ℕ := Multiset.card (Finsupp.toMultiset d)

theorem degF_add (d e : ℕ →₀ ℕ) : degF (d + e) = degF d + degF e := by
  unfold degF; rw [map_add, Multiset.card_add]

theorem len_eq (m : Monomial) : m.val.length = degF (toF m) := by
  unfold degF toF
  rw [Multiset.toFinsupp_toMultiset, Multiset.coe_card]

noncomputable def eRaw (l : List (Monomial × ℤ)) : MvPolynomial ℕ ℤ :=
  (l.map (fun x => MvPolynomial.monomial (toF x.1) x.2)).sum

theorem rawCoeff_cons (x : Monomial × ℤ) (t : List (Monomial × ℤ)) (m : Monomial) :
    rawCoeff (x :: t) m = (if x.1 = m then x.2 else 0) + rawCoeff t m := by
  unfold rawCoeff
  rw [List.foldr_cons]
  by_cases h : x.1 = m
  · simp [h]
  · have h' : ¬ (x.1.val = m.val) := fun e => h (Subtype.ext e)
    simp [h, h']

theorem coeff_eRaw (l : List (Monomial × ℤ)) (d : ℕ →₀ ℕ) :
    MvPolynomial.coeff d (eRaw l) = rawCoeff l (msort d) := by
  induction l with
  | nil => simp [eRaw, rawCoeff]
  | cons x t ih =>
    rw [rawCoeff_cons, ← ih]
    simp only [eRaw, List.map_cons, List.sum_cons, MvPolynomial.coeff_add, MvPolynomial.coeff_monomial]
    congr 1
    by_cases h : toF x.1 = d
    · rw [if_pos h, if_pos]
      rw [← h, msort_toF]
    · rw [if_neg h, if_neg]
      intro h2
      apply h
      rw [h2, toF_msort]

theorem rawCoeff_eq (l : List (Monomial × ℤ)) (m : Monomial) :
    rawCoeff l m = MvPolynomial.coeff (toF m) (eRaw l) := by
  rw [coeff_eRaw, msort_toF]

noncomputable def eFun : InfPoly → MvPolynomial ℕ ℤ :=
  Quot.lift eRaw (fun p q h => MvPolynomial.ext _ _ (fun d => by rw [coeff_eRaw, coeff_eRaw, h]))

theorem eRaw_append (l₁ l₂ : List (Monomial × ℤ)) : eRaw (l₁ ++ l₂) = eRaw l₁ + eRaw l₂ := by
  simp [eRaw, List.map_append, List.sum_append]

theorem eFun_bij : Function.Bijective eFun := by
  constructor
  · intro p q h
    induction p using Quot.ind with
    | mk p =>
      induction q using Quot.ind with
      | mk q =>
        apply Quot.sound
        intro m
        have h' : eRaw p = eRaw q := h
        rw [rawCoeff_eq, rawCoeff_eq, h']
  · intro P
    induction P using MvPolynomial.induction_on' with
    | monomial u a =>
      refine ⟨Quot.mk _ [(msort u, a)], ?_⟩
      show eRaw [(msort u, a)] = _
      simp [eRaw, toF_msort]
    | add p q hp hq =>
      obtain ⟨p', rfl⟩ := hp
      obtain ⟨q', rfl⟩ := hq
      induction p' using Quot.ind with
      | mk l₁ =>
        induction q' using Quot.ind with
        | mk l₂ =>
          exact ⟨Quot.mk _ (l₁ ++ l₂), eRaw_append l₁ l₂⟩

noncomputable def EP : InfPoly ≃ MvPolynomial ℕ ℤ := Equiv.ofBijective eFun eFun_bij

theorem EP_var (k : ℕ) : EP (infPolyVar k) = MvPolynomial.X k := by
  show eRaw [(⟨[k], rfl⟩, 1)] = _
  simp [eRaw, toF, MvPolynomial.X]

def DG (n : ℕ) (P : MvPolynomial ℕ ℤ) : Prop := ∀ d, MvPolynomial.coeff d P ≠ 0 → n ≤ degF d

theorem degGe_iff (n : ℕ) (p : InfPoly) : infPolyDegGe n p ↔ DG n (EP p) := by
  induction p using Quot.ind with
  | mk l =>
    show (∀ m : Monomial, rawCoeff l m ≠ 0 → n ≤ m.val.length) ↔ DG n (eRaw l)
    constructor
    · intro h d hd
      rw [coeff_eRaw] at hd
      have := h _ hd
      rwa [len_eq, toF_msort] at this
    · intro h m hm
      rw [rawCoeff_eq] at hm
      rw [len_eq]
      exact h _ hm

theorem DG_zero (n : ℕ) : DG n 0 := fun d hd => absurd (MvPolynomial.coeff_zero d) hd

theorem DG_mono {m n : ℕ} (h : m ≤ n) {P : MvPolynomial ℕ ℤ} (hP : DG n P) : DG m P :=
  fun d hd => le_trans h (hP d hd)

theorem DG_add {n : ℕ} {P Q : MvPolynomial ℕ ℤ} (hP : DG n P) (hQ : DG n Q) : DG n (P + Q) := by
  intro d hd
  rw [MvPolynomial.coeff_add] at hd
  by_cases h : MvPolynomial.coeff d P = 0
  · rw [h, zero_add] at hd; exact hQ d hd
  · exact hP d h

theorem DG_neg {n : ℕ} {P : MvPolynomial ℕ ℤ} (hP : DG n P) : DG n (-P) := by
  intro d hd
  rw [MvPolynomial.coeff_neg, neg_ne_zero] at hd
  exact hP d hd

theorem DG_mul_left {n : ℕ} (A : MvPolynomial ℕ ℤ) {Q : MvPolynomial ℕ ℤ} (hQ : DG n Q) :
    DG n (A * Q) := by
  intro d hd
  have hmem : d ∈ (A * Q).support := MvPolynomial.mem_support_iff.mpr hd
  obtain ⟨d1, _, d2, hd2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul A Q hmem)
  rw [degF_add]
  exact le_trans (hQ d2 (MvPolynomial.mem_support_iff.mp hd2)) (Nat.le_add_left _ _)

noncomputable abbrev R2 : CommRingOn InfPoly := ofEquiv EP

theorem degGe_R2_zero (n : ℕ) : infPolyDegGe n R2.zero := by
  rw [degGe_iff, oe_zero]; exact DG_zero n

def T2 : TopologicalRingOn R2 where
  IsNbhdZero U := ∃ n : Nat, ∀ p, infPolyDegGe n p → U p
  nbhd_univ := ⟨0, fun _ _ => trivial⟩
  nbhd_zero := fun U ⟨n, hn⟩ => hn _ (degGe_R2_zero n)
  nbhd_upward := fun U V ⟨n, hn⟩ hUV => ⟨n, fun x hx => hUV x (hn x hx)⟩
  nbhd_inter := fun U V ⟨n, hn⟩ ⟨m, hm⟩ => ⟨n + m, fun x hx => by
    rw [degGe_iff] at hx
    exact ⟨hn x ((degGe_iff _ _).mpr (DG_mono (by omega) hx)),
      hm x ((degGe_iff _ _).mpr (DG_mono (by omega) hx))⟩⟩
  nbhd_add := fun U ⟨n, hn⟩ => ⟨infPolyDegGe n, ⟨n, fun x hx => hx⟩, fun x y hx hy => by
    apply hn
    rw [degGe_iff] at hx hy ⊢
    rw [oe_add]; exact DG_add hx hy⟩
  nbhd_neg := fun U ⟨n, hn⟩ => ⟨infPolyDegGe n, ⟨n, fun x hx => hx⟩, fun x hx => by
    apply hn
    rw [degGe_iff] at hx ⊢
    rw [oe_neg]; exact DG_neg hx⟩
  nbhd_mul := fun U ⟨n, hn⟩ => ⟨infPolyDegGe n, ⟨n, fun x hx => hx⟩, fun x y hx hy => by
    apply hn
    rw [degGe_iff] at hx hy ⊢
    rw [oe_mul]; exact DG_mul_left _ hy⟩
  nbhd_smul := fun a U ⟨n, hn⟩ => ⟨infPolyDegGe n, ⟨n, fun x hx => hx⟩, fun x hx => by
    apply hn
    rw [degGe_iff] at hx ⊢
    rw [oe_mul]; exact DG_mul_left _ hx⟩

theorem R2_nonfg : ∀ gens : List InfPoly,
      (∀ g, g ∈ gens → infPolyDegGe 1 g) →
      ∃ k : Nat, ¬ GenIdeal R2 (univSubring R2) gens (infPolyVar k) := by
  classical
  intro gens hgens
  obtain ⟨k, hk⟩ := Infinite.exists_notMem_finset (gens.toFinset.biUnion (fun g => (EP g).vars))
  refine ⟨k, fun hX => ?_⟩
  set ψ : MvPolynomial ℕ ℤ →+* MvPolynomial ℕ ℤ :=
    MvPolynomial.eval₂Hom MvPolynomial.C (fun j => if j = k then MvPolynomial.X k else 0) with hψ
  have hg0 : ∀ g, g ∈ gens → ψ (EP g) = 0 := by
    intro g hg
    have hdeg := (degGe_iff 1 g).mp (hgens g hg)
    rw [MvPolynomial.as_sum (EP g), map_sum]
    apply Finset.sum_eq_zero
    intro d hd
    rw [hψ, MvPolynomial.eval₂Hom_monomial]
    have hd0 : d ≠ 0 := by
      intro h0
      have := hdeg d (MvPolynomial.mem_support_iff.mp hd)
      rw [h0] at this
      simp [degF] at this
    obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hd0
    have hjk : j ≠ k := by
      intro e
      apply hk
      rw [Finset.mem_biUnion]
      refine ⟨g, List.mem_toFinset.mpr hg, ?_⟩
      rw [MvPolynomial.mem_vars]
      exact ⟨d, hd, e ▸ hj⟩
    rw [Finsupp.prod, Finset.prod_eq_zero hj, mul_zero]
    rw [if_neg hjk]
    exact zero_pow (Finsupp.mem_support_iff.mp hj)
  have hI : ∀ x, GenIdeal R2 (univSubring R2) gens x → ψ (EP x) = 0 := by
    intro x hx
    induction hx with
    | zero => rw [oe_zero, map_zero]
    | term a g _ hg => rw [oe_mul, map_mul, hg0 g hg, mul_zero]
    | add _ _ ih1 ih2 => rw [oe_add, map_add, ih1, ih2, add_zero]
    | neg _ ih1 => rw [oe_neg, map_neg, ih1, neg_zero]
  have := hI _ hX
  rw [EP_var, hψ, MvPolynomial.eval₂Hom_X', if_pos rfl] at this
  exact MvPolynomial.X_ne_zero k this

noncomputable def φH : MvPolynomial ℕ ℤ →+* HahnSeries ℚ ℤ :=
  MvPolynomial.eval₂Hom HahnSeries.C (fun k => HahnSeries.single ((1 : ℚ) / (k + 1)) (1 : ℤ))

noncomputable def M2 : ValMonoidOn (WithTop ℚ) := wtVM ℚ

noncomputable def v2 : ValuationOn R2 M2 where
  val p := HahnSeries.addVal ℚ ℤ (φH (EP p))
  map_zero := by rw [oe_zero, map_zero, AddValuation.map_zero]; rfl
  map_one := by rw [oe_one, map_one, AddValuation.map_one]; rfl
  map_mul := fun a b => by rw [oe_mul, map_mul, AddValuation.map_mul]; rfl
  map_add_le := fun a b => by
    rw [oe_add, map_add]
    have := AddValuation.map_add (HahnSeries.addVal ℚ ℤ) (φH (EP a)) (φH (EP b))
    rcases le_total (HahnSeries.addVal ℚ ℤ (φH (EP a))) (HahnSeries.addVal ℚ ℤ (φH (EP b))) with h | h
    · left; rw [min_eq_left h] at this; exact this
    · right; rw [min_eq_right h] at this; exact this

theorem addVal_single (w : ℚ) : HahnSeries.addVal ℚ ℤ (HahnSeries.single w (1 : ℤ)) = (w : WithTop ℚ) := by
  rw [HahnSeries.addVal_apply, HahnSeries.orderTop_single one_ne_zero]

theorem φH_X (k : ℕ) : φH (MvPolynomial.X k) = HahnSeries.single ((1 : ℚ) / (k + 1)) (1 : ℤ) := by
  unfold φH; rw [MvPolynomial.eval₂Hom_X']

theorem v2_nonneg (P : MvPolynomial ℕ ℤ) : (0 : WithTop ℚ) ≤ HahnSeries.addVal ℚ ℤ (φH P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    unfold φH
    rw [MvPolynomial.eval₂Hom_C, HahnSeries.C_apply, HahnSeries.addVal_apply]
    exact HahnSeries.orderTop_single_le
  | add p q hp hq =>
    rw [map_add]
    exact le_trans (le_min hp hq) (AddValuation.map_add _ _ _)
  | mul_X p n hp =>
    rw [map_mul, AddValuation.map_mul, φH_X, addVal_single]
    have h2 : (0 : WithTop ℚ) ≤ (((1 : ℚ) / (n + 1) : ℚ) : WithTop ℚ) :=
      WithTop.coe_le_coe.mpr (by positivity)
    exact add_nonneg hp h2

theorem monPow_coeQ (w : ℚ) : ∀ N : ℕ, monPow M2 ((w : WithTop ℚ)) N = (((N : ℚ) * w : ℚ) : WithTop ℚ) := by
  intro N
  induction N with
  | zero => simp [monPow]; rfl
  | succ N ih =>
    show (w : WithTop ℚ) + monPow M2 (w : WithTop ℚ) N = _
    rw [ih]
    norm_cast
    push_cast
    ring

theorem degF_single (n : ℕ) : degF (Finsupp.single n n) = n := by
  unfold degF
  rw [Finsupp.toMultiset_single, Multiset.card_nsmul, Multiset.card_singleton, mul_one]

theorem pillar2 : ∃ (R : CommRingOn InfPoly) (T : TopologicalRingOn R)
        (M : ValMonoidOn RatVal) (v : ValuationOn R M),
      (∀ U, T.IsNbhdZero U ↔ ∃ n : Nat, ∀ p, infPolyDegGe n p → U p) ∧
      (∀ gens : List InfPoly,
        (∀ g, g ∈ gens → infPolyDegGe 1 g) →
        ∃ k : Nat, ¬ GenIdeal R (univSubring R) gens (infPolyVar k)) ∧
      (∀ p, M.le (v.val p) M.one) ∧
      (∀ k : Nat, ∀ γ : RatVal, M.lt M.zero γ →
        ∃ N : Nat, M.lt (monPow M (v.val (infPolyVar k)) N) γ) ∧
      ¬ IsContinuousVal T v := by
  refine ⟨R2, T2, M2, v2, fun U => Iff.rfl, R2_nonfg, fun p => v2_nonneg (EP p), ?_, ?_⟩
  · intro k γ hγ
    rcases γ with _ | g
    · exact absurd (show (⊤ : WithTop ℚ) < ⊤ from hγ) (lt_irrefl _)
    have hv : v2.val (infPolyVar k) = (((1 : ℚ) / (k + 1) : ℚ) : WithTop ℚ) := by
      show HahnSeries.addVal ℚ ℤ (φH (EP (infPolyVar k))) = _
      rw [EP_var, φH_X, addVal_single]
    rw [hv]
    obtain ⟨N, hN⟩ := exists_nat_gt (g * (k + 1))
    refine ⟨N, ?_⟩
    show ((g : ℚ) : WithTop ℚ) < monPow M2 ((((1 : ℚ) / (k + 1)) : ℚ) : WithTop ℚ) N
    rw [monPow_coeQ]
    apply WithTop.coe_lt_coe.mpr
    have hk : (0 : ℚ) < k + 1 := by positivity
    rw [mul_one_div, lt_div_iff₀ hk]
    exact hN
  · intro hc
    obtain ⟨n, hn⟩ := hc R2.zero (((1 : ℚ) : WithTop ℚ)) (WithTop.coe_lt_top 1)
    have hp : infPolyDegGe n (EP.symm (MvPolynomial.X n ^ n)) := by
      rw [degGe_iff, Equiv.apply_symm_apply, MvPolynomial.X_pow_eq_monomial]
      intro d hd
      rw [MvPolynomial.coeff_monomial] at hd
      by_cases h : Finsupp.single n n = d
      · rw [← h, degF_single]
      · rw [if_neg h] at hd; exact absurd rfl hd
    have h1 := (hn _ hp).mpr (by
      show ((1 : ℚ) : WithTop ℚ) < v2.val R2.zero
      rw [v2.map_zero]; exact WithTop.coe_lt_top 1)
    rw [R2.zero_add] at h1
    have h2 : ((1 : ℚ) : WithTop ℚ) < HahnSeries.addVal ℚ ℤ (φH (EP (EP.symm (MvPolynomial.X n ^ n)))) := h1
    rw [Equiv.apply_symm_apply, map_pow, AddValuation.map_pow, φH_X, addVal_single] at h2
    rw [← WithTop.coe_nsmul] at h2
    have h3 := WithTop.coe_lt_coe.mp h2
    rw [nsmul_eq_mul] at h3
    have hk : (0 : ℚ) < n + 1 := by positivity
    rw [mul_one_div, lt_div_iff₀ hk] at h3
    linarith

theorem allPillars : type_of% @OMA.S_mo_285181.main :=
  ⟨fun R T H => pillar1 R T H, pillar2, pillar3, ⟨pillar4a, pillar4b, pillar4c⟩⟩

end OMA.X257H

theorem OMA.solution : type_of% @OMA.S_mo_285181.main := OMA.X257H.allPillars
