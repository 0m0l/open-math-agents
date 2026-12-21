import OMAStatements.S_mo_312890
import Mathlib

-- Problem: mo-312890
-- Upstream: https://mathoverflow.net/questions/312890
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.P312890
open OMA.S_mo_312890

theorem self_add (B : AbGroup) (a : B.G) (h : B.add a a = a) : a = B.zero := by
  have h1 : B.add (B.neg a) (B.add a a) = B.add (B.neg a) a := by rw [h]
  rw [← B.add_assoc, B.add_left_neg, B.zero_add] at h1
  exact h1

theorem hom_zero {A B : AbGroup} (f : AbHom A B) : f.toFun A.zero = B.zero := by
  apply self_add
  rw [← f.map_add, A.zero_add]

theorem hom_nsmul {A B : AbGroup} (f : AbHom A B) (n : Nat) (x : A.G) :
    f.toFun (nsmul A n x) = nsmul B n (f.toFun x) := by
  induction n with
  | zero => exact hom_zero f
  | succ n ih => simp only [nsmul]; rw [f.map_add, ih]

theorem zmod_nsmul (m n : Nat) (x : Fin (m + 1)) :
    (show Fin (m + 1) from nsmul (zmodAbGroup m) n x) =
      ⟨(n * x.val) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩ := by
  induction n with
  | zero => apply Fin.ext; simp [nsmul, zmodAbGroup]
  | succ n ih =>
    have e : (show Fin (m + 1) from nsmul (zmodAbGroup m) (n + 1) x) =
      zmodAdd m (show Fin (m + 1) from nsmul (zmodAbGroup m) n x) x := rfl
    rw [e, ih]
    apply Fin.ext
    simp only [zmodAdd]
    rw [Nat.mod_add_mod, Nat.succ_mul]

theorem zmod_kill (m n : Nat) (x : (zmodAbGroup m).G) (h : (m + 1) ∣ n) :
    nsmul (zmodAbGroup m) n x = (zmodAbGroup m).zero := by
  refine (zmod_nsmul m n x).trans ?_
  apply Fin.ext
  exact Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_right h _)

def tn (ms : List Nat) : Nat → TorsTuple ms → TorsTuple ms
  | 0, _ => torsZero ms
  | n + 1, x => torsAdd ms (tn ms n x) x

theorem tn_cons (m : Nat) (rest : List Nat) (n : Nat) (a : Fin (m + 1)) (x : TorsTuple rest) :
    tn (m :: rest) n (a, x) = (nsmul (zmodAbGroup m) n a, tn rest n x) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [tn]; rw [ih]; rfl

def tord : List Nat → Nat
  | [] => 1
  | m :: rest => (m + 1) * tord rest

theorem tord_pos (ms : List Nat) : 1 ≤ tord ms := by
  induction ms with
  | nil => exact le_refl _
  | cons m rest ih => exact Nat.mul_pos (Nat.succ_pos m) ih

theorem tn_kill (ms : List Nat) (n : Nat) (h : tord ms ∣ n) (x : TorsTuple ms) :
    tn ms n x = torsZero ms := by
  induction ms with
  | nil => rfl
  | cons m rest ih =>
    rcases x with ⟨a, x⟩
    rw [tn_cons]
    exact Prod.ext (zmod_kill m n a (dvd_trans (Dvd.intro _ rfl) h))
      (ih (dvd_trans (Dvd.intro_left _ rfl) h) x)

theorem fg_nsmul (r : Nat) (ms : List Nat) (n : Nat) (x : (fgAbGroup r ms).G) :
    nsmul (fgAbGroup r ms) n x = (fun i => (n : Int) * x.1 i, tn ms n x.2) := by
  induction n with
  | zero =>
    apply Prod.ext
    · funext i; simp [nsmul, fgAbGroup]
    · rfl
  | succ n ih =>
    simp only [nsmul]
    rw [ih]
    apply Prod.ext
    · funext i
      change (n : Int) * x.1 i + x.1 i = ((n + 1 : Nat) : Int) * x.1 i
      push_cast; ring
    · rfl

theorem fg_kill (r : Nat) (ms : List Nat) (n : Nat) (hn : tord ms ∣ n) (x : (fgAbGroup r ms).G)
    (h : x.1 = fun _ => 0) :
    nsmul (fgAbGroup r ms) n x = (fgAbGroup r ms).zero := by
  rw [fg_nsmul, tn_kill ms _ hn, h]
  apply Prod.ext
  · funext i; exact mul_zero _
  · rfl

theorem fg_tors (r : Nat) (ms : List Nat) (x : (fgAbGroup r ms).G) :
    (x.1 = fun _ => 0) ↔ IsTorsion (fgAbGroup r ms) x := by
  constructor
  · intro h
    exact ⟨tord ms, tord_pos ms, fg_kill r ms _ (dvd_refl _) x h⟩
  · rintro ⟨n, hn, h⟩
    rw [fg_nsmul] at h
    funext i
    have h2 : (n : Int) * x.1 i = 0 := congrFun (congrArg Prod.fst h) i
    rcases mul_eq_zero.mp h2 with h3 | h3
    · omega
    · exact h3

theorem nontriv (ms : List Nat) (h : HasNontrivialTorsion ms) :
    ∃ t : TorsTuple ms, t ≠ torsZero ms := by
  induction ms with
  | nil => exact h.elim
  | cons m rest ih =>
    rcases h with h | h
    · refine ⟨(⟨1, by omega⟩, torsZero rest), fun e => ?_⟩
      have := congrArg (fun t : Fin (m + 1) × TorsTuple rest => t.1.val) e
      exact absurd this Nat.one_ne_zero
    · obtain ⟨t, ht⟩ := ih h
      exact ⟨(⟨0, Nat.succ_pos m⟩, t), fun e => ht (congrArg Prod.snd e)⟩

theorem triv (ms : List Nat) (h : ¬ HasNontrivialTorsion ms) (s t : TorsTuple ms) : s = t := by
  induction ms with
  | nil => rfl
  | cons m rest ih =>
    have h1 : ¬ 1 ≤ m := fun h1 => h (Or.inl h1)
    refine Prod.ext (Fin.ext ?_) (ih (fun h2 => h (Or.inr h2)) _ _)
    have a := s.1.isLt
    have b := t.1.isLt
    omega

theorem castden (a b : Nat) :
    (((a + 1) * (b + 1) - 1 + 1 : Nat) : Int) = ((a : Int) + 1) * (b + 1) := by
  rw [Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos a) (Nat.succ_pos b))]
  push_cast; ring

theorem castden2 (a b : Nat) :
    (((a + 1) * (b + 1) - 1 : Nat) : Int) + 1 = ((a : Int) + 1) * (b + 1) := by
  have h := castden a b
  rw [Nat.cast_add, Nat.cast_one] at h
  exact h

def qadd : QModZ → QModZ → QModZ :=
  Quot.map₂ qFracAdd
    (by
      rintro ⟨x, a⟩ ⟨y, b⟩ ⟨z, c⟩ ⟨q, h⟩
      refine ⟨q, ?_⟩
      simp only [qFracAdd, castden] at h ⊢
      push_cast at h ⊢
      linear_combination ((a : Int) + 1) ^ 2 * h)
    (by
      rintro ⟨x, a⟩ ⟨y, b⟩ ⟨z, c⟩ ⟨q, h⟩
      refine ⟨q, ?_⟩
      simp only [qFracAdd, castden] at h ⊢
      push_cast at h ⊢
      linear_combination ((c : Int) + 1) ^ 2 * h)

def qneg : QModZ → QModZ :=
  Quot.map qFracNeg
    (by
      rintro ⟨x, a⟩ ⟨y, b⟩ ⟨q, h⟩
      refine ⟨-q, ?_⟩
      simp only [qFracNeg] at h ⊢
      linear_combination -h)

def Q : AbGroup where
  G := QModZ
  zero := qModZMk 0 0
  add := qadd
  neg := qneg
  add_assoc := by
    rintro ⟨x, a⟩ ⟨y, b⟩ ⟨z, c⟩
    apply Quot.sound
    refine ⟨0, ?_⟩
    simp only [qFracAdd, castden, castden2]
    push_cast
    ring
  zero_add := by
    rintro ⟨x, a⟩
    apply Quot.sound
    refine ⟨0, ?_⟩
    simp only [qFracAdd, castden]
    push_cast
    ring
  add_left_neg := by
    rintro ⟨x, a⟩
    apply Quot.sound
    refine ⟨0, ?_⟩
    simp only [qFracAdd, qFracNeg, castden]
    push_cast
    ring
  add_comm := by
    rintro ⟨x, a⟩ ⟨y, b⟩
    apply Quot.sound
    refine ⟨0, ?_⟩
    simp only [qFracAdd, castden]
    push_cast
    ring

theorem Q_ok : IsQModZGroup Q := ⟨rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩

def qfr : QModZ → ℚ :=
  Quot.lift (fun x => Int.fract ((x.1 : ℚ) / ((x.2 : ℚ) + 1)))
    (by
      rintro ⟨x, a⟩ ⟨y, b⟩ ⟨q, h⟩
      apply Int.fract_eq_fract.mpr
      refine ⟨q, ?_⟩
      have h' : (x : ℚ) * (b + 1) - y * (a + 1) = q * ((a + 1) * (b + 1)) := by
        exact_mod_cast h
      have ha : (a : ℚ) + 1 ≠ 0 := by positivity
      have hb : (b : ℚ) + 1 ≠ 0 := by positivity
      change (x : ℚ) / (a + 1) - y / (b + 1) = q
      rw [div_sub_div _ _ ha hb, div_eq_iff (mul_ne_zero ha hb)]
      linear_combination h')

theorem qfr_fin (m : Nat) (a : Fin (m + 1)) :
    qfr (qModZMk (a.val : Int) m) = (a.val : ℚ) / ((m : ℚ) + 1) := by
  change Int.fract ((((a.val : Int)) : ℚ) / ((m : ℚ) + 1)) = _
  have h : (a.val : ℚ) < (m : ℚ) + 1 := by exact_mod_cast a.isLt
  rw [Int.cast_natCast]
  apply Int.fract_eq_self.mpr
  exact ⟨by positivity, (div_lt_one (by positivity)).mpr h⟩

theorem mk_inj (m : Nat) (a b : Fin (m + 1))
    (h : qModZMk (a.val : Int) m = qModZMk (b.val : Int) m) : a = b := by
  have h1 := congrArg qfr h
  rw [qfr_fin, qfr_fin] at h1
  have h2 : (m : ℚ) + 1 ≠ 0 := by positivity
  have h3 := (div_left_inj' h2).mp h1
  exact Fin.ext (by exact_mod_cast h3)

theorem mk_add (m : Nat) (a b : Fin (m + 1)) :
    qModZMk ((zmodAdd m a b).val : Int) m =
      qadd (qModZMk (a.val : Int) m) (qModZMk (b.val : Int) m) := by
  apply Quot.sound
  refine ⟨-(((a.val + b.val) / (m + 1) : Nat) : Int), ?_⟩
  have h : (((a.val + b.val) % (m + 1) : Nat) : Int) +
      ((m : Int) + 1) * (((a.val + b.val) / (m + 1) : Nat) : Int) = a.val + b.val := by
    exact_mod_cast Nat.mod_add_div (a.val + b.val) (m + 1)
  simp only [zmodAdd, qFracAdd, castden]
  generalize (a.val + b.val) % (m + 1) = r at h ⊢
  generalize (a.val + b.val) / (m + 1) = s at h ⊢
  push_cast
  linear_combination ((m : Int) + 1) ^ 2 * h

theorem detect (ms : List Nat) (x y : TorsTuple ms) (h : x ≠ y) :
    ∃ f : TorsTuple ms → QModZ, (∀ a b, f (torsAdd ms a b) = qadd (f a) (f b)) ∧ f x ≠ f y := by
  induction ms with
  | nil => exact (h rfl).elim
  | cons m rest ih =>
    by_cases h1 : x.1 = y.1
    · have h2 : x.2 ≠ y.2 := fun h2 => h (Prod.ext h1 h2)
      obtain ⟨f, hf, hn⟩ := ih x.2 y.2 h2
      exact ⟨fun t => f t.2, fun a b => hf a.2 b.2, hn⟩
    · exact ⟨fun t => qModZMk (t.1.val : Int) m, fun a b => mk_add m a.1 b.1,
        fun e => h1 (mk_inj m _ _ e)⟩

theorem detectK (r : Nat) (ms : List Nat) (x y : (fgAbGroup r ms).G) (h : x.2 ≠ y.2) :
    ∃ η : AbHom (fgAbGroup r ms) Q, η.toFun x ≠ η.toFun y := by
  obtain ⟨f, hf, hn⟩ := detect ms x.2 y.2 h
  exact ⟨⟨fun t => f t.2, fun a b => hf a.2 b.2⟩, hn⟩

theorem detect0 (r : Nat) (ms : List Nat) (x : (fgAbGroup r ms).G)
    (h1 : x.1 = fun _ => 0) (h : x ≠ (fgAbGroup r ms).zero) :
    ∃ η : AbHom (fgAbGroup r ms) Q, η.toFun x ≠ Q.zero := by
  obtain ⟨η, hη⟩ := detectK r ms x (fgAbGroup r ms).zero (fun h2 => h (Prod.ext h1 h2))
  exact ⟨η, fun e => hη (e.trans (hom_zero η).symm)⟩

theorem bock (m : Nat) : Nonempty (ExactModKSeq (zmodAbGroup m)
    (prodAbGroup (zmodAbGroup m) (zmodAbGroup m)) (m + 1)) := by
  refine ⟨⟨⟨fun x => (x, (zmodAbGroup m).zero), fun x y => ?_⟩, ⟨fun x => x.2, fun _ _ => rfl⟩,
    fun x => ?_, fun c => ?_, fun x => ?_⟩⟩
  · exact Prod.ext rfl ((zmodAbGroup m).zero_add _).symm
  · constructor
    · intro h
      exact ⟨x, (zmod_kill m _ x (dvd_refl _)).trans (congrArg Prod.fst h).symm⟩
    · rintro ⟨y, hy⟩
      exact Prod.ext (hy.symm.trans (zmod_kill m _ y (dvd_refl _))) rfl
  · constructor
    · intro h
      exact ⟨c.1, Prod.ext rfl h.symm⟩
    · rintro ⟨x, hx⟩
      exact (congrArg Prod.snd hx).symm
  · exact ⟨fun _ => ⟨(x, x), rfl⟩, fun _ => zmod_kill m _ x (dvd_refl _)⟩

end OMA.P312890

open OMA.S_mo_312890 OMA.P312890

theorem OMA.solution : type_of% @OMA.S_mo_312890.main := by
  refine ⟨⟨?_, fun r ms x => fg_tors r ms x, ?_⟩, ⟨?_, bock⟩, ⟨Q, Q_ok, ?_, ?_, ?_⟩, ?_⟩
  · rintro A B ch hB x ⟨n, hn, h⟩
    apply hB n _ hn
    rw [← hom_nsmul, h, hom_zero]
  · intro r ms
    constructor
    · intro h hn
      obtain ⟨t, ht⟩ := nontriv ms hn
      exact ht (congrArg Prod.snd (h ((fun _ => 0), t) ((fun _ => 0), torsZero ms) rfl))
    · intro h x y e
      exact Prod.ext e (triv ms h _ _)
  · intro G M k E
    exact ⟨fun x => (E.im_beta_eq_kTors x).mp, fun x => (E.ker_rho_eq_kG x).mp⟩
  · intro r ms x hx h0
    exact detect0 r ms x ((fg_tors r ms x).mpr hx) h0
  · intro r ms x y
    constructor
    · rintro rfl
      exact ⟨rfl, fun _ => rfl⟩
    · rintro ⟨h1, h2⟩
      by_contra hne
      obtain ⟨η, hη⟩ := detectK r ms x y (fun h3 => hne (Prod.ext h1 h3))
      exact hη (h2 η)
  · intro m K y
    have hy : y ≠ K.zero := fun e => absurd
      (congrArg (fun t : (Fin 1 → Int) × (Fin (m + 1 + 1) × Unit) => t.2.1.val) e) Nat.one_ne_zero
    exact ⟨hy, fg_kill 1 [m + 1] (m + 2) (by simp [tord]) y rfl, rfl, detect0 1 [m + 1] y rfl hy⟩
  · intro m k
    refine ⟨fun x h hk => ?_, fun x h => zmod_kill m k x h⟩
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    change (zmodAbGroup m).add (nsmul (zmodAbGroup m) j x) x = x
    rw [zmod_kill m j x h, (zmodAbGroup m).zero_add]
