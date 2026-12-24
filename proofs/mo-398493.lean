import OMAStatements.S_mo_398493

open OMA.S_mo_398493

namespace OMA.P_mo_398493

def NA : Arith ℕ := ⟨0, Nat.succ, Nat.add, Nat.mul⟩

def N : Model where
  W := Unit
  rel := fun _ _ => True
  refl := fun _ => trivial
  trans := fun _ _ => trivial
  D := fun _ => ℕ
  ar := fun _ => NA
  push := fun _ x => x
  push_id := fun _ _ => rfl
  push_comp := fun _ _ _ => rfl
  push_zero := fun _ => rfl
  push_succ := fun _ _ => rfl
  push_add := fun _ _ _ => rfl
  push_mul := fun _ _ _ => rfl

def Nrob : Robinson N := by
  intro w
  refine ⟨fun _ _ h => Nat.succ.inj h, Nat.succ_ne_zero, ?_, Nat.add_zero, Nat.add_succ, Nat.mul_zero, Nat.mul_succ⟩
  intro x h
  cases x with
  | zero => exact False.elim (h w trivial rfl)
  | succ x => exact ⟨x, rfl⟩

def Nind : Induction N := by
  intro P w ρ hz hs x
  induction x with
  | zero => exact hz
  | succ x ih => exact hs w trivial x ih

def Idx (w : Option Bool) := {b : Bool // w = none ∨ w = some b}
def Rel (w v : Option Bool) := w = none ∨ w = v
def inc {w v : Option Bool} (h : Rel w v) (i : Idx v) : Idx w :=
  ⟨i.val, h.elim Or.inl (fun e => e ▸ i.property)⟩

def A (w : Option Bool) : Arith (Idx w → ℕ) :=
  ⟨fun _ => 0, fun x i => Nat.succ (x i), fun x y i => x i + y i,
    fun x y i => x i * y i⟩

def K : Model where
  W := Option Bool
  rel := Rel
  refl := fun _ => Or.inr rfl
  trans := fun h k => h.elim Or.inl (fun e => e ▸ k)
  D := fun w => Idx w → ℕ
  ar := A
  push := fun h x i => x (inc h i)
  push_id := fun _ _ => rfl
  push_comp := fun _ _ _ => rfl
  push_zero := fun _ => rfl
  push_succ := fun _ _ => rfl
  push_add := fun _ _ _ => rfl
  push_mul := fun _ _ _ => rfl

def leaf (b : Bool) : Idx (some b) := ⟨b, Or.inr rfl⟩

lemma leaf_unique (b : Bool) (i : Idx (some b)) : i = leaf b := by
  apply Subtype.ext
  rcases i.property with h|h
  · contradiction
  · exact (Option.some.inj h).symm

lemma nonemptyIdx (w : Option Bool) : Nonempty (Idx w) := by
  cases w with
  | none => exact ⟨⟨false, Or.inl rfl⟩⟩
  | some b => exact ⟨leaf b⟩

def proj {w : Option Bool} (ρ : ℕ → K.D w) (i : Idx w) : ℕ → ℕ := fun n => ρ n i

lemma proj_cons {w : Option Bool} (ρ : ℕ → K.D w) (x : K.D w) (i : Idx w) :
    proj (cons x ρ) i = cons (x i) (proj ρ i) := by
  funext n; cases n <;> rfl

lemma val_proj {w : Option Bool} (ρ : ℕ → K.D w) (i : Idx w) (t : Term) :
    val (A w) ρ t i = val NA (proj ρ i) t := by
  induction t <;> simp_all [val, A, NA, proj]

lemma nor (p : Formula) (hp : NoOr p) (w : Option Bool) (ρ : ℕ → K.D w) :
    Forces K p w ρ ↔ ∀ i : Idx w, Forces N p () (proj ρ i) := by
  induction p generalizing w with
  | eq s t =>
    change val (A w) ρ s = val (A w) ρ t ↔ _
    simp only [Forces, N]
    constructor
    · intro h i; rw [← val_proj, ← val_proj, h]
    · intro h; funext i; rw [val_proj, val_proj]; exact h i
  | bot =>
    change False ↔ ∀ i : Idx w, False
    exact ⟨False.elim, fun h => let ⟨i⟩ := nonemptyIdx w; h i⟩
  | disj p q => exact False.elim hp
  | conj p q ip iq =>
    simp only [NoOr] at hp
    simp only [Forces, ip hp.1, iq hp.2]
    exact ⟨fun h i => ⟨h.1 i, h.2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩
  | impl p q ip iq =>
    simp only [NoOr] at hp
    constructor
    · intro h i _ _ hi
      have hle : K.rel w (some i.val) := i.property
      have ha : Forces K p (some i.val) (K.push hle ∘ ρ) := (ip hp.1 _ _).2 (fun j => by
        rw [leaf_unique _ j]
        exact hi)
      exact (iq hp.2 _ _).1 (h _ hle ha) (leaf i.val)
    · intro h v hv ha
      apply (iq hp.2 _ _).2
      intro i
      exact h (inc hv i) () trivial ((ip hp.1 _ _).1 ha i)
  | all p ip =>
    constructor
    · intro h i v hv x
      cases v
      have hle : K.rel w (some i.val) := i.property
      have hh := (ip hp _ _).1 (h _ hle (fun _ => x)) (leaf i.val)
      erw [proj_cons] at hh
      exact hh
    · intro h v hv x
      apply (ip hp _ _).2
      intro i
      erw [proj_cons]
      exact h (inc hv i) () trivial (x i)
  | ex p ip =>
    constructor
    · intro ⟨x, hx⟩ i
      refine ⟨x i, ?_⟩
      have hh := (ip hp _ _).1 hx i
      rwa [proj_cons] at hh
    · intro h
      choose x hx using h
      refine ⟨x, (ip hp _ _).2 ?_⟩
      intro i; erw [proj_cons]; exact hx i

lemma Krob : Robinson K := by
  intro w
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y h
    funext i
    exact Nat.succ.inj (congrFun h i)
  · intro x h
    obtain ⟨i⟩ := nonemptyIdx w
    exact Nat.succ_ne_zero _ (congrFun h i)
  · intro x h
    refine ⟨fun i => x i - 1, ?_⟩
    funext i
    have hn : x i ≠ 0 := by
      intro hz
      apply h (some i.val) i.property
      funext j
      rw [leaf_unique _ j]
      exact hz
    change x i = Nat.succ (x i - 1)
    omega
  · intro x; funext i; exact Nat.add_zero _
  · intro x y; funext i; exact Nat.add_succ _ _
  · intro x; funext i; exact Nat.mul_zero _
  · intro x y; funext i; exact Nat.mul_succ _ _

lemma Kstrong : StrongInduction K := by
  intro P w ρ hs x
  have H : ∀ n : ℕ, ∀ v (h : K.rel w v) (x : K.D v),
      (∀ i, x i < n) → Forces K P v (cons x (K.push h ∘ ρ)) := by
    intro n
    induction n with
    | zero =>
      intro v h x hx
      obtain ⟨i⟩ := nonemptyIdx v
      exact False.elim (Nat.not_lt_zero _ (hx i))
    | succ n ih =>
      intro v h x hx
      apply hs v h x
      intro u k y hy
      apply ih u (K.trans h k) y
      intro i
      obtain ⟨z, hz⟩ := hy
      have he : y i + Nat.succ (z i) = x (inc k i) := congrFun hz i
      have := hx (inc k i)
      omega
  letI : Finite (Idx w) := Subtype.finite
  obtain ⟨n, hn⟩ := Finite.exists_le x
  exact H (n+1) w (K.refl w) x (fun i => Nat.lt_succ_of_le (hn i))

def P : Formula := .disj (.eq (.var 0) .zero) (.ex (.eq (.var 1) (.succ (.var 0))))

lemma Knotind : ¬ Induction K := by
  intro h
  let ρ : ℕ → K.D none := fun _ _ => 0
  let x : K.D none := fun i => if i.val then 1 else 0
  have hh := h P none ρ (Or.inl rfl) (fun v hv y _ => Or.inr ⟨y, rfl⟩) x
  rcases hh with he|⟨y, hy⟩
  · have hz : (1 : ℕ) = 0 := congrFun he ⟨true, Or.inl rfl⟩
    omega
  · have hz : (0 : ℕ) = Nat.succ (y ⟨false, Or.inl rfl⟩) := congrFun hy ⟨false, Or.inl rfl⟩
    omega

end OMA.P_mo_398493

open OMA.P_mo_398493

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_398493.main) := by
  rintro ⟨Γ, hn, he⟩
  have hm := ((he N).2 ⟨Nrob, Nind⟩).2.2
  apply Knotind ((he K).1 ⟨Krob, Kstrong, ?_⟩).2
  intro p hp w ρ
  exact (nor p (hn p hp) w ρ).2 (fun i => hm p hp () (proj ρ i))
