import OMAStatements.S_arxiv_2012_15502

-- Credit: @342zhuyongqi
-- Benjamini, Fraczyk and Kun, Conjecture 1.1
-- Construct a bounded-fibre expansion of an endpoint graph of high girth.
-- All probabilities below are counts on finite product spaces.
-- Marking.walk_terminals chooses the separated terminal blocks.
-- UniformGirth.from_terminals selects walks and constructs an edge list.
-- UniformGirth.all_graphs makes every parameter choice uniform in the graph.
-- The last part transfers the estimates to SimpleGraph and real logarithms.

-- CycleBound
namespace CycleBound
variable {V : Type} {A B : Type}
def total (s : List A) (f : A → Nat) : Nat := (s.map f).sum
theorem total_cons (a : A) (s : List A) (f : A → Nat) :
    total (a :: s) f = f a + total s f := by
  simp [total]
theorem total_append (s t : List A) (f : A → Nat) :
    total (s ++ t) f = total s f + total t f := by
  simp [total]
theorem total_flatMap (s : List A) (g : A → List B) (f : B → Nat) :
    total (s.flatMap g) f = total s (fun x => total (g x) f) := by
  induction s with
  | nil => rfl
  | cons x s ih => rw [List.flatMap_cons, total_append, ih, total_cons]
theorem total_map (s : List A) (g : A → B) (f : B → Nat) :
    total (s.map g) f = total s (fun x => f (g x)) := by
  simp [total, Function.comp_def]
theorem total_const (s : List A) (c : Nat) :
    total s (fun _ => c) = s.length * c := by
  induction s with
  | nil => simp [total]
  | cons a s ih => rw [total_cons, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]
theorem total_mul (s : List A) (f : A → Nat) (c : Nat) :
    total s (fun a => c * f a) = c * total s f := by
  induction s with
  | nil => simp [total]
  | cons a s ih => rw [total_cons, ih, total_cons, Nat.mul_add]
theorem total_mul_right (s : List A) (f : A → Nat) (c : Nat) :
    total s (fun a => f a * c) = total s f * c := by
  induction s with
  | nil => simp [total]
  | cons a s ih => rw [total_cons, ih, total_cons, Nat.add_mul]
theorem total_le (s : List A) (f g : A → Nat) (h : ∀ a, f a ≤ g a) :
    total s f ≤ total s g := by
  induction s with
  | nil => exact Nat.le_refl _
  | cons a s ih =>
    rw [total_cons, total_cons]
    exact Nat.add_le_add (h a) ih
theorem total_perm {s t : List A} (f : A → Nat) (h : s.Perm t) :
    total s f = total t f := by
  induction h with
  | nil => rfl
  | cons x h ih => rw [total_cons, ih, total_cons]
  | swap x y l => rw [total_cons, total_cons, total_cons, total_cons, Nat.add_left_comm]
  | trans _ _ h₁ h₂ => exact h₁.trans h₂
theorem total_subset [DecidableEq A] {s t : List A} (f : A → Nat)
    (hn : s.Nodup) (h : ∀ a ∈ s, a ∈ t) : total s f ≤ total t f := by
  induction s generalizing t with
  | nil => exact Nat.zero_le _
  | cons a s ih =>
    obtain ⟨ha,hs⟩ := List.nodup_cons.mp hn
    have ht : a ∈ t := h a (by simp)
    rw [total_perm f (List.perm_cons_erase ht), total_cons, total_cons]
    apply Nat.add_le_add_left
    apply ih hs
    intro b hb
    have hne : b ≠ a := by
      intro hba
      exact ha (hba ▸ hb)
    exact (List.mem_erase_of_ne hne).mpr (h b (by simp [hb]))
structure Arc (V : Type) where
  src : V
  dst : V
  slot : Nat
  deriving DecidableEq
def choices (d : Nat) (x y : V) : List (Arc V) :=
  (List.range d).map (fun a => ⟨x,y,a⟩) ++ (List.range d).map (fun a => ⟨y,x,a⟩)
def weight (W : V → V → Nat) (p : List (Arc V)) : Nat :=
  (p.map (fun e => W e.src e.dst)).prod
theorem choices_total (W : V → V → Nat) (d : Nat) (x y : V) :
    total (choices d x y) (fun e => W e.src e.dst) = d * W x y + d * W y x := by
  unfold choices
  rw [total_append, total_map, total_map]
  simp [total_const]
theorem choice_bound (W : V → V → Nat) (z : V → Nat) (R d : Nat)
    (hz : ∀ x, 0 < z x) (hr : ∀ x y, z x ≤ R * z y)
    (hb : ∀ x y, z x * W x y = z y * W y x) (x y : V) :
    d * W x y + d * W y x ≤ 2 * R * d * W x y := by
  have aux (u : V) (hu : z u ≤ R * z y) :
      z u * W x y ≤ z y * (R * W x y) := by
    have h := Nat.mul_le_mul_right (W x y) hu
    rw [Nat.mul_comm R (z y), Nat.mul_assoc] at h
    exact h
  have hd : W x y ≤ R * W x y :=
    Nat.le_of_mul_le_mul_left (aux y (hr y y)) (hz y)
  have he : W y x ≤ R * W x y := by
    apply Nat.le_of_mul_le_mul_left _ (hz y)
    rw [← hb x y]
    exact aux x (hr x y)
  have h := Nat.add_le_add (Nat.mul_le_mul_left d hd) (Nat.mul_le_mul_left d he)
  rw [← Nat.two_mul, Nat.mul_left_comm d R, ← Nat.mul_assoc R, ← Nat.mul_assoc,
      ← Nat.mul_assoc] at h
  exact h
variable [DecidableEq V]
def power (vs : List V) (W : V → V → Nat) : Nat → V → V → Nat
  | 0, x, y => if x = y then 1 else 0
  | k+1, x, y => total vs fun z => W x z * power vs W k z y
def walks (vs : List V) (d : Nat) : Nat → V → V → List (List (Arc V))
  | 0, x, y => if x = y then [[]] else []
  | k+1, x, y =>
      vs.flatMap fun z => (choices d x z).flatMap fun e =>
        (walks vs d k z y).map (fun p => e :: p)
theorem walks_succ (vs : List V) (W : V → V → Nat) (d k : Nat) (x y : V) :
    total (walks vs d (k+1) x y) (weight W) =
      total vs (fun u => (d * W x u + d * W u x) * total (walks vs d k u y) (weight W)) := by
  rw [walks, total_flatMap]
  congr 1
  funext u
  rw [total_flatMap]
  have h (e : Arc V) :
      total ((walks vs d k u y).map (fun p => e :: p)) (weight W) =
      W e.src e.dst * total (walks vs d k u y) (weight W) := by
    rw [total_map, ← total_mul]
    simp [weight]
  simp only [h]
  rw [total_mul_right, choices_total]
theorem walk_bound (vs : List V) (W : V → V → Nat) (z : V → Nat) (R d k : Nat)
    (hz : ∀ x, 0 < z x) (hr : ∀ x y, z x ≤ R * z y)
    (hb : ∀ x y, z x * W x y = z y * W y x) (x y : V) :
    total (walks vs d k x y) (weight W) ≤ (2 * R * d)^k * power vs W k x y := by
  induction k generalizing x with
  | zero =>
    by_cases h : x = y <;> simp [walks, power, h, total, weight]
  | succ k ih =>
    rw [walks_succ, power, ← total_mul]
    apply total_le
    intro u
    have h := Nat.mul_le_mul (choice_bound W z R d hz hr hb x u) (ih u)
    exact Nat.le_trans h (by
      rw [Nat.pow_succ]
      apply Nat.le_of_eq
      ac_rfl)
inductive Trace (vs : List V) (d : Nat) : Nat → V → V → List (Arc V) → Prop where
  | nil (x : V) : Trace vs d 0 x x []
  | cons {k : Nat} {x u y : V} {e : Arc V} {p : List (Arc V)}
      (hu : u ∈ vs) (hslot : e.slot < d)
      (he : (e.src = x ∧ e.dst = u) ∨ (e.src = u ∧ e.dst = x))
      (tail : Trace vs d k u y p) :
      Trace vs d (k+1) x y (e :: p)
theorem trace_mem {vs : List V} {d k : Nat} {x y : V} {p : List (Arc V)}
    (h : Trace vs d k x y p) : p ∈ walks vs d k x y := by
  induction h with
  | nil x => simp [walks]
  | @cons k x u y e p hu hslot he tail ih =>
    rw [walks]
    apply List.mem_flatMap.mpr
    refine ⟨u, hu, List.mem_flatMap.mpr ⟨e, ?_, List.mem_map.mpr ⟨p, ih, rfl⟩⟩⟩
    rw [choices, List.mem_append]
    rcases e with ⟨a,b,t⟩
    change (a = x ∧ b = u) ∨ (a = u ∧ b = x) at he
    rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact Or.inl (List.mem_map.mpr ⟨t, List.mem_range.mpr hslot, rfl⟩)
    · exact Or.inr (List.mem_map.mpr ⟨t, List.mem_range.mpr hslot, rfl⟩)
theorem certificate_bound (vs : List V) (W : V → V → Nat) (z : V → Nat) (R d k : Nat)
    (hz : ∀ x, 0 < z x) (hr : ∀ x y, z x ≤ R * z y)
    (hb : ∀ x y, z x * W x y = z y * W y x)
    (i : V) (family : List (List (Arc V))) (huniq : family.Nodup)
    (hroot : ∀ p ∈ family, Trace vs d k i i p) :
    total family (weight W) ≤ (2 * R * d)^k * power vs W k i i := by
  apply Nat.le_trans _ (walk_bound vs W z R d k hz hr hb i i)
  exact total_subset (weight W) huniq (fun p hp => trace_mem (hroot p hp))
def scaledSum (m : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => m * scaledSum m f n + f (n+1)
theorem scaled_split (m N R g : Nat) (f a b : Nat → Nat)
    (h : ∀ k, 1 ≤ k → k ≤ g → N * f k ≤ R * a k + N * b k) :
    N * scaledSum m f g ≤ R * scaledSum m a g + N * scaledSum m b g := by
  induction g with
  | zero => simp [scaledSum]
  | succ g ih =>
    have ih' := ih (fun k hp hk => h k hp (Nat.le_succ_of_le hk))
    calc
      _ = m * (N * scaledSum m f g) + N * f (g+1) := by
        rw [scaledSum, Nat.mul_add, Nat.mul_left_comm N m]
      _ ≤ m * (R * scaledSum m a g + N * scaledSum m b g) +
          (R * a (g+1) + N * b (g+1)) :=
        Nat.add_le_add (Nat.mul_le_mul_left m ih') (h (g+1) (by omega) (Nat.le_refl _))
      _ = _ := by
        rw [scaledSum, scaledSum]
        simp only [Nat.mul_add]
        ac_rfl
theorem large_series (m B g : Nat) (hB : 2 ≤ B) :
    scaledSum m (fun k => B^k * m^k) g ≤ 2 * B^g * m^g := by
  induction g with
  | zero => exact Nat.zero_le _
  | succ g ih =>
    have h₁ : m * scaledSum m (fun k => B^k * m^k) g ≤ B^(g+1) * m^(g+1) := by
      calc
        _ ≤ m * (2 * B^g * m^g) := Nat.mul_le_mul_left _ ih
        _ ≤ m * (B * B^g * m^g) :=
            Nat.mul_le_mul_left m (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hB))
        _ = _ := by rw [Nat.pow_succ, Nat.pow_succ]; ac_rfl
    rw [scaledSum, Nat.mul_assoc 2, Nat.two_mul]
    exact Nat.add_le_add h₁ (Nat.le_refl _)
theorem small_series_aux (m q g : Nat) (hq : 2 * q ≤ m) :
    m * scaledSum m (fun k => q^k) g + 2 * q^(g+1) ≤ 2 * q * m^g := by
  induction g with
  | zero => simp [scaledSum]
  | succ g ih =>
    have h₁ : 2 * q^(g+1+1) ≤ m * q^(g+1) := by
      rw [Nat.pow_succ q (g+1), Nat.mul_comm (q^(g+1)), ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ hq
    calc
      _ ≤ m * scaledSum m (fun k => q^k) (g+1) + m * q^(g+1) :=
          Nat.add_le_add (Nat.le_refl _) h₁
      _ = m * (m * scaledSum m (fun k => q^k) g + 2 * q^(g+1)) := by
        rw [scaledSum, Nat.two_mul]
        simp only [Nat.mul_add]
        ac_rfl
      _ ≤ m * (2 * q * m^g) := Nat.mul_le_mul_left m ih
      _ = _ := by rw [Nat.pow_succ]; ac_rfl
theorem spectral_sum (m N R B q g : Nat) (f : Nat → Nat)
    (hB : 2 ≤ B) (hq : 2 * q ≤ m)
    (hb : ∀ k, 1 ≤ k → k ≤ g → N * f k ≤ R * (B^k * m^k) + N * q^k) :
    N * m * scaledSum m f g ≤ (2 * R * B^g * m + 2 * N * q) * m^g := by
  have hs := scaled_split m N R g f (fun k => B^k * m^k) (fun k => q^k) hb
  have hsmall : m * scaledSum m (fun k => q^k) g ≤ 2 * q * m^g :=
    Nat.le_trans (Nat.le_add_right _ _) (small_series_aux m q g hq)
  calc
    _ = m * (N * scaledSum m f g) := by ac_rfl
    _ ≤ m * (R * scaledSum m (fun k => B^k * m^k) g +
          N * scaledSum m (fun k => q^k) g) := Nat.mul_le_mul_left _ hs
    _ = m * R * scaledSum m (fun k => B^k * m^k) g +
          N * (m * scaledSum m (fun k => q^k) g) := by rw [Nat.mul_add]; ac_rfl
    _ ≤ m * R * (2 * B^g * m^g) + N * (2 * q * m^g) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (large_series m B g hB))
          (Nat.mul_le_mul_left N hsmall)
    _ = _ := by rw [Nat.add_mul]; ac_rfl
theorem total_le_on (s : List A) (f g : A → Nat) (h : ∀ a ∈ s, f a ≤ g a) :
    total s f ≤ total s g := by
  induction s with
  | nil => exact Nat.le_refl _
  | cons a s ih =>
    rw [total_cons, total_cons]
    exact Nat.add_le_add (h a (by simp)) (ih (fun b hb => h b (by simp [hb])))
omit [DecidableEq V] in
theorem trace_length {vs : List V} {d k : Nat} {x y : V} {p : List (Arc V)}
    (h : Trace vs d k x y p) : p.length = k := by
  induction h with
  | nil x => rfl
  | cons _ _ _ _ ih => rw [List.length_cons, ih]
def charge (W : V → V → Nat) (sources : List (Arc V) → List V)
    (p : List (Arc V)) : Nat := 3 ^ (sources p).length * weight W p
theorem charge_bound (vs : List V) (W : V → V → Nat) (z : V → Nat)
    (R d k : Nat) (hz : ∀ x, 0 < z x) (hr : ∀ x y, z x ≤ R * z y)
    (hb : ∀ x y, z x * W x y = z y * W y x)
    (i : V) (family : List (List (Arc V))) (huniq : family.Nodup)
    (hroot : ∀ p ∈ family, Trace vs d k i i p)
    (sources : List (Arc V) → List V)
    (hs : ∀ p ∈ family, (sources p).Nodup ∧ sources p ⊆ p.map Arc.src) :
    total family (charge W sources) ≤ (3 * (2 * R * d))^k * power vs W k i i := by
  have h := certificate_bound vs W z R d k hz hr hb i family huniq hroot
  calc
    _ ≤ total family (fun p => 3^k * weight W p) := by
      apply total_le_on
      intro p hp
      have hlen := (hs p hp).1.length_le_of_subset (hs p hp).2
      rw [List.length_map, trace_length (hroot p hp)] at hlen
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 3 > 0) hlen)
    _ = 3^k * total family (weight W) := total_mul _ _ _
    _ ≤ 3^k * ((2 * R * d)^k * power vs W k i i) := Nat.mul_le_mul_left _ h
    _ = _ := by rw [Nat.mul_pow 3 (2 * R * d)]; ac_rfl
theorem short_cycle_bound (vs : List V) (W : V → V → Nat) (z : V → Nat)
    (R d g N m a B : Nat) (i : V)
    (hz : ∀ x, 0 < z x) (hr : ∀ x y, z x ≤ R * z y)
    (hb : ∀ x y, z x * W x y = z y * W y x)
    (hBdef : B = 3 * (2 * R * d)) (hB : 2 ≤ B) (ha : 2 * (B * a) ≤ m)
    (hdiag : ∀ k, 1 ≤ k → k ≤ g → N * power vs W k i i ≤ R * m^k + N * a^k)
    (family : Nat → List (List (Arc V))) (sources : List (Arc V) → List V)
    (hcert : ∀ k, 1 ≤ k → k ≤ g → (family k).Nodup ∧
      (∀ p ∈ family k, Trace vs d k i i p) ∧
      (∀ p ∈ family k, (sources p).Nodup ∧ sources p ⊆ p.map Arc.src)) :
    N * m * scaledSum m (fun k => total (family k) (charge W sources)) g ≤
      (2 * R * B^g * m + 2 * N * (B * a)) * m^g := by
  apply spectral_sum m N R B (B*a) g _ hB ha
  intro k hk hg
  obtain ⟨hn, ht, hs⟩ := hcert k hk hg
  have hw := charge_bound vs W z R d k hz hr hb i (family k) hn ht sources hs
  rw [← hBdef] at hw
  calc
    _ ≤ N * (B^k * power vs W k i i) := Nat.mul_le_mul_left N hw
    _ = B^k * (N * power vs W k i i) := Nat.mul_left_comm _ _ _
    _ ≤ B^k * (R * m^k + N * a^k) := Nat.mul_le_mul_left _ (hdiag k hk hg)
    _ = _ := by rw [Nat.mul_add, Nat.mul_pow B a]; ac_rfl
theorem short_cycle_budget (vs : List V) (W : V → V → Nat) (z : V → Nat)
    (R d g N m a B : Nat) (i : V)
    (hz : ∀ x, 0 < z x) (hr : ∀ x y, z x ≤ R * z y)
    (hb : ∀ x y, z x * W x y = z y * W y x)
    (hBdef : B = 3 * (2 * R * d)) (hB : 2 ≤ B)
    (hN : 0 < N) (hm : 0 < m) (hcut : 64 * R * B^g ≤ N) (ha : 64 * (B * a) ≤ m)
    (hdiag : ∀ k, 1 ≤ k → k ≤ g → N * power vs W k i i ≤ R * m^k + N * a^k)
    (family : Nat → List (List (Arc V))) (sources : List (Arc V) → List V)
    (hcert : ∀ k, 1 ≤ k → k ≤ g → (family k).Nodup ∧
      (∀ p ∈ family k, Trace vs d k i i p) ∧
      (∀ p ∈ family k, (sources p).Nodup ∧ sources p ⊆ p.map Arc.src)) :
    16 * scaledSum m (fun k => total (family k) (charge W sources)) g ≤ m^g := by
  have ha' : 2 * (B * a) ≤ m := by omega
  have h := short_cycle_bound vs W z R d g N m a B i hz hr hb hBdef hB ha' hdiag
    family sources hcert
  have ht : 16 * (2 * R * B^g * m + 2 * N * (B * a)) ≤ N * m := by
    have h₁ : 64 * (R * B^g * m) ≤ N * m := by
      rw [← Nat.mul_assoc, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ hcut
    have h₂ : 64 * (N * (B * a)) ≤ N * m := by
      rw [Nat.mul_left_comm]
      exact Nat.mul_le_mul_left _ ha
    rw [Nat.mul_assoc 2 R, Nat.mul_assoc 2, Nat.mul_assoc 2]
    omega
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hN hm)
  rw [Nat.mul_left_comm (N*m) 16]
  apply Nat.le_trans (Nat.mul_le_mul_left 16 h)
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ ht
theorem cutoff_of_squares (R B g N : Nat)
    (hN : (64 * R)^2 ≤ N) (hg : B^(2*g) ≤ N) : 64 * R * B^g ≤ N := by
  rw [Nat.mul_comm 2 g, Nat.pow_mul] at hg
  have h := Nat.mul_le_mul hN hg
  rw [← Nat.mul_pow, ← Nat.pow_two N] at h
  exact Nat.le_of_not_lt (fun he =>
    Nat.not_lt_of_ge h (Nat.pow_lt_pow_left he (by decide : 2 ≠ 0)))
end CycleBound
-- SourceLLL
namespace SourceLLL
variable {Ω E : Type}
def mass (a : Ω → Bool) : List Ω → Rat
  | [] => 0
  | w :: ws => (if a w then 1 else 0) + mass a ws
theorem nonneg (a : Ω → Bool) (ws : List Ω) : 0 ≤ mass a ws := by
  induction ws with
  | nil => exact Rat.le_refl
  | cons w ws ih => simp only [mass]; split <;> grind
theorem unionBound (ws : List Ω) (a b c : Ω → Bool)
    (h : ∀ w, a w → b w ∨ c w) : mass a ws ≤ mass b ws + mass c ws := by
  induction ws with
  | nil => simp [mass] <;> grind
  | cons w ws ih =>
    have := h w
    simp only [mass]
    split <;> split <;> split <;> grind
theorem mono (ws : List Ω) (a b : Ω → Bool) (h : ∀ w, a w → b w) :
    mass a ws ≤ mass b ws := by
  induction ws with
  | nil => exact Rat.le_refl
  | cons w ws ih =>
    have := h w
    simp only [mass]
    split <;> split <;> grind
variable (bad : E → Ω → Bool) (src : E → List Nat) (p : E → Rat)
def good (S : List E) (w : Ω) := S.all fun e => !(bad e w)
def hit (e : E) (S : List E) (w : Ω) := bad e w && good bad S w
def cost (e : E) := p e * (2:Rat) ^ (src e).length
def load (i : Nat) : List E → Rat
  | [] => 0
  | e :: S => (if i ∈ src e then cost src p e else 0) + load i S
def dropAt (i : Nat) (S : List E) := S.filter fun e => decide (i ∉ src e)
def strip : List Nat → List E → List E
  | [], S => S
  | i :: is, S => strip is (dropAt src i S)
theorem strip_sub (I : List Nat) (S : List E) : (strip src I S).Sublist S := by
  induction I generalizing S with
  | nil => exact List.Sublist.refl _
  | cons i is ih => exact (ih _).trans List.filter_sublist
theorem strip_disjoint (I : List Nat) (S : List E) :
    ∀ f ∈ strip src I S, ∀ i ∈ I, i ∉ src f := by
  induction I generalizing S with
  | nil => simp
  | cons i is ih =>
    intro f hf j hj
    rcases List.mem_cons.mp hj with e | hj
    · subst j
      have hm := (strip_sub src is (dropAt src i S)).subset hf
      exact of_decide_eq_true (List.mem_filter.mp hm).2
    · exact ih _ f hf j hj
theorem load_mono (hp : ∀ e, 0 ≤ p e) (i : Nat) {S T : List E}
    (h : S.Sublist T) : load src p i S ≤ load src p i T := by
  induction h with
  | slnil => exact Rat.le_refl
  | cons e h ih =>
    have hc : 0 ≤ cost src p e := Rat.mul_nonneg (hp e) (Rat.pow_nonneg (by decide))
    simp only [load]; split <;> grind
  | cons_cons e h ih => simp only [load]; grind
variable (ws : List Ω)
theorem charge (i : Nat) (S T : List E)
    (bound : ∀ e ∈ S, i ∈ src e →
      mass (hit bad e T) ws ≤ cost src p e * mass (good bad T) ws) :
    mass (good bad T) ws ≤
      mass (fun w => good bad T w && good bad (S.filter fun e => decide (i ∈ src e)) w) ws
      + load src p i S * mass (good bad T) ws := by
  induction S with
  | nil => simp [load, good, Rat.add_zero]; exact Rat.le_refl
  | cons e S ih =>
    have h := ih (fun f hf => bound f (List.mem_cons_of_mem e hf))
    by_cases he : i ∈ src e
    · have hb := bound e (by simp) he
      let C := S.filter fun f => decide (i ∈ src f)
      have hu := unionBound ws (fun w => good bad T w && good bad C w)
        (fun w => good bad T w && good bad (e :: C) w) (hit bad e T) (by
          intro w hw
          simp only [hit, good, List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at *
          cases ha : bad e w <;> simp [hw])
      simp only [List.filter_cons, he, decide_true, ↓reduceIte, load]
      unfold C at hu
      rw [Rat.add_mul]
      grind
    · simpa [List.filter_cons, he, load, Rat.zero_add] using h
def BoundedAt (S : List E) : Prop := ∀ e,
  mass (hit bad e S) ws ≤ cost src p e * mass (good bad S) ws
theorem step (S : List E) (i : Nat) (budget : 2 * load src p i S ≤ 1)
    (ih : ∀ T, List.Sublist T S → T.length < S.length → BoundedAt bad src p ws T) :
    mass (good bad (dropAt src i S)) ws ≤ 2 * mass (good bad S) ws := by
  let T := dropAt src i S
  have h := charge bad src p ws i S T (fun e he hi => by
    have lt : T.length < S.length :=
      List.length_filter_lt_length_iff_exists.mpr ⟨e, he, by simp [hi]⟩
    exact ih T List.filter_sublist lt e)
  let C := S.filter fun f => decide (i ∈ src f)
  have hmono := mono ws (fun w => good bad T w && good bad C w)
    (good bad S) (by
      intro w hw
      simp only [good, Bool.and_eq_true, List.all_eq_true] at hw ⊢
      intro e he
      by_cases hsrc : i ∈ src e
      · exact hw.2 e (List.mem_filter.mpr ⟨he, by simp [hsrc]⟩)
      · exact hw.1 e (List.mem_filter.mpr ⟨he, by simp [hsrc]⟩))
  have mul := Rat.mul_le_mul_of_nonneg_right budget (nonneg (good bad T) ws)
  unfold C at hmono
  change mass (good bad T) ws ≤ _
  grind
def Lopside : Prop := ∀ (e : E) (S : List E),
    (∀ f ∈ S, ∀ i ∈ src e, i ∉ src f) →
    mass (hit bad e S) ws ≤ p e * mass (good bad S) ws
theorem conditional_bound (hp : ∀ e, 0 ≤ p e) (hl : Lopside bad src p ws)
    (S : List E) (budget : ∀ i, 2 * load src p i S ≤ 1) :
    BoundedAt bad src p ws S := by
  suffices aux : ∀ n T, List.length T ≤ n → T.Sublist S → BoundedAt bad src p ws T from
    aux S.length S (by omega) (.refl _)
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro T hT sub
    have many : ∀ (I : List Nat) (U : List E), U.Sublist T →
      mass (good bad (strip src I U)) ws ≤ (2:Rat)^I.length * mass (good bad U) ws := by
      intro I
      induction I with
      | nil =>
        intro U _
        simp only [strip, List.length_nil, Rat.pow_zero, Rat.one_mul]
        exact Rat.le_refl
      | cons i I recI =>
        intro U su
        have len := su.length_le
        have bu : 2 * load src p i U ≤ 1 := Rat.le_trans
          (Rat.mul_le_mul_of_nonneg_left (load_mono src p hp i (su.trans sub)) (by decide)) (budget i)
        have st := step bad src p ws U i bu (fun V sv hv =>
          ih V.length (by omega) V (by omega) (sv.trans (su.trans sub)))
        have m := Rat.mul_le_mul_of_nonneg_left st (Rat.pow_nonneg (a:=(2:Rat)) (n:=I.length) (by decide))
        rw [strip, List.length_cons, Rat.pow_succ, Rat.mul_assoc]
        exact Rat.le_trans (recI _ (List.filter_sublist.trans su)) m
    intro e
    have hm := mono ws (hit bad e T) (hit bad e (strip src (src e) T)) (by
      intro w hw
      simp only [hit, good, Bool.and_eq_true, List.all_eq_true] at hw ⊢
      exact ⟨hw.1, fun f hf => hw.2 f ((strip_sub src (src e) T).subset hf)⟩)
    have hb := hl e _ (strip_disjoint src (src e) T)
    rw [cost, Rat.mul_assoc]
    exact Rat.le_trans hm (Rat.le_trans hb
      (Rat.mul_le_mul_of_nonneg_left (many (src e) T (.refl _)) (hp e)))
theorem avoid_positive (hp : ∀ e, 0 ≤ p e) (hl : Lopside bad src p ws)
    (S : List E) (budget : ∀ i, 2 * load src p i S ≤ 1)
    (hs : ∀ e ∈ S, src e ≠ []) (hw : ws ≠ []) :
    0 < mass (good bad S) ws := by
  induction S with
  | nil =>
    cases ws with
    | nil => contradiction
    | cons w ws =>
      have nn := nonneg (good bad ([] : List E)) ws
      rw [mass, if_pos (show good bad [] w = true from rfl)]
      grind
  | cons e S ih =>
    have bs : ∀ i, 2 * load src p i S ≤ 1 := fun i =>
      Rat.le_trans (Rat.mul_le_mul_of_nonneg_left
        (load_mono src p hp i ((List.Sublist.refl S).cons e)) (by decide)) (budget i)
    have pos := ih bs (fun f hf => hs f (.tail e hf))
    have hb := conditional_bound bad src p ws hp hl S bs e
    have hu := unionBound ws (good bad S) (good bad (e :: S)) (hit bad e S) (by
      intro w hw'
      simp only [good, hit, List.all_cons] at hw' ⊢
      cases h : bad e w <;> simp [hw'])
    have he := hs e (by simp)
    obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil _ he
    have nn : 0 ≤ load src p i S := by
      have h := load_mono src p hp i (List.nil_sublist (l:=S))
      exact h
    have b := budget i
    simp only [load, hi, ↓reduceIte] at b
    have hc : 2 * cost src p e ≤ 1 := by grind
    have hm := Rat.mul_le_mul_of_nonneg_right hc (Rat.le_of_lt pos)
    grind
theorem avoid (hp : ∀ e, 0 ≤ p e) (hl : Lopside bad src p ws)
    (S : List E) (budget : ∀ i, 2 * load src p i S ≤ 1)
    (hs : ∀ e ∈ S, src e ≠ []) (hw : ws ≠ []) :
    ∃ w ∈ ws, ∀ e ∈ S, bad e w = false := by
  have hpos := avoid_positive bad src p ws hp hl S budget hs hw
  suffices aux : ∀ L : List Ω, 0 < mass (good bad S) L →
      ∃ w ∈ L, good bad S w = true by
    obtain ⟨w, hmem, hgood⟩ := aux ws hpos
    exact ⟨w, hmem, by simpa [good, List.all_eq_true] using hgood⟩
  intro L
  induction L with
  | nil => intro h; rw [mass] at h; grind
  | cons w L ih =>
    intro h
    by_cases hg : good bad S w = true
    · exact ⟨w, by simp, hg⟩
    · rw [mass, if_neg hg, Rat.zero_add] at h
      obtain ⟨u, hu, hv⟩ := ih h
      exact ⟨u, by simp [hu], hv⟩
end SourceLLL
namespace SourceLLL
variable {α E : Type}
abbrev Assignment (α : Type) := Nat → α
def setCoord (i : Nat) (x : α) (w : Assignment α) : Assignment α :=
  fun j => if j = i then x else w j
def extend (i : Nat) (xs : List α) (W : List (Assignment α)) :=
  xs.flatMap fun x => W.map (setCoord i x)
def productSpace (w₀ : Assignment α) (choices : Nat → List α) :
    List Nat → List (Assignment α)
  | [] => [w₀]
  | i :: I => extend i (choices i) (productSpace w₀ choices I)
def Supported (f : Assignment α → Bool) (I : List Nat) : Prop :=
  ∀ w v, (∀ i ∈ I, w i = v i) → f w = f v
theorem restrict_support {f : Assignment α → Bool} {I : List Nat}
    (h : Supported f I) (i : Nat) (x : α) :
    Supported (fun w => f (setCoord i x w)) I := by
  intro w v hw
  apply h
  intro j hj
  simp [setCoord, hw j hj]
def total (W : List (Assignment α)) := mass (fun _ => true) W
theorem positive_total (W : List (Assignment α)) (hne : W ≠ []) : 0 < total W := by
  cases W with
  | nil => contradiction
  | cons w W =>
    have := nonneg (fun _ => true) W
    rw [total, mass, if_pos rfl]
    grind
theorem nonempty_product (w₀ : Assignment α) (choices : Nat → List α) (I : List Nat)
    (hne : ∀ i ∈ I, choices i ≠ []) : productSpace w₀ choices I ≠ [] := by
  induction I with
  | nil => simp [productSpace]
  | cons i I ih =>
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ (hne i (by simp))
    intro h
    exact ih (fun j hj => hne j (.tail i hj))
      (List.map_eq_nil_iff.mp (List.flatMap_eq_nil_iff.mp h x hx))
theorem mass_append (f : α → Bool) (X Y : List α) :
    mass f (X ++ Y) = mass f X + mass f Y := by
  induction X with
  | nil => simp [mass, Rat.zero_add]
  | cons x X ih => simp only [List.cons_append, mass, ih, Rat.add_assoc]
theorem mass_map {β : Type} (f : β → Bool) (m : α → β) (W : List α) :
    mass f (W.map m) = mass (fun w => f (m w)) W := by
  induction W <;> simp_all [mass]
def Factorizes (W : List (Assignment α)) : Prop :=
  ∀ (f g : Assignment α → Bool) (I J : List Nat),
    Supported f I → Supported g J → (∀ i ∈ I, i ∉ J) →
    mass (fun w => f w && g w) W * total W = mass f W * mass g W
theorem average_one (W : List (Assignment α)) (hW : Factorizes W)
    (f g : Assignment α → Bool) (I J : List Nat) (hf : Supported f I)
    (hg : Supported g J) (hd : ∀ j ∈ I, j ∉ J) (i : Nat) (hi : i ∉ I) (xs : List α) :
    mass (fun w => f w && g w) (extend i xs W) * total W =
      mass f W * mass g (extend i xs W) := by
  induction xs with
  | nil => simp [extend, mass, Rat.zero_mul, Rat.mul_zero]
  | cons x xs ih =>
    have fx : ∀ w, f (setCoord i x w) = f w := by
      intro w
      apply hf
      intro j hj
      have h : j ≠ i := fun h => hi (h ▸ hj)
      simp [setCoord, h]
    have hc := hW f _ I J hf (restrict_support hg i x) hd
    change mass _ (W.map (setCoord i x) ++ extend i xs W) * total W =
      mass f W * mass g (W.map (setCoord i x) ++ extend i xs W)
    rw [mass_append, mass_append, Rat.add_mul, Rat.mul_add, mass_map, mass_map]
    simp only [fx, ih, hc]
theorem factor_step (W : List (Assignment α)) (hW : Factorizes W) (hpos : 0 < total W)
    (f g : Assignment α → Bool) (I J : List Nat) (hf : Supported f I)
    (hg : Supported g J) (hd : ∀ j ∈ I, j ∉ J) (i : Nat) (hi : i ∉ I) (xs : List α) :
    mass (fun w => f w && g w) (extend i xs W) * total (extend i xs W) =
      mass f (extend i xs W) * mass g (extend i xs W) := by
  have h := average_one W hW f g I J hf hg hd i hi xs
  have h' := average_one W hW f (fun _ => true) I [] hf (by intro; intros; rfl)
    (by simp) i hi xs
  simp only [Bool.and_true] at h'
  change mass f (extend i xs W) * total W = mass f W * total (extend i xs W) at h'
  have he :
      (mass (fun w => f w && g w) (extend i xs W) * total (extend i xs W)) * total W =
      (mass f (extend i xs W) * mass g (extend i xs W)) * total W := by
    rw [Rat.mul_assoc, Rat.mul_comm (total (extend i xs W)), ← Rat.mul_assoc, h,
      Rat.mul_assoc (mass f (extend i xs W)), Rat.mul_comm (mass g (extend i xs W)) (total W),
      ← Rat.mul_assoc (mass f (extend i xs W)), h']
    grind
  have hn : total W ≠ 0 := by grind
  exact (Rat.mul_div_cancel hn).symm.trans
    ((congrArg (fun r => r / total W) he).trans (Rat.mul_div_cancel hn))
theorem independent_sources (w₀ : Assignment α) (choices : Nat → List α) (K : List Nat)
    (hne : ∀ i ∈ K, choices i ≠ []) : Factorizes (productSpace w₀ choices K) := by
  induction K with
  | nil =>
    intro f g I J hf hg hd
    cases h : f w₀ <;> cases j : g w₀ <;>
      simp [productSpace, total, mass, h, j, Rat.add_zero, Rat.mul_zero]
  | cons i K ih =>
    intro f g I J hf hg hd
    have htail := fun j (hj : j ∈ K) => hne j (.tail i hj)
    have hp := positive_total _ (nonempty_product w₀ choices K htail)
    by_cases hi : i ∈ I
    · have h := factor_step _ (ih htail) hp g f J I hg hf
        (fun j hj hj' => hd j hj' hj) i (hd i hi) (choices i)
      rw [Rat.mul_comm (mass g _) (mass f _)] at h
      have swap : (fun w => f w && g w) = (fun w => g w && f w) :=
        funext fun w => Bool.and_comm _ _
      rw [swap]
      exact h
    · exact factor_step _ (ih htail) hp f g I J hf hg hd i hi (choices i)
variable (bad : E → Assignment α → Bool) (src : E → List Nat) (p : E → Rat)
theorem support_avoidance (hdep : ∀ e, Supported (bad e) (src e)) (S : List E) :
    Supported (good bad S) (S.flatMap src) := by
  intro w v h
  induction S with
  | nil => rfl
  | cons e S ih =>
    have he := hdep e w v (fun i hi => h i (by simp [hi]))
    have ht := ih (fun i hi => h i (by simp [hi]))
    simp only [good, List.all_cons] at ht ⊢
    rw [he, ht]
theorem lopside_of_product (w₀ : Assignment α) (choices : Nat → List α) (K : List Nat)
    (hne : ∀ i ∈ K, choices i ≠ []) (hdep : ∀ e, Supported (bad e) (src e))
    (hm : ∀ e, mass (bad e) (productSpace w₀ choices K) ≤
      p e * total (productSpace w₀ choices K)) :
    Lopside bad src p (productSpace w₀ choices K) := by
  intro e S hd
  let W := productSpace w₀ choices K
  have pos := positive_total W (nonempty_product w₀ choices K hne)
  have hc := independent_sources w₀ choices K hne (bad e) (good bad S) _ _
    (hdep e) (support_avoidance bad src hdep S) (by
      intro i hi hj
      obtain ⟨f,hf,hfi⟩ := List.mem_flatMap.mp hj
      exact hd f hf i hi hfi)
  change mass (hit bad e S) W * total W = mass (bad e) W * mass (good bad S) W at hc
  apply Rat.le_of_mul_le_mul_right _ pos
  rw [hc, Rat.mul_assoc, Rat.mul_comm (mass (good bad S) _) (total _),
    ← Rat.mul_assoc]
  exact Rat.mul_le_mul_of_nonneg_right (hm e) (nonneg _ _)
theorem product_avoid (w₀ : Assignment α) (choices : Nat → List α) (K : List Nat)
    (hne : ∀ i ∈ K, choices i ≠ []) (hdep : ∀ e, Supported (bad e) (src e))
    (hm : ∀ e, mass (bad e) (productSpace w₀ choices K) ≤
      p e * total (productSpace w₀ choices K))
    (S : List E) (budget : ∀ i, 2 * load src p i S ≤ 1)
    (hs : ∀ e ∈ S, src e ≠ []) :
    ∃ w ∈ productSpace w₀ choices K, ∀ e ∈ S, bad e w = false := by
  have pos := positive_total _ (nonempty_product w₀ choices K hne)
  have hp : ∀ e, 0 ≤ p e := by
    intro e
    apply Rat.le_of_mul_le_mul_right _ pos
    rw [Rat.zero_mul]
    exact Rat.le_trans (nonneg _ _) (hm e)
  exact avoid bad src p _ hp (lopside_of_product bad src p w₀ choices K hne hdep hm)
    S budget hs (nonempty_product w₀ choices K hne)
end SourceLLL
-- CycleEvents
namespace CycleEvents
open SourceLLL
variable {α : Type}
theorem mass_extend_cons (i : Nat) (X : List α) (w : Assignment α)
    (Y : List (Assignment α)) (f : Assignment α → Bool) :
    mass f (extend i X (w :: Y)) =
      mass (fun x => f (setCoord i x w)) X + mass f (extend i X Y) := by
  induction X with
  | nil => simp [extend, mass, Rat.zero_add]
  | cons x X ih =>
    change mass f (setCoord i x w :: (Y.map (setCoord i x) ++ extend i X (w :: Y))) =
      _ + mass f (Y.map (setCoord i x) ++ extend i X Y)
    rw [mass, mass_append, ih, mass_append, mass]
    grind
theorem integrate_extend (i : Nat) (X : List α) (Y : List (Assignment α))
    (f g : Assignment α → Bool) (p : Rat)
    (h : ∀ w, mass (fun x => f (setCoord i x w)) X =
      p * mass (fun x => g (setCoord i x w)) X) :
    mass f (extend i X Y) = p * mass g (extend i X Y) := by
  induction Y with
  | nil =>
    have hx : extend i X ([] : List (Assignment α)) = [] := List.flatMap_eq_nil_iff.mpr (by simp)
    simp [hx, mass, Rat.mul_zero]
  | cons w Y ih =>
    rw [mass_extend_cons, mass_extend_cons, h, ih, Rat.mul_add]
theorem commute {i j : Nat} (h : i ≠ j) (x y : α) (w : Assignment α) :
    setCoord i x (setCoord j y w) = setCoord j y (setCoord i x w) := by
  funext t
  by_cases ht : t = i
  · simp [setCoord, ht, h]
  · simp [setCoord, ht]
theorem integrate (w₀ : Assignment α) (choices : Nat → List α) (I : List Nat)
    (i : Nat) (hi : i ∈ I) (f g : Assignment α → Bool) (p : Rat)
    (h : ∀ w, mass (fun x => f (setCoord i x w)) (choices i) =
      p * mass (fun x => g (setCoord i x w)) (choices i)) :
    mass f (productSpace w₀ choices I) = p * mass g (productSpace w₀ choices I) := by
  induction I generalizing f g with
  | nil => simp at hi
  | cons j I ih =>
    by_cases he : i = j
    · subst j
      exact integrate_extend i (choices i) _ f g p h
    have hi' : i ∈ I := (List.mem_cons.mp hi).resolve_left he
    have h' (y : α) := ih hi' (fun w => f (setCoord j y w))
      (fun w => g (setCoord j y w)) (fun w => by
        simp only [commute (Ne.symm he) y]
        exact h (setCoord j y w))
    rw [productSpace]
    generalize choices j = ys
    induction ys with
    | nil => simp [extend, mass, Rat.mul_zero]
    | cons y ys ih' =>
      let W := productSpace w₀ choices I
      change mass f (W.map (setCoord j y) ++ extend j ys W) =
        p * mass g (W.map (setCoord j y) ++ extend j ys W)
      rw [mass_append, mass_append, mass_map, mass_map, Rat.mul_add, h' y, ih']
abbrev Edge := CycleBound.Arc Nat
abbrev Code := List Edge
abbrev Draw (α : Type) := Assignment (Assignment α)
def address (e : Edge) := (e.src,e.slot)
def event (terminal : α → Nat) (p : Code) (w : Draw α) : Bool :=
  p.all fun e => terminal (w e.src e.slot) == e.dst
theorem event_iff (terminal : α → Nat) (p : Code) (w : Draw α) :
    event terminal p w = true ↔ ∀ e ∈ p, terminal (w e.src e.slot) = e.dst := by
  simp [event, List.all_eq_true]
def distinct : List Nat → List Nat
  | [] => []
  | a :: s => if a ∈ s then distinct s else a :: distinct s
theorem distinct_mem (i : Nat) (s : List Nat) : i ∈ distinct s ↔ i ∈ s := by
  induction s with
  | nil => simp [distinct]
  | cons a s ih =>
    rw [distinct]
    split
    · rw [ih, List.mem_cons]; grind
    · simp [ih]
theorem distinct_nodup (s : List Nat) : (distinct s).Nodup := by
  induction s with
  | nil => simp [distinct]
  | cons a s ih =>
    rw [distinct]
    split
    · exact ih
    · rw [List.nodup_cons, distinct_mem]; exact ⟨by assumption, ih⟩
def src (p : Code) := distinct (p.map CycleBound.Arc.src)
theorem src_spec (p : Code) :
    (src p).Nodup ∧ src p ⊆ p.map CycleBound.Arc.src :=
  ⟨distinct_nodup _, fun {_} h => (distinct_mem _ _).mp h⟩
theorem src_of_mem (p : Code) (e : Edge) (he : e ∈ p) : e.src ∈ src p :=
  (distinct_mem _ _).mpr (List.mem_map.mpr ⟨e,he,rfl⟩)
theorem event_supported (terminal : α → Nat) (p : Code) :
    Supported (event terminal p) (src p) := by
  intro w v h
  have h' (e : Edge) (he : e ∈ p) : w e.src = v e.src := h _ (src_of_mem _ _ he)
  apply Bool.eq_iff_iff.mpr
  rw [event_iff, event_iff]
  constructor
  · intro hw e he; rw [← h' e he]; exact hw e he
  · intro hv e he; rw [h' e he]; exact hv e he
theorem event_perm (terminal : α → Nat) {p q : Code} (h : p.Perm q) :
    event terminal p = event terminal q := by
  funext w
  apply Bool.eq_iff_iff.mpr
  rw [event_iff, event_iff]
  exact ⟨fun hp e he => hp e (h.mem_iff.mpr he),
    fun hq e he => hq e (h.mem_iff.mp he)⟩
theorem src_perm {p q : Code} (h : p.Perm q) : (src p).Perm (src q) := by
  apply (List.perm_ext_iff_of_nodup (src_spec p).1 (src_spec q).1).mpr
  intro i
  rw [src, src, distinct_mem, distinct_mem]
  exact (h.map _).mem_iff
theorem event_set (terminal : α → Nat) (p : Code) (w : Draw α)
    (i a : Nat) (x : α) (h : (i,a) ∉ p.map address) :
    event terminal p (setCoord i (setCoord a x (w i)) w) = event terminal p w := by
  have he (e : Edge) (he : e ∈ p) :
      setCoord i (setCoord a x (w i)) w e.src e.slot = w e.src e.slot := by
    by_cases hi : e.src = i
    · have hne : e.slot ≠ a := by
        intro hh
        exact h (List.mem_map.mpr ⟨e,he,Prod.ext hi hh⟩)
      simp [setCoord, hi, hne]
    · simp [setCoord, hi]
  apply Bool.eq_iff_iff.mpr
  rw [event_iff, event_iff]
  constructor
  · intro hw e hm; rw [← he e hm]; exact hw e hm
  · intro hw e hm; rw [he e hm]; exact hw e hm
def rows (x₀ : α) (samples : Nat → List α) (d i : Nat) : List (Assignment α) :=
  productSpace (fun _ => x₀) (fun _ => samples i) (List.range d)
def space (x₀ : α) (samples : Nat → List α) (d : Nat) (I : List Nat) :=
  productSpace (fun _ _ => x₀) (rows x₀ samples d) I
def valid (I : List Nat) (d : Nat) (p : Code) :=
  (p.map address).Nodup ∧ ∀ e ∈ p, e.src ∈ I ∧ e.slot < d
theorem overwrite (w : Assignment α) (i : Nat) (x y : α) :
    setCoord i x (setCoord i y w) = setCoord i x w := by
  funext j
  by_cases h : j = i <;> simp [setCoord, h]
theorem mass_false (xs : List α) : mass (fun _ => false) xs = 0 := by
  induction xs <;> simp_all [mass, Rat.zero_add]
def Marginals (terminal : α → Nat) (samples : Nat → List α) (Q : Nat → Nat → Rat) :=
  ∀ i j, mass (fun x => terminal x == j) (samples i) =
    Q i j * mass (fun _ => true) (samples i)
theorem condition_one (terminal : α → Nat) (samples : Nat → List α)
    (Q : Nat → Nat → Rat) (hQ : Marginals terminal samples Q)
    (x₀ : α) (I : List Nat) (d : Nat) (e : Edge) (p : Code)
    (he : e.src ∈ I) (hd : e.slot < d) (h : address e ∉ p.map address) :
    mass (event terminal (e::p)) (space x₀ samples d I) =
      Q e.src e.dst * mass (event terminal p) (space x₀ samples d I) := by
  apply integrate _ _ I e.src he
  intro w
  apply integrate _ _ (List.range d) e.slot (List.mem_range.mpr hd)
  intro row
  have htail (x : α) : event terminal p (setCoord e.src (setCoord e.slot x row) w) =
      event terminal p (setCoord e.src row w) := by
    have ht := event_set terminal p (setCoord e.src row w) e.src e.slot x h
    rw [overwrite] at ht
    simpa [setCoord] using ht
  have hhead (x : α) :
      event terminal (e::p) (setCoord e.src (setCoord e.slot x row) w) =
        ((terminal x == e.dst) && event terminal p (setCoord e.src row w)) := by
    rw [← htail x]
    simp [event, setCoord]
  simp only [hhead, htail]
  cases hx : event terminal p (setCoord e.src row w) with
  | false => simp [mass_false, Rat.mul_zero]
  | true => simpa only [Bool.and_true] using hQ e.src e.dst
def prob (Q : Nat → Nat → Rat) : Code → Rat
  | [] => 1
  | e::p => Q e.src e.dst * prob Q p
theorem event_mass (terminal : α → Nat) (samples : Nat → List α)
    (Q : Nat → Nat → Rat) (hQ : Marginals terminal samples Q)
    (x₀ : α) (I : List Nat) (d : Nat) (p : Code) (hv : valid I d p) :
    mass (event terminal p) (space x₀ samples d I) =
      prob Q p * total (space x₀ samples d I) := by
  induction p with
  | nil => rw [prob, Rat.one_mul]; rfl
  | cons e p ih =>
    obtain ⟨hf,hall⟩ := hv
    obtain ⟨he,hd⟩ := hall e (by simp)
    rw [List.map_cons, List.nodup_cons] at hf
    rw [condition_one terminal samples Q hQ x₀ I d e p he hd hf.1,
        ih ⟨hf.2,fun a ha => hall a (.tail _ ha)⟩, prob, Rat.mul_assoc]
theorem event_reverse (terminal : α → Nat) (p : Code) :
    event terminal p.reverse = event terminal p := event_perm terminal (List.reverse_perm _)
theorem prob_perm (Q : Nat → Nat → Rat) {p q : Code} (h : p.Perm q) :
    prob Q p = prob Q q := by
  induction h with
  | nil => rfl
  | cons _ _ ih => rw [prob, prob, ih]
  | swap x y l =>
    simp only [prob]
    rw [← Rat.mul_assoc, Rat.mul_comm (Q y.src y.dst), Rat.mul_assoc]
  | trans _ _ h₁ h₂ => exact h₁.trans h₂
theorem lll_product (terminal : α → Nat) (samples : Nat → List α)
    (Q : Nat → Nat → Rat) (hQ : Marginals terminal samples Q)
    (x₀ : α) (I : List Nat) (d : Nat) (hne : ∀ i ∈ I, samples i ≠ [])
    (S : List {p : Code // valid I d p})
    (budget : ∀ i, 2 * load (fun e => src e.val) (fun e => prob Q e.val) i S ≤ 1)
    (hn : ∀ e ∈ S, e.val ≠ []) :
    ∃ w ∈ space x₀ samples d I, ∀ e ∈ S, event terminal e.val w = false := by
  apply product_avoid (fun e : {p : Code // valid I d p} => event terminal e.val)
      (fun e => src e.val) (fun e => prob Q e.val)
      (fun _ _ => x₀) (rows x₀ samples d) I _ _ _ S budget
  · intro e he
    obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ (hn e he)
    exact List.ne_nil_of_mem (src_of_mem _ _ ha)
  · intro i hi
    exact nonempty_product _ _ _ (fun _ _ => hne i hi)
  · intro e
    exact event_supported terminal e.val
  · intro e
    change mass (event terminal e.val) (space x₀ samples d I) ≤ _
    rw [event_mass terminal samples Q hQ x₀ I d e.val e.property] <;> exact Rat.le_refl
end CycleEvents
-- CycleGraph
namespace CycleEvents
open CycleBound
variable {α : Type}
abbrev Slot := Nat × Nat
def readArc (terminal : α → Nat) (w : Draw α) (u : Slot) : Edge :=
  ⟨u.1, terminal (w u.1 u.2), u.2⟩
def joins (e : Edge) (i j : Nat) : Prop :=
  (e.src = i ∧ e.dst = j) ∨ (e.src = j ∧ e.dst = i)
def closed (I : List Nat) (d k : Nat) (p : Code) :=
  ∃ i ∈ I, Trace I d k i i p
def hasTrail (I : List Nat) (d k : Nat) (terminal : α → Nat) (w : Draw α) :=
  ∃ U : List Slot, U.Nodup ∧ closed I d k (U.map (readArc terminal w))
theorem event_read (terminal : α → Nat) (w : Draw α) (p : Code) :
    event terminal p w = true ↔ (p.map address).map (readArc terminal w) = p := by
  rw [event_iff, List.map_map]
  constructor
  · intro he
    have hmap : p.map (readArc terminal w ∘ address) = p.map id := by
      apply List.map_congr_left
      intro e hmem
      have h' := he e hmem
      cases e
      simpa [readArc, address] using h'
    exact hmap.trans (List.map_id p)
  · intro he e hm
    have hmap := List.map_inj_left.mp (he.trans (List.map_id p).symm) e hm
    exact congrArg CycleBound.Arc.dst hmap
theorem trace_valid {I : List Nat} {d k i j : Nat} {p : Code}
    (h : Trace I d k i j p) (hi : i ∈ I) (hn : (p.map address).Nodup) :
    valid I d p := by
  refine ⟨hn, ?_⟩
  clear hn
  induction h with
  | nil => simp
  | @cons k x u y e p hu hslot he tail ih =>
    intro f hf
    rcases List.mem_cons.mp hf with hfe | hf
    · subst f
      exact ⟨he.elim (fun h => h.1.symm ▸ hi) (fun h => h.1.symm ▸ hu), hslot⟩
    · exact ih hu f hf
theorem trail_iff (I : List Nat) (d k : Nat) (terminal : α → Nat) (w : Draw α) :
    hasTrail I d k terminal w ↔
      ∃ p : Code, valid I d p ∧ closed I d k p ∧ event terminal p w = true := by
  constructor
  · rintro ⟨U, hn, hcl⟩
    have hmap : (U.map (readArc terminal w)).map address = U := by
      rw [List.map_map]
      exact List.map_id U
    refine ⟨U.map (readArc terminal w), ?_, hcl, (event_read _ _ _).mpr (by rw [hmap])⟩
    obtain ⟨i, hi, htr⟩ := hcl
    exact trace_valid htr hi (hmap.symm ▸ hn)
  · rintro ⟨p, hv, hcl, he⟩
    exact ⟨p.map address,hv.1,by rw [(event_read _ _ _).mp he]; exact hcl⟩
theorem loop_trace (I : List Nat) (d i t : Nat) (hi : i ∈ I) (ht : t < d) :
    Trace I d 1 i i [⟨i,i,t⟩] :=
  .cons hi ht (.inl ⟨rfl,rfl⟩) (.nil _)
theorem loop_iff (I : List Nat) (d : Nat) (terminal : α → Nat) (w : Draw α) :
    hasTrail I d 1 terminal w ↔ ∃ i ∈ I, ∃ t < d, terminal (w i t) = i := by
  rw [trail_iff]
  constructor
  · rintro ⟨p,hv,⟨i,hi,ht⟩,he⟩
    cases ht with
    | @cons k x u y e q hu hslot hdir tail =>
      cases tail
      have h := (event_iff _ _ _).mp he e (by simp)
      rcases hdir with ⟨hs,hd⟩ | ⟨hs,hd⟩ <;>
        exact ⟨i,hi,e.slot,hslot,by rw [← hs, h, hd, hs]⟩
  · rintro ⟨i,hi,t,ht,h⟩
    have htr := loop_trace _ _ _ _ hi ht
    exact ⟨_, trace_valid htr hi (by simp), ⟨i,hi,htr⟩, by simp [event, h]⟩
theorem parallel_trace (I : List Nat) (d i j : Nat) (hi : i ∈ I) (hj : j ∈ I)
    (e f : Edge) (he : e.slot < d) (hf : f.slot < d) (ae : joins e i j)
    (af : joins f i j) : Trace I d 2 i i [e,f] :=
  .cons hj he ae (.cons hi hf (Or.symm af) (.nil _))
theorem parallel_iff (I : List Nat) (d : Nat) (terminal : α → Nat) (w : Draw α) :
    hasTrail I d 2 terminal w ↔
      ∃ i ∈ I, ∃ j ∈ I, ∃ u v : Slot,
       u ≠ v ∧ u.2 < d ∧ v.2 < d ∧
       joins (readArc terminal w u) i j ∧ joins (readArc terminal w v) i j := by
  constructor
  · rintro ⟨U,hn,i,hi,ht⟩
    have hl := trace_length ht
    rw [List.length_map] at hl
    match U with
    | [] => simp at hl
    | [u] => simp at hl
    | u::v::t =>
      have hnil : t = [] := by simpa using hl
      subst t
      simp only [List.map_cons, List.map_nil] at ht
      cases ht with
      | @cons _ _ j _ _ _ hj he hae tail =>
        cases tail with
        | cons _ hf haf tail =>
          cases tail
          exact ⟨i,hi,j,hj,u,v,by simpa using hn, he,hf,hae,Or.symm haf⟩
  · rintro ⟨i,hi,j,hj,u,v,huv,he,hf,hae,haf⟩
    exact ⟨[u,v],by simp [huv],i,hi,parallel_trace I d i j hi hj _ _ he hf hae haf⟩
theorem append_trace {I : List Nat} {d a b i j k : Nat} {p q : Code}
    (ht : Trace I d a i j p) (hu : Trace I d b j k q) :
    Trace I d (a+b) i k (p ++ q) := by
  induction ht with
  | nil => simpa using hu
  | cons hm hs hd _ ih =>
    rw [List.cons_append, Nat.succ_add]
    exact .cons hm hs hd (ih hu)
theorem split_trace {I : List Nat} {d a x y i : Nat} {p : Code}
    (ht : Trace I d a x y p) (hi : i ∈ src p) :
    ∃ n m l r, p = l ++ r ∧ n + m = a ∧ Trace I d n x i l ∧ Trace I d m i y r := by
  rw [src, distinct_mem] at hi
  induction ht with
  | nil => simp at hi
  | @cons k x u y e p hu he hj tail ih =>
    rw [List.map_cons, List.mem_cons] at hi
    rcases hi with hi | hi
    · rcases hj with h | h
      · have heq := hi.trans h.1
        clear hi
        subst i
        exact ⟨0,k+1,[],e::p,rfl,by omega,.nil _,.cons hu he (.inl h) tail⟩
      · have heq := hi.trans h.1
        clear hi
        subst i
        exact ⟨1,k,[e],p,rfl,by omega,.cons hu he (.inr h) (.nil _),tail⟩
    · obtain ⟨n,m,l,r,hp,hn,hl,hr⟩ := ih hi
      exact ⟨n+1,m,e::l,r,by simp [hp],by omega,.cons hu he hj hl,hr⟩
theorem reroot {I : List Nat} {d k i : Nat} {p : Code}
    (hc : closed I d k p) (hi : i ∈ src p) :
    ∃ q, p.Perm q ∧ Trace I d k i i q := by
  obtain ⟨x,_,ht⟩ := hc
  obtain ⟨n,m,l,r,hp,hn,hl,hr⟩ := split_trace ht hi
  exact ⟨r++l,by rw [hp]; exact List.perm_append_comm,by rw [← hn, Nat.add_comm]; exact append_trace hr hl⟩
end CycleEvents
-- Routes
namespace Routes
variable {I V Ω : Type}
def total (xs : List I) (f : I → Rat) : Rat := (xs.map f).sum
@[simp] theorem total_nil (f : I → Rat) : total [] f = 0 := rfl
@[simp] theorem total_cons (x : I) (xs : List I) (f : I → Rat) :
    total (x :: xs) f = f x + total xs f := rfl
theorem mono {xs : List I} {f g : I → Rat}
    (h : ∀ x ∈ xs, f x ≤ g x) : total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons x xs ih =>
    have h₁ := h x (by simp)
    have h₂ := ih (fun y hy => h y (by simp [hy]))
    rw [total_cons, total_cons]
    exact Rat.le_trans (Rat.add_le_add_right.mpr h₁) (Rat.add_le_add_left.mpr h₂)
theorem const (xs : List I) (c : Rat) : total xs (fun _ => c) = xs.length * c := by
  induction xs with
  | nil => change 0 = (0 : Rat) * c; rw [Rat.zero_mul]
  | cons x xs ih =>
    rw [total_cons, ih, List.length_cons, Rat.natCast_add, Rat.add_mul]
    change c + _ = _ + 1 * c
    rw [Rat.one_mul, Rat.add_comm]
theorem bound {xs : List I} {f : I → Rat} {c : Rat}
    (h : ∀ x ∈ xs, f x ≤ c) : total xs f ≤ xs.length * c :=
  Rat.le_trans (mono (g := fun _ => c) h) (by rw [const] <;> exact Rat.le_refl)
theorem nonneg {xs : List I} {f : I → Rat}
    (h : ∀ x ∈ xs, 0 ≤ f x) : 0 ≤ total xs f := by
  have h' := mono (xs := xs) (f := fun _ => 0) (g := f) h
  rwa [const, Rat.mul_zero] at h'
theorem mul (xs : List I) (f : I → Rat) (c : Rat) :
    total xs (fun x => f x * c) = total xs f * c := by
  induction xs with
  | nil => simp [Rat.zero_mul]
  | cons x xs ih => rw [total_cons, total_cons, ih, Rat.add_mul]
theorem add (xs : List I) (f g : I → Rat) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => simp [Rat.add_zero]
  | cons x xs ih => rw [total_cons, total_cons, total_cons, ih]; grind
theorem swap (xs : List I) (ys : List V) (f : I → V → Rat) :
    total xs (fun x => total ys (f x)) =
    total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil => simp [const, Rat.mul_zero]
  | cons x xs ih =>
    simp only [total_cons, ih]
    exact (add ys (f x) (fun y => total xs (fun z => f z y))).symm
theorem occupation (sources : List I) (mass left z : I → Rat) (right b p : Rat)
    (hb : 0 < b) (hp : 0 < p)
    (hm : ∀ i ∈ sources, 0 ≤ mass i)
    (hz : ∀ i ∈ sources, b*p ≤ 2*z i)
    (bridge : ∀ i ∈ sources, mass i * z i = left i * right)
    (hl₀ : 0 ≤ total sources left) (hl : total sources left ≤ 1)
    (hr₀ : 0 ≤ right) (hr : right ≤ 1)
    (late : total sources left ≤ 2*p ∨ right ≤ 2*p) :
    total sources mass ≤ 4/b := by
  have hseg : total sources left * right ≤ 2*p := by
    rcases late with h | h
    · exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hr hl₀)
        (by rw [Rat.mul_one]; exact h)
    · exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hl hr₀)
        (by rw [Rat.one_mul]; exact h)
  have hsum : total sources mass * (b*p) ≤ total sources left * (right*2) := by
    rw [← mul, ← mul]
    apply mono
    intro i hi
    have h := Rat.mul_le_mul_of_nonneg_left (hz i hi) (hm i hi)
    calc
      mass i * (b*p) ≤ mass i * (2*z i) := h
      _ = mass i * z i * 2 := by grind
      _ = left i * (right*2) := by rw [bridge i hi, Rat.mul_assoc]
  apply Rat.le_of_mul_le_mul_right _ (Rat.mul_pos hb hp)
  calc
    _ ≤ total sources left * (right*2) := hsum
    _ = total sources left * right * 2 := (Rat.mul_assoc _ _ _).symm
    _ ≤ 2*p*2 := Rat.mul_le_mul_of_nonneg_right hseg (by decide)
    _ = (4/b)*(b*p) := by rw [← Rat.mul_assoc (4/b), Rat.div_mul_cancel (Rat.ne_of_gt hb)]; grind
theorem one_term {xs : List I} {f : I → Rat} {x : I} (hx : x ∈ xs)
    (h : ∀ i ∈ xs, 0 ≤ f i) : f x ≤ total xs f := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    have hf : ∀ i ∈ ys, 0 ≤ f i := fun i hi => h i (by simp [hi])
    have hy := h y (by simp)
    rw [total_cons]
    rcases List.mem_cons.mp hx with e | e
    · subst x
      have a := (Rat.add_le_add_left (c := f y)).mpr (nonneg hf)
      rwa [Rat.add_zero] at a
    · have a := (Rat.add_le_add_right (c := total ys f)).mpr hy
      rw [Rat.zero_add] at a
      exact Rat.le_trans (ih e hf) a
noncomputable def pay (w : Rat) (B : Prop) : Rat := by
  classical
  exact if B then w else 0
theorem pay_nonneg {w : Rat} (h : 0 ≤ w) (B : Prop) : 0 ≤ pay w B := by
  unfold pay
  split <;> first | exact h | exact Rat.le_refl
noncomputable def prob (outcomes : List Ω) (w : Ω → Rat) (B : Ω → Prop) :=
  total outcomes (fun y => pay (w y) (B y))
theorem union {outcomes : List Ω} {w : Ω → Rat} {B : Ω → Prop} {idx : List I}
    {events : I → Ω → Prop} (hw : ∀ y ∈ outcomes, 0 ≤ w y)
    (hsub : ∀ y ∈ outcomes, B y → ∃ i ∈ idx, events i y) :
    prob outcomes w B ≤ total idx (fun i => prob outcomes w (events i)) := by
  unfold prob
  rw [swap idx outcomes (fun i y => pay (w y) (events i y))]
  apply mono
  intro y hy
  have hp : ∀ i ∈ idx, 0 ≤ pay (w y) (events i y) := fun i _ => pay_nonneg (hw y hy) _
  by_cases h : B y
  · obtain ⟨i, hi, he⟩ := hsub y hy h
    have hr := one_term hi hp
    simpa [pay, h, he] using hr
  · simpa [pay, h] using (nonneg hp)
variable {Time : Type}
theorem fixed_path (sources : List I) (times : List Time) (outcomes : List Ω)
    (w : I → Ω → Rat) (pos : I → Ω → Time → V) (x : Time → V)
    (bad : I → Ω → Prop) (boundOcc : Rat)
    (hw : ∀ i ∈ sources, ∀ y ∈ outcomes, 0 ≤ w i y)
    (hsub : ∀ i ∈ sources, ∀ y ∈ outcomes, bad i y →
      ∃ t ∈ times, ∃ u ∈ times, pos i y u = x t)
    (occ : ∀ u ∈ times, ∀ v, total sources (fun i =>
      prob outcomes (w i) (fun y => pos i y u = v)) ≤ boundOcc) :
    total sources (fun i => prob outcomes (w i) (bad i)) ≤
      times.length * (times.length * boundOcc) := by
  let hit := fun i t u => prob outcomes (w i) (fun y => pos i y u = x t)
  have h₁ : ∀ i ∈ sources, prob outcomes (w i) (bad i) ≤
      total times (fun t => total times (hit i t)) := by
    intro i hi
    refine Rat.le_trans (union (idx := times) (events := fun t y =>
      ∃ u ∈ times, pos i y u = x t) (hw i hi) (hsub i hi)) ?_
    apply mono
    intro t _
    exact union (events := fun u y => pos i y u = x t) (hw i hi) (fun _ _ h => h)
  refine Rat.le_trans (mono h₁) ?_
  rw [swap sources times (fun i t => total times (hit i t))]
  apply bound
  intro t _
  rw [swap sources times (fun i u => hit i t u)]
  apply bound
  exact fun u hu => occ u hu (x t)
structure Bridge (sources : List I) (times : List Time) (outcomes : List Ω)
    (w : I → Ω → Rat) (pos : I → Ω → Time → V) (b p : Rat) where
  z : I → Rat
  left : Time → V → I → Rat
  right : Time → V → Rat
  hb : 0 < b
  hp : 0 < p
  nonnegative : ∀ i ∈ sources, ∀ x ∈ outcomes, 0 ≤ w i x
  normalize : ∀ i ∈ sources, total outcomes (w i) = 1
  denominator : ∀ i ∈ sources, b*p ≤ 2*z i
  factor : ∀ t ∈ times, ∀ v, ∀ i ∈ sources,
    prob outcomes (w i) (fun y => pos i y t = v) * z i = left t v i * right t v
  left_nonnegative : ∀ t ∈ times, ∀ v, 0 ≤ total sources (left t v)
  left_bound : ∀ t ∈ times, ∀ v, total sources (left t v) ≤ 1
  right_nonnegative : ∀ t ∈ times, ∀ v, 0 ≤ right t v
  right_bound : ∀ t ∈ times, ∀ v, right t v ≤ 1
  late : ∀ t ∈ times, ∀ v, total sources (left t v) ≤ 2*p ∨ right t v ≤ 2*p
variable {Slot : Type} {sources : List I} {times : List Time} {outcomes : List Ω}
    {w : I → Ω → Rat} {pos : I → Ω → Time → V} {b p : Rat}
theorem Bridge.occupation_bound (H : Bridge sources times outcomes w pos b p)
    (t : Time) (ht : t ∈ times) (v : V) :
    total sources (fun i => prob outcomes (w i) (fun y => pos i y t = v)) ≤ 4/b := by
  refine occupation _ _ _ _ _ _ _ H.hb H.hp ?_ H.denominator (H.factor t ht v)
    (H.left_nonnegative t ht v) (H.left_bound t ht v)
    (H.right_nonnegative t ht v) (H.right_bound t ht v) (H.late t ht v)
  intro i hi
  apply nonneg
  exact fun y hy => pay_nonneg (H.nonnegative i hi y hy) _
theorem collision_bound (H : Bridge sources times outcomes w pos b p)
    (i : I) (hi : i ∈ sources) (slots : List Slot)
    (bad : Slot → Slot → I → Ω → Ω → Prop)
    (sub : ∀ a ∈ slots, ∀ k ∈ slots, ∀ j ∈ sources, ∀ x ∈ outcomes, ∀ y ∈ outcomes,
      bad a k j x y → ∃ t ∈ times, ∃ u ∈ times, pos j y u = pos i x t) :
    total slots (fun a => total slots (fun k => total sources (fun j =>
      total outcomes (fun x => w i x * prob outcomes (w j) (bad a k j x))))) ≤
      4 * (slots.length : Rat)^2 * (times.length : Rat)^2 / b := by
  let c := (times.length : Rat) * (times.length * (4/b))
  have h : ∀ a ∈ slots, ∀ k ∈ slots,
      total sources (fun j => total outcomes (fun x =>
        w i x * prob outcomes (w j) (bad a k j x))) ≤ c := by
    intro a ha k hk
    rw [swap sources outcomes (fun j x => w i x * prob outcomes (w j) (bad a k j x))]
    have aux : total outcomes (fun x => w i x * c) = c := by
      rw [mul, H.normalize i hi, Rat.one_mul]
    refine Rat.le_trans (b := total outcomes (fun x => w i x * c)) ?_
      (by rw [aux] <;> exact Rat.le_refl)
    apply mono
    intro x hx
    have hx' := fixed_path sources times outcomes w pos (pos i x)
      (fun j => bad a k j x) (4/b) H.nonnegative
      (fun j hj => sub a ha k hk j hj x hx) H.occupation_bound
    have step := Rat.mul_le_mul_of_nonneg_right hx' (H.nonnegative i hi x hx)
    rw [← mul, Rat.mul_comm _ (w i x)] at step
    simp only [Rat.mul_comm (w i x)]
    rw [Rat.mul_comm (w i x)] at step
    exact step
  have h' := bound (xs := slots) (fun a ha => bound (h a ha))
  refine Rat.le_trans h' ?_
  unfold c
  simp only [Rat.div_def]
  grind
end Routes
-- Spectral
namespace Routes
variable {I : Type}
theorem large_side (S U : List I) (π : I → Rat) (R : Rat)
    (hR : 1 ≤ R) (hlen : S.length ≤ U.length) (hu : 0 < U.length)
    (hn : total S π + total U π = 1)
    (hπ : ∀ j ∈ U, 0 ≤ π j)
    (ratio : ∀ i ∈ S, ∀ j ∈ U, π i ≤ R * π j) :
    1 ≤ 2 * R * total U π := by
  have hr : 0 ≤ R := Rat.le_trans (by decide) hR
  have hU := nonneg hπ
  have hsmall : total S π ≤ total U π * R := by
    apply Rat.le_of_mul_le_mul_left _ (Rat.natCast_pos.mpr hu)
    calc
      (U.length : Rat) * total S π = total U (fun _ => total S π) := (const U _).symm
      _ ≤ total U (fun j => (S.length : Rat) * (R * π j)) := by
        apply mono
        intro j hj
        exact bound (fun i hi => ratio i hi j hj)
      _ = total U π * (R * S.length) := by
        rw [← mul]
        apply congrArg (total U)
        funext j
        grind
      _ = S.length * (total U π * R) := by grind
      _ ≤ U.length * (total U π * R) := Rat.mul_le_mul_of_nonneg_right
        (Rat.natCast_le_natCast.mpr hlen) (Rat.mul_nonneg hU hr)
  have hlarge := Rat.mul_le_mul_of_nonneg_left hR hU
  rw [Rat.mul_one] at hlarge
  grind
theorem weighted_cut (S : List I) (π q : I → Rat) (R : Rat)
    (hq : ∀ i ∈ S, 0 ≤ q i)
    (ratio : ∀ i ∈ S, ∀ j ∈ S, π i ≤ R * π j) :
    S.length * total S (fun i => π i * q i) ≤ R * total S π * total S q := by
  calc
    _ = total S (fun i => π i * q i * S.length) := by
      rw [mul, Rat.mul_comm]
    _ ≤ total S (fun i => q i * (total S π * R)) := by
      apply mono
      intro i hi
      have h : total S (fun _ => π i) ≤ total S (fun j => π j * R) := by
        apply mono
        intro j hj
        rw [Rat.mul_comm]
        exact ratio i hi j hj
      rw [const, mul] at h
      calc
        _ = q i * (S.length * π i) := by grind
        _ ≤ _ := Rat.mul_le_mul_of_nonneg_left h (hq i hi)
    _ = _ := by rw [mul]; grind
private theorem transfer {s a c W H R : Rat}
    (ha : 0 < a) (hs : 0 ≤ s) (hr : 1 ≤ R)
    (large : 1 ≤ 2 * R * c) (upper : s * W ≤ R * a * H)
    (lower : 1/2 * a * c ≤ W) :
    1/(4*R^2) * s ≤ H := by
  have hR : 0 < R := by grind
  have h4 : 0 < 4*R^2 := by
    have h : 0 < 4*(R*R) := Rat.mul_pos (by decide) (Rat.mul_pos hR hR)
    rw [show R^2 = R*R by grind]
    grind
  have hstep : s*a ≤ H*(4*R^2)*a := by
    calc
      s*a = (s*a)*1 := (Rat.mul_one _).symm
      _ ≤ (s*a)*(2*R*c) := Rat.mul_le_mul_of_nonneg_left large
        (Rat.mul_nonneg hs (Rat.le_of_lt ha))
      _ = 4*R*(s*(1/2*a*c)) := by grind
      _ ≤ 4*R*(s*W) := Rat.mul_le_mul_of_nonneg_left
        (Rat.mul_le_mul_of_nonneg_left lower hs)
        (Rat.mul_nonneg (by decide) (Rat.le_of_lt hR))
      _ ≤ 4*R*(R*a*H) := Rat.mul_le_mul_of_nonneg_left upper
        (Rat.mul_nonneg (by decide) (Rat.le_of_lt hR))
      _ = _ := by grind
  apply Rat.le_of_mul_le_mul_right _ h4
  rw [Rat.mul_comm (1/(4*R^2)), Rat.mul_assoc, Rat.div_mul_cancel (Rat.ne_of_gt h4), Rat.mul_one]
  exact Rat.le_of_mul_le_mul_right hstep ha
theorem spectral_cut (S U : List I) (π q : I → Rat) (R : Rat)
    (hR : 1 ≤ R) (hs : 0 < S.length) (hlen : S.length ≤ U.length)
    (hn : total S π + total U π = 1)
    (hπ : ∀ i ∈ S ++ U, 0 < π i)
    (ratio : ∀ i ∈ S, ∀ j ∈ S ++ U, π i ≤ R * π j)
    (hq : ∀ i ∈ S, 0 ≤ q i)
    (poincare : 1/2 * total S π * total U π ≤ total S (fun i => π i * q i)) :
    1/(4*R^2) * S.length ≤ total S q := by
  have large := large_side S U π R hR hlen (Nat.lt_of_lt_of_le hs hlen) hn
    (fun j hj => Rat.le_of_lt (hπ j (List.mem_append_right _ hj)))
    (fun i hi j hj => ratio i hi j (List.mem_append_right _ hj))
  have w := weighted_cut S π q R hq
    (fun i hi j hj => ratio i hi j (List.mem_append_left _ hj))
  have ha : 0 < total S π := by
    obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil S (List.length_pos_iff.mp hs)
    have hsingle := one_term (f := π) hi
      (fun j hj => Rat.le_of_lt (hπ j (List.mem_append_left _ hj)))
    have hi' := hπ i (List.mem_append_left _ hi)
    grind
  exact transfer ha Rat.natCast_nonneg hR large w poincare
theorem slot_expectation {Slot : Type} (slots : List Slot)
    (S : List I) (q : I → Rat) (α : Rat)
    (cut : α * S.length ≤ total S q) :
    α * slots.length * S.length ≤ total S (fun i => total slots (fun _ => q i)) := by
  rw [swap S slots (fun i _ => q i), const]
  have h := Rat.mul_le_mul_of_nonneg_left cut (Rat.natCast_nonneg (a := slots.length))
  calc
    _ = slots.length * (α * S.length) := by grind
    _ ≤ _ := h
end Routes
-- Endpoints
namespace Routes
variable {I : Type}
theorem total_append (S U : List I) (f : I → Rat) :
    total (S ++ U) f = total S f + total U f := by
  induction S with
  | nil => simp [Rat.zero_add]
  | cons x S ih => simp only [List.cons_append, total_cons, ih, Rat.add_assoc]
structure Blocks (A : List I) (b p C : Rat) where
  size : I → Rat
  W : I → I → Rat
  hb : 0 < b
  hp : 0 < p
  hC : 1 ≤ C
  sizes : ∀ i ∈ A, b ≤ size i ∧ size i ≤ C*b
  weight : ∀ i ∈ A, ∀ j ∈ A, 0 ≤ W i j
  symm : ∀ i ∈ A, ∀ j ∈ A, W i j = W j i
  lower : ∀ i ∈ A, p*size i ≤ 2*total A (W i)
  upper : ∀ i ∈ A, total A (W i) ≤ 2*p*size i
namespace Blocks
variable {A : List I} {b p C : Rat} (B : Blocks A b p C)
def z (i : I) := total A (B.W i)
def Z := total A B.z
def π (i : I) := B.z i / B.Z
def Q (i j : I) := B.W i j / B.z i
theorem z_pos {i : I} (hi : i ∈ A) : 0 < B.z i := by
  have hl : p * b ≤ 2 * B.z i := Rat.le_trans
    (Rat.mul_le_mul_of_nonneg_left (B.sizes i hi).1 (Rat.le_of_lt B.hp)) (B.lower i hi)
  have hpb := Rat.mul_pos B.hp B.hb
  grind
theorem Z_pos (hA : A ≠ []) : 0 < B.Z := by
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil A hA
  have h := one_term (f := B.z) hi (fun _ hj => Rat.le_of_lt (B.z_pos hj))
  have h' := B.z_pos hi
  unfold Z
  grind
theorem π_pos {i : I} (hi : i ∈ A) : 0 < B.π i := by
  have hA : A ≠ [] := by intro he; rw [he] at hi; simp at hi
  unfold π
  rw [Rat.div_def]
  exact Rat.mul_pos (B.z_pos hi) (Rat.inv_pos.mpr (B.Z_pos hA))
theorem Q_nonnegative {i j : I} (hi : i ∈ A) (hj : j ∈ A) : 0 ≤ B.Q i j := by
  unfold Q
  rw [Rat.div_def]
  exact Rat.mul_nonneg (B.weight i hi j hj) (Rat.le_of_lt (Rat.inv_pos.mpr (B.z_pos hi)))
theorem π_normalized (hA : A ≠ []) : total A B.π = 1 := by
  unfold π
  simp only [Rat.div_def, mul]
  exact Rat.mul_inv_cancel B.Z (Rat.ne_of_gt (B.Z_pos hA))
theorem Q_normalized {i : I} (hi : i ∈ A) : total A (B.Q i) = 1 := by
  unfold Q
  simp only [Rat.div_def, mul]
  exact Rat.mul_inv_cancel (B.z i) (Rat.ne_of_gt (B.z_pos hi))
theorem ratio {i j : I} (hi : i ∈ A) (hj : j ∈ A) :
    B.π i ≤ (4*C)*B.π j := by
  have hA : A ≠ [] := by intro he; rw [he] at hi; simp at hi
  have hC : 0 ≤ C := Rat.le_trans (by decide) B.hC
  have h : B.z i ≤ 4*C*B.z j := by
    calc
      _ ≤ 2*p*B.size i := B.upper i hi
      _ ≤ 2*p*(C*b) := Rat.mul_le_mul_of_nonneg_left (B.sizes i hi).2
        (Rat.mul_nonneg (by decide) (Rat.le_of_lt B.hp))
      _ = (2*C)*(p*b) := by grind
      _ ≤ (2*C)*(2*B.z j) := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans
        (Rat.mul_le_mul_of_nonneg_left (B.sizes j hj).1 (Rat.le_of_lt B.hp)) (B.lower j hj))
        (Rat.mul_nonneg (by decide) hC)
      _ = _ := by grind
  unfold π
  rw [Rat.div_def, Rat.div_def, ← Rat.mul_assoc]
  exact Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt (Rat.inv_pos.mpr (B.Z_pos hA)))
theorem flow {i : I} (hi : i ∈ A) (j : I) :
    B.π i * B.Q i j = B.W i j / B.Z := by
  unfold π Q
  simp only [Rat.div_def]
  calc
    _ = B.W i j * B.Z⁻¹ * (B.z i * (B.z i)⁻¹) := by grind
    _ = _ := by rw [Rat.mul_inv_cancel _ (Rat.ne_of_gt (B.z_pos hi)), Rat.mul_one]
theorem detailed_balance {i j : I} (hi : i ∈ A) (hj : j ∈ A) :
    B.π i * B.Q i j = B.π j * B.Q j i := by
  rw [B.flow hi j, B.flow hj i, B.symm i hi j hj]
theorem stationary {j : I} (hj : j ∈ A) :
    total A (fun i => B.π i * B.Q i j) = B.π j := by
  have h : ∀ i ∈ A, B.π i * B.Q i j = B.Q j i * B.π j := by
    intro i hi
    rw [B.detailed_balance hi hj, Rat.mul_comm]
  have he : total A (fun i => B.π i * B.Q i j) =
      total A (fun i => B.Q j i * B.π j) := by
    apply Rat.le_antisymm
    · apply mono
      intro i hi
      rw [h i hi] <;> exact Rat.le_refl
    · apply mono
      intro i hi
      rw [h i hi] <;> exact Rat.le_refl
  rw [he, mul, B.Q_normalized hj, Rat.one_mul]
theorem outgoing {S U : List I} (M : Blocks (S ++ U) b p C)
    {Slot : Type} (slots : List Slot) (hs : 0 < S.length) (hlen : S.length ≤ U.length)
    (poincare : 1/2 * total S M.π * total U M.π ≤
      total S (fun i => M.π i * total U (M.Q i))) :
    1/(4*(4*C)^2) * slots.length * S.length ≤
      total S (fun i => total slots (fun _ => total U (M.Q i))) := by
  have ha : S ++ U ≠ [] := by
    apply List.length_pos_iff.mp
    rw [List.length_append]
    omega
  have hC := M.hC
  have hR : 1 ≤ 4*C := by grind
  refine slot_expectation slots S (fun i => total U (M.Q i)) _ ?_
  refine spectral_cut S U M.π _ (4*C) hR hs hlen ?_ (fun _ hi => M.π_pos hi)
    (fun i hi _ hj => M.ratio (List.mem_append_left _ hi) hj) ?_ poincare
  · rw [← total_append, M.π_normalized ha]
  intro i hi
  exact nonneg (fun _ hj => M.Q_nonnegative (List.mem_append_left _ hi)
    (List.mem_append_right _ hj))
end Blocks
end Routes
-- Quadratic
namespace Routes
variable {I : Type} {A : List I}
theorem total_eq {f g : I → Rat} (h : ∀ i ∈ A, f i = g i) : total A f = total A g := by
  apply Rat.le_antisymm
  · apply mono
    intro i hi
    rw [h i hi] <;> exact Rat.le_refl
  · apply mono
    intro i hi
    rw [h i hi] <;> exact Rat.le_refl
theorem scale (A : List I) (f : I → Rat) (c : Rat) :
    total A (fun x => c * f x) = c * total A f := by
  simp only [Rat.mul_comm c, mul]
theorem sub (A : List I) (f g : I → Rat) :
    total A (fun i => f i - g i) = total A f - total A g := by
  induction A with
  | nil => simp [Rat.sub_self]
  | cons x xs ih => rw [total_cons, total_cons, total_cons, ih]; grind
theorem square (x : Rat) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  have hn : 0 ≤ -x := by grind
  have h' := Rat.mul_nonneg hn hn
  grind
theorem total_pos {f : I → Rat} (ha : A ≠ []) (hp : ∀ i ∈ A, 0 < f i) :
    0 < total A f := by
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil A ha
  have h := one_term (f := f) hi (fun _ hj => Rat.le_of_lt (hp _ hj))
  have hi' := hp i hi
  grind
def dot (A : List I) (m f g : I → Rat) := total A (fun i => m i * f i * g i)
def act (A : List I) (Q : I → I → Rat) (f : I → Rat) :=
  fun i => total A (fun j => Q i j * f j)
theorem dot_comm (A : List I) (m f g : I → Rat) : dot A m f g = dot A m g f := by
  apply total_eq
  intro i _
  grind
theorem dot_congr {f f' g g' m : I → Rat}
    (hf : ∀ i ∈ A, f i = f' i) (hg : ∀ i ∈ A, g i = g' i) :
    dot A m f g = dot A m f' g' := by
  apply total_eq
  intro i hi
  rw [hf i hi, hg i hi]
theorem dot_zero (A : List I) (m f : I → Rat) {c : Rat} :
    dot A m f (fun _ => c) = total A (fun i => m i * f i) * c := by
  exact mul _ _ _
theorem dot_const (A : List I) (m : I → Rat) {c d : Rat} :
    dot A m (fun _ => c) (fun _ => d) = total A m * c * d := by
  rw [dot_zero, mul]
theorem dot_lin (A : List I) (m f g h : I → Rat) (c : Rat) :
    dot A m f (fun i => c*g i - h i) = c * dot A m f g - dot A m f h := by
  unfold dot
  rw [← scale, ← sub]
  apply total_eq
  intro i _
  grind
theorem dot_lin_left (A : List I) (m f g h : I → Rat) (c : Rat) :
    dot A m (fun i => c*f i - g i) h = c * dot A m f h - dot A m g h := by
  rw [dot_comm, dot_lin, dot_comm A m h f, dot_comm A m h g]
theorem dot_shift (A : List I) (m f g h : I → Rat) :
    dot A m f (fun i => g i - h i) = dot A m f g - dot A m f h := by
  simpa only [Rat.one_mul] using dot_lin A m f g h 1
theorem dot_shift_left (A : List I) (m f g h : I → Rat) :
    dot A m (fun i => f i - g i) h = dot A m f h - dot A m g h := by
  simpa only [Rat.one_mul] using dot_lin_left A m f g h 1
theorem act_lin (A : List I) (Q : I → I → Rat) (f g : I → Rat) (c : Rat) :
    act A Q (fun i => c*f i - g i) = fun i => c * act A Q f i - act A Q g i := by
  funext i
  unfold act
  rw [← scale, ← sub]
  apply total_eq
  intro j _
  grind
theorem act_congr {f g : I → Rat} {Q : I → I → Rat} (hf : ∀ i ∈ A, f i = g i) :
    act A Q f = act A Q g := by
  funext i
  apply total_eq
  intro j hj
  rw [hf j hj]
namespace Blocks
variable {b p C : Rat} (B : Blocks A b p C)
theorem act_const (c : Rat) (i : I) (hi : i ∈ A) :
    act A B.Q (fun _ => c) i = c := by
  unfold act
  rw [mul, B.Q_normalized hi, Rat.one_mul]
theorem act_shift (f : I → Rat) (c : Rat) (i : I) (hi : i ∈ A) :
    act A B.Q (fun j => f j - c) i = act A B.Q f i - c := by
  simpa only [Rat.one_mul, B.act_const c i hi] using
    congrFun (act_lin A B.Q f (fun _ => c) 1) i
theorem zQ {i : I} (hi : i ∈ A) (j : I) : B.z i * B.Q i j = B.W i j := by
  unfold Q
  rw [Rat.mul_comm, Rat.div_mul_cancel (Rat.ne_of_gt (B.z_pos hi))]
theorem form (f g : I → Rat) :
    dot A B.z f (act A B.Q g) =
    total A (fun i => total A (fun j => B.W i j * f i * g j)) := by
  apply total_eq
  intro i hi
  unfold act
  rw [← scale]
  apply total_eq
  intro j _
  rw [← B.zQ hi j]
  grind
theorem self_adjoint (f g : I → Rat) :
    dot A B.z f (act A B.Q g) = dot A B.z (act A B.Q f) g := by
  rw [dot_comm A B.z (act _ _ _) g, B.form, B.form,
    swap A A (fun i j => B.W i j * f i * g j)]
  apply total_eq
  intro i hi
  apply total_eq
  intro j hj
  rw [B.symm j hj i hi]
  grind
theorem invariant (f : I → Rat) :
    total A (fun i => B.z i * act A B.Q f i) = total A (fun i => B.z i * f i) := by
  have h : dot A B.z (act A B.Q f) (fun _ => 1) = dot A B.z f (fun _ => 1) := by
    rw [← B.self_adjoint]
    exact dot_congr (fun _ _ => rfl) (B.act_const 1)
  simpa only [dot_zero, Rat.mul_one] using h
theorem shifted_form (f : I → Rat) (c : Rat)
    (hf : total A (fun i => B.z i * f i) = 0) :
    dot A B.z (fun i => f i - c) (act A B.Q (fun i => f i - c)) =
      dot A B.z f (act A B.Q f) + B.Z*c*c := by
  rw [dot_congr (m := B.z) (fun i _ => (rfl : f i - c = f i - c)) (B.act_shift f c),
    dot_shift_left A B.z f (fun _ => c), dot_shift A B.z f (act A B.Q f) (fun _ => c),
    dot_shift A B.z (fun _ => c) (act A B.Q f) (fun _ => c), dot_const,
    dot_comm A B.z (fun _ => c) (act A B.Q f), dot_zero, dot_zero, B.invariant, hf]
  unfold Z
  grind
theorem shifted_norm (f : I → Rat) (c : Rat)
    (hf : total A (fun i => B.z i * f i) = 0) :
    dot A B.z (fun i => f i - c) (fun i => f i - c) =
      dot A B.z f f + B.Z*c*c := by
  rw [dot_shift_left A B.z f (fun _ => c), dot_shift A B.z f f (fun _ => c),
    dot_shift A B.z (fun _ => c) f (fun _ => c), dot_const,
    dot_comm A B.z (fun _ => c) f, dot_zero, hf]
  unfold Z
  grind
end Blocks
end Routes
namespace Routes.Blocks
variable {I : Type} {A : List I} {b p C τ δ : Rat}
structure Mixing (B : Blocks A b p C) (τ δ : Rat) : Prop where
  nonempty : A ≠ []
  positive : 0 < δ
  small : δ ≤ 1/2
  compare : 2*τ ≤ p*δ
  psd : ∀ f : I → Rat,
    0 ≤ total A (fun i => total A (fun j => B.W i j * f i * f j))
  upper : ∀ f : I → Rat, total A (fun i => B.size i * f i) = 0 →
    total A (fun i => total A (fun j => B.W i j * f i * f j)) ≤
      τ * dot A B.size f f
namespace Mixing
variable {B : Blocks A b p C} (M : Mixing B τ δ)
include M
theorem positive_form (f : I → Rat) :
    0 ≤ dot A B.z f (act A B.Q f) := by rw [B.form]; exact M.psd f
theorem size_bound (f : I → Rat) :
    τ * dot A B.size f f ≤ δ * dot A B.z f f := by
  unfold dot
  rw [← scale, ← scale]
  apply mono
  intro i hi
  have hsize : 0 ≤ B.size i := Rat.le_trans (Rat.le_of_lt B.hb) (B.sizes i hi).1
  have h₁ := Rat.mul_le_mul_of_nonneg_right M.compare hsize
  have h₂ := Rat.mul_le_mul_of_nonneg_left (B.lower i hi) (Rat.le_of_lt M.positive)
  change δ * (p * B.size i) ≤ δ * (2 * B.z i) at h₂
  have h₃ : τ * B.size i ≤ δ * B.z i := by grind
  have h₄ := Rat.mul_le_mul_of_nonneg_right h₃ (square (f i))
  grind
theorem rayleigh (f : I → Rat) (hf : total A (fun i => B.z i * f i) = 0) :
    dot A B.z f (act A B.Q f) ≤ δ * dot A B.z f f := by
  let c := total A (fun i => B.size i * f i) / total A B.size
  have hv : 0 < total A B.size := by
    apply total_pos M.nonempty
    intro i hi
    have h := (B.sizes i hi).1
    have hb := B.hb
    grind
  have hc : total A (fun i => B.size i * (f i - c)) = 0 := by
    calc
      _ = total A (fun i => B.size i * f i - B.size i * c) := by
        apply total_eq
        intro i _
        grind
      _ = total A (fun i => B.size i * f i) - total A B.size * c := by rw [sub, mul]
      _ = 0 := by unfold c; rw [Rat.mul_comm (total A B.size),
        Rat.div_mul_cancel (Rat.ne_of_gt hv), Rat.sub_self]
  have h := Rat.le_trans (M.upper (fun i => f i - c) hc) (M.size_bound _)
  rw [← B.form, B.shifted_form f c hf, B.shifted_norm f c hf] at h
  have hm := Rat.mul_nonneg (Rat.le_of_lt (B.Z_pos M.nonempty)) (square c)
  have hδ : δ ≤ 1 := Rat.le_trans M.small (by grind)
  have h' := Rat.mul_le_mul_of_nonneg_right hδ hm
  grind
theorem contraction (f : I → Rat) (hf : total A (fun i => B.z i * f i) = 0) :
    dot A B.z (act A B.Q f) (act A B.Q f) ≤ δ*δ*dot A B.z f f := by
  have hg : total A (fun i => B.z i * act A B.Q f i) = 0 := by rw [B.invariant, hf]
  have h := M.positive_form (fun i => δ*f i - act A B.Q f i)
  rw [act_lin, dot_lin_left, dot_lin, dot_lin, B.self_adjoint f (act A B.Q f)] at h
  have h₁ := Rat.mul_le_mul_of_nonneg_left (M.rayleigh f hf) (square δ)
  have h₂ := M.rayleigh _ hg
  apply Rat.le_of_mul_le_mul_left _ M.positive
  grind
end Mixing
end Routes.Blocks
-- Powers
namespace Routes.Blocks
variable {I : Type} {A : List I} {b p C τ δ : Rat} (B : Blocks A b p C)
def iter (k : Nat) (f : I → Rat) : I → Rat :=
  match k with
  | 0 => f
  | t+1 => act A B.Q (iter t f)
theorem iter_act (k : Nat) (f : I → Rat) :
    B.iter k (act A B.Q f) = act A B.Q (B.iter k f) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iter, ih, ← iter]
theorem iter_shift (k : Nat) (f : I → Rat) (a : Rat) (i : I) (hi : i ∈ A) :
    B.iter k (fun j => f j - a) i = B.iter k f i - a := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [iter, iter, act_congr (Q := B.Q) (f := B.iter k (fun j => f j - a))
      (g := fun j => B.iter k f j - a) ih, B.act_shift (B.iter k f) a i hi]
theorem iter_invariant (k : Nat) (f : I → Rat) :
    total A (fun i => B.z i * B.iter k f i) = total A (fun i => B.z i * f i) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [iter, B.invariant, ih]
theorem centered_form (k : Nat) (f : I → Rat) (a : Rat)
    (ha : total A (fun i => B.z i * f i) = B.Z * a) :
    dot A B.z (fun i => f i - a) (B.iter k (fun i => f i - a)) =
      dot A B.z f (B.iter k f) - B.Z*a*a := by
  rw [dot_congr (m := B.z) (fun i _ => (rfl : f i - a = f i - a)) (B.iter_shift k f a),
    dot_shift_left A B.z f (fun _ => a), dot_shift A B.z f (B.iter k f) (fun _ => a),
    dot_shift A B.z (fun _ => a) (B.iter k f) (fun _ => a), dot_const,
    dot_comm A B.z (fun _ => a) (B.iter k f), dot_zero, dot_zero, B.iter_invariant, ha]
  unfold Z
  grind
namespace Mixing
variable {B : Blocks A b p C} (M : Mixing B τ δ)
include M
theorem power (k : Nat) (f : I → Rat) (hf : total A (fun i => B.z i * f i) = 0) :
    dot A B.z f (B.iter k f) ≤ δ^k * dot A B.z f f := by
  match k with
  | 0 =>
    rw [iter, Rat.pow_zero, Rat.one_mul] <;> exact Rat.le_refl
  | 1 =>
    rw [Rat.pow_succ, Rat.pow_zero, Rat.one_mul]
    exact M.rayleigh _ hf
  | k+2 =>
    have hg : total A (fun i => B.z i * act A B.Q f i) = 0 := by rw [B.invariant, hf]
    have ih := power k _ hg
    have h := Rat.mul_le_mul_of_nonneg_left (M.contraction f hf)
      (Rat.pow_nonneg (n := k) (Rat.le_of_lt M.positive))
    rw [B.iter_act] at ih
    rw [iter, B.self_adjoint, iter, Rat.pow_succ, Rat.pow_succ]
    refine Rat.le_trans ih (Rat.le_trans h ?_)
    grind
termination_by k
theorem centered_power (k : Nat) (f : I → Rat) (a : Rat)
    (ha : total A (fun i => B.z i * f i) = B.Z * a) :
    dot A B.z f (B.iter k f) - B.Z*a*a ≤ δ^k * (dot A B.z f f - B.Z*a*a) := by
  have hz : total A (fun i => B.z i * (f i - a)) = 0 := by
    calc
      _ = total A (fun i => B.z i * f i - B.z i * a) := by
        apply total_eq
        intro i _
        grind
      _ = 0 := by rw [sub, mul, ha]; unfold Z; rw [Rat.sub_self]
  have h := M.power k _ hz
  have h0 := B.centered_form 0 f a ha
  simp only [iter] at h0
  rw [B.centered_form k f a ha, h0] at h
  exact h
end Mixing
end Routes.Blocks
-- Diagonal
namespace Routes
variable {I : Type} {A : List I} {b p C τ δ : Rat}
def spike [DecidableEq I] (i j : I) : Rat := if j = i then 1 else 0
theorem eval_spike [DecidableEq I] (i : I) (hi : i ∈ A)
    (hd : A.Nodup) (f : I → Rat) :
    total A (fun j => f j * spike i j) = f i := by
  induction A with
  | nil => simp at hi
  | cons x xs ih =>
    obtain ⟨hx,hd'⟩ := List.nodup_cons.mp hd
    rw [total_cons]
    rcases List.mem_cons.mp hi with e | h
    · subst x
      have h0 : total xs (fun j => f j * spike i j) = total xs (fun _ => 0) := by
        apply total_eq
        intro j hj
        have hji : j ≠ i := fun e => hx (e ▸ hj)
        simp [spike, hji, Rat.mul_zero]
      rw [h0, const, Rat.mul_zero]
      simp [spike, Rat.mul_one, Rat.add_zero]
    · have hxi : x ≠ i := fun e => hx (e.symm ▸ h)
      rw [ih h hd']
      simp [spike, hxi, Rat.mul_zero, Rat.zero_add]
theorem dot_spike [DecidableEq I] (i : I) (hi : i ∈ A)
    (hd : A.Nodup) (w f : I → Rat) :
    dot A w (spike i) f = w i * f i := by
  rw [dot_comm]
  exact eval_spike i hi hd (fun j => w j * f j)
namespace Blocks
variable (B : Blocks A b p C)
theorem station_upper {i : I} (hi : i ∈ A) :
    B.π i ≤ 4*C/A.length := by
  have ha : A ≠ [] := by intro he; rw [he] at hi; simp at hi
  have hn : 0 < (A.length : Rat) := Rat.natCast_pos.mpr (List.length_pos_iff.mpr ha)
  have h : total A (fun _ => B.π i) ≤ total A (fun j => 4*C*B.π j) := by
    apply mono
    intro j hj
    exact B.ratio hi hj
  rw [const, scale, B.π_normalized ha, Rat.mul_one] at h
  apply Rat.le_of_mul_le_mul_right _ hn
  rw [Rat.div_mul_cancel (Rat.ne_of_gt hn), Rat.mul_comm]
  exact h
theorem unnormalize (i : I) (hi : i ∈ A) : B.Z * B.π i = B.z i := by
  have ha : A ≠ [] := by intro he; rw [he] at hi; simp at hi
  unfold π
  rw [Rat.mul_comm, Rat.div_mul_cancel (Rat.ne_of_gt (B.Z_pos ha))]
namespace Mixing
variable {B : Blocks A b p C} (M : Mixing B τ δ)
include M
theorem diagonal_sharp [DecidableEq I] (hd : A.Nodup) (i : I)
    (hi : i ∈ A) (k : Nat) :
    B.iter k (spike i) i ≤ B.π i + δ^k * (1 - B.π i) := by
  have ha : total A (fun j => B.z j * spike i j) = B.Z * B.π i := by
    rw [eval_spike i hi hd, B.unnormalize i hi]
  have h := M.centered_power k (spike i) (B.π i) ha
  rw [dot_spike i hi hd, dot_spike i hi hd, B.unnormalize i hi,
    show spike i i = 1 by simp [spike]] at h
  apply Rat.le_of_mul_le_mul_left _ (B.z_pos hi)
  grind
theorem diagonal [DecidableEq I] (hd : A.Nodup) (i : I)
    (hi : i ∈ A) (k : Nat) :
    B.iter k (spike i) i ≤ 4*C/A.length + δ^k := by
  have h₁ := B.station_upper hi
  have h₂ := Rat.mul_nonneg (Rat.pow_nonneg (n := k) (Rat.le_of_lt M.positive))
    (Rat.le_of_lt (B.π_pos hi))
  have h₃ := M.diagonal_sharp hd i hi k
  grind
end Mixing
end Blocks
end Routes
-- Cut
namespace Routes
variable {I : Type} [DecidableEq I] {S U : List I} {b p C τ δ : Rat}
def mask (S : List I) (i : I) : Rat := if i ∈ S then 1 else 0
theorem eval_mask (hd : ∀ i ∈ U, i ∉ S) (f : I → Rat) :
    total (S ++ U) (fun j => f j * mask S j) = total S f := by
  have hs : total S (fun j => f j * mask S j) = total S f := by
    apply total_eq
    intro i hi
    simp [mask, hi, Rat.mul_one]
  have hu : total U (fun j => f j * mask S j) = total U (fun _ => 0) := by
    apply total_eq
    intro i hi
    simp [mask, hd i hi, Rat.mul_zero]
  rw [total_append, hs, hu, const, Rat.mul_zero, Rat.add_zero]
theorem dot_mask (hd : ∀ i ∈ U, i ∉ S) (w f : I → Rat) :
    dot (S ++ U) w (mask S) f = total S (fun i => w i * f i) := by
  rw [dot_comm]
  exact eval_mask hd (fun i => w i * f i)
namespace Blocks
variable (B : Blocks (S ++ U) b p C)
theorem norm_mask (hd : ∀ i ∈ U, i ∉ S) :
    dot (S ++ U) B.z (mask S) (mask S) = total S B.z := by
  rw [dot_mask hd]
  apply total_eq
  intro i hi
  simp [mask, hi, Rat.mul_one]
theorem cut_form (hd : ∀ i ∈ U, i ∉ S) :
    dot (S ++ U) B.z (mask S) (B.iter 1 (mask S)) =
      total S B.z - B.Z * total S (fun i => B.π i * total U (B.Q i)) := by
  rw [dot_mask hd, ← scale, ← sub]
  apply total_eq
  intro i hi
  have hi' : i ∈ S ++ U := List.mem_append_left _ hi
  have hQ := B.Q_normalized hi'
  rw [total_append] at hQ
  have h : B.iter 1 (mask S) i = 1 - total U (B.Q i) := by
    change total (S ++ U) (fun j => B.Q i j * mask S j) = _
    rw [eval_mask hd]
    grind
  rw [h, ← Rat.mul_assoc B.Z, B.unnormalize _ hi']
  grind
omit [DecidableEq I] in
theorem cut_mass : total S B.z = B.Z * total S B.π := by
  rw [← scale]
  apply total_eq
  intro i hi
  exact (B.unnormalize i (List.mem_append_left _ hi)).symm
namespace Mixing
variable {B : Blocks (S ++ U) b p C} (M : Mixing B τ δ)
include M
theorem poincare (hd : ∀ i ∈ U, i ∉ S) :
    1/2 * total S B.π * total U B.π ≤
      total S (fun i => B.π i * total U (B.Q i)) := by
  have ha : total (S ++ U) (fun j => B.z j * mask S j) = B.Z * total S B.π := by
    rw [eval_mask hd, B.cut_mass]
  have h := M.centered_power 1 _ _ ha
  rw [B.cut_form hd, B.norm_mask hd, B.cut_mass, Rat.pow_succ, Rat.pow_zero, Rat.one_mul] at h
  have htotal := B.π_normalized M.nonempty
  rw [total_append] at htotal
  have hS : 0 ≤ total S B.π := nonneg
    (fun i hi => Rat.le_of_lt (B.π_pos (List.mem_append_left _ hi)))
  have hU : 0 ≤ total U B.π := nonneg
    (fun i hi => Rat.le_of_lt (B.π_pos (List.mem_append_right _ hi)))
  have hZ := B.Z_pos M.nonempty
  have ht : B.Z * total S B.π - B.Z * total S B.π * total S B.π =
      B.Z * total S B.π * total U B.π := by
    rw [show total U B.π = 1 - total S B.π by grind]
    grind
  have hδ := Rat.mul_le_mul_of_nonneg_right M.small
    (Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt hZ) hS) hU)
  rw [ht] at h
  apply Rat.le_of_mul_le_mul_left _ hZ
  grind
theorem outgoing_slots {Slot : Type} (slots : List Slot) (hd : ∀ i ∈ U, i ∉ S)
    (hs : 0 < S.length) (hlen : S.length ≤ U.length) :
    1/(4*(4*C)^2) * slots.length * S.length ≤
      total S (fun i => total slots (fun _ => total U (B.Q i))) :=
  B.outgoing slots hs hlen (M.poincare hd)
end Mixing
end Blocks
end Routes
-- ConnectedCuts
namespace ConnectedCuts
variable {V E : Type}
variable (G : V → List V)
def asSet (S : List V) : V → Prop := fun v => v ∈ S
def ConnectedAt (root : V) (S : List V) : Prop :=
  root ∈ S ∧ ∀ U : List V, U ⊆ S → root ∈ U → (∃ x ∈ S, x ∉ U) →
    ∃ x ∈ U, ∃ y ∈ S, y ∉ U ∧ y ∈ G x
def walks : Nat → V → List (List V)
  | 0, _ => [[]]
  | n+1, r => (G r).flatMap fun x => (walks n x).map (List.cons x)
theorem walks_step (n : Nat) (r x : V) (w : List V) :
    x :: w ∈ walks G (n+1) r ↔ x ∈ G r ∧ w ∈ walks G n x := by
  simp [walks]
theorem walk_count (H : Nat) (hd : ∀ v, (G v).length ≤ H) (n : Nat) (r : V) :
    (walks G n r).length ≤ H^n := by
  induction n generalizing r with
  | zero => simp [walks]
  | succ n ih =>
    have aux : ∀ L : List V,
        (L.flatMap fun x => (walks G n x).map (List.cons x)).length ≤ H^n * L.length := by
      intro L
      induction L with
      | nil => simp
      | cons x L recL =>
        rw [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, Nat.mul_succ]
        have := ih x
        omega
    rw [walks, Nat.pow_succ]
    exact Nat.le_trans (aux (G r)) (Nat.mul_le_mul_left _ (hd r))
theorem splice (n : Nat) (r x y : V) (w : List V)
    (hw : w ∈ walks G n r) (hx : x ∈ r :: w) (hy : y ∈ G x) (hb : x ∈ G y) :
    ∃ w' ∈ walks G (n+2) r, ∀ z, z ∈ r :: w' ↔ z = y ∨ z ∈ r :: w := by
  induction n generalizing r w with
  | zero =>
    have he : w = [] := by simpa [walks] using hw
    subst w
    have hxr : x = r := by simpa using hx
    subst x
    refine ⟨[y,r], (walks_step G 1 r y [r]).mpr ⟨hy,
      (walks_step G 0 y r []).mpr ⟨hb, by simp [walks]⟩⟩, ?_⟩
    intro z
    simp; grind
  | succ n ih =>
    rcases List.mem_cons.mp hx with hr|ht
    · subst x
      refine ⟨y :: r :: w, (walks_step G (n+2) r y _).mpr ⟨hy,
        (walks_step G (n+1) y r _).mpr ⟨hb, hw⟩⟩, ?_⟩
      intro z
      simp; grind
    · cases w with
      | nil => simp at ht
      | cons a w =>
        obtain ⟨ha,hp⟩ := (walks_step G n r a w).mp hw
        obtain ⟨w',hw',he⟩ := ih a w hp ht
        refine ⟨a :: w', (walks_step G (n+2) r a w').mpr ⟨ha,hw'⟩, ?_⟩
        intro z
        rw [List.mem_cons, he, List.mem_cons (a:=z) (b:=r)]
        grind
theorem coverage (hsym : ∀ x y, y ∈ G x → x ∈ G y) (root : V) (S : List V)
    (hn : S.Nodup) (hc : ConnectedAt G root S) :
    ∃ w ∈ walks G (2*(S.length-1)) root, asSet (root :: w) = asSet S := by
  have grow : ∀ k : Nat, k+1 ≤ S.length →
      ∃ U : List V, U.Nodup ∧ U ⊆ S ∧ root ∈ U ∧ U.length = k+1 ∧
      ∃ w ∈ walks G (2*k) root, ∀ z, z ∈ root :: w ↔ z ∈ U := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨[root], by simp, ?_, by simp, rfl, [], by simp [walks], by simp⟩
      intro x hx
      have he : x = root := by simpa using hx
      exact he.symm ▸ hc.1
    | succ k ih =>
      intro h
      obtain ⟨U,hu,sub,hr,len,w,hw,hmem⟩ := ih (by omega)
      have miss : ∃ x ∈ S, x ∉ U := by
        apply Classical.byContradiction
        intro hno
        have sub' : S ⊆ U := by
          intro x hx
          exact Classical.byContradiction (fun hm => hno ⟨x,hx,hm⟩)
        have := hn.length_le_of_subset sub'
        omega
      obtain ⟨x,hx,y,hy,hout,hxy⟩ := hc.2 U sub hr miss
      obtain ⟨w',hw',hm⟩ := splice G (2*k) root x y w hw ((hmem x).mpr hx)
        hxy (hsym x y hxy)
      refine ⟨y :: U, List.nodup_cons.mpr ⟨hout,hu⟩, ?_, .tail y hr,
        by simp [len], w', by simpa [Nat.mul_succ] using hw', ?_⟩
      · intro a ha
        rcases List.mem_cons.mp ha with e | ha
        · exact e.symm ▸ hy
        · exact sub ha
      · intro z
        rw [hm, hmem, List.mem_cons]
  have pos := List.length_pos_of_mem hc.1
  obtain ⟨U,hu,sub,_,len,w,hw,hm⟩ := grow (S.length-1) (by omega)
  refine ⟨w,hw,?_⟩
  funext z
  apply propext
  change z ∈ root :: w ↔ z ∈ S
  rw [hm]
  refine ⟨fun hz => sub hz, fun hz => ?_⟩
  apply Classical.byContradiction
  intro hno
  have hsub : z :: U ⊆ S := by
    intro x hx
    rcases List.mem_cons.mp hx with e | hx
    · exact e.symm ▸ hz
    · exact sub hx
  have t := (List.nodup_cons.mpr ⟨hno,hu⟩).length_le_of_subset hsub
  rw [List.length_cons] at t
  omega
theorem count (hsym : ∀ x y, y ∈ G x → x ∈ G y) (H : Nat)
    (hd : ∀ v, (G v).length ≤ H) (root : V) (s : Nat)
    (support : E → List V) (F : List E)
    (unique : (F.map fun e => asSet (support e)).Nodup)
    (h : ∀ e ∈ F, (support e).Nodup ∧ ConnectedAt G root (support e) ∧
      (support e).length = s) :
    F.length ≤ H^(2*(s-1)) := by
  have hsub : (F.map fun e => asSet (support e)) ⊆
      (walks G (2*(s-1)) root).map (fun w => asSet (root :: w)) := by
    intro f hf
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hf
    obtain ⟨hn,hc,hl⟩ := h e he
    obtain ⟨w,hw,hm⟩ := coverage G hsym root (support e) hn hc
    rw [hl] at hw
    exact List.mem_map.mpr ⟨w,hw,hm⟩
  have bound := unique.length_le_of_subset hsub
  rw [List.length_map, List.length_map] at bound
  exact Nat.le_trans bound (walk_count G H hd _ root)
def charge (support : E → List V) (p : E → Rat) (F : List E) : Rat :=
  (F.map fun e => p e * 2^(support e).length).sum
theorem split_charge (support : E → List V) (p : E → Rat) (F : List E) (f : E → Bool) :
    charge support p F = charge support p (F.filter fun e => !f e)
      + charge support p (F.filter f) := by
  induction F with
  | nil => simp [charge, Rat.zero_add]
  | cons e F ih =>
    unfold charge at *
    cases he : f e <;>
      simp only [List.filter_cons, he, Bool.not_true, Bool.not_false, Bool.false_eq_true,
        ↓reduceIte, List.map_cons, List.sum_cons, ih] <;> grind
theorem charge_le (support : E → List V) (p : E → Rat) (F : List E) (z : Rat)
    (h : ∀ e ∈ F, p e * 2^(support e).length ≤ z) :
    charge support p F ≤ z * F.length := by
  induction F with
  | nil => simp [charge, Rat.mul_zero]
  | cons e F ih =>
    have t := ih (fun x hx => h x (.tail e hx))
    have a := h e (by simp)
    unfold charge at t ⊢
    rw [List.map_cons, List.sum_cons, List.length_cons, Rat.natCast_add, Rat.mul_add]
    grind
theorem pow_product (x y : Rat) (n : Nat) : (x*y)^n = x^n*y^n := by
  induction n with
  | zero => rw [Rat.pow_zero, Rat.pow_zero, Rat.pow_zero, Rat.mul_one]
  | succ n ih =>
    rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_succ, ih]
    grind
theorem pow_plus (x : Rat) (n m : Nat) : x^(n+m) = x^n*x^m := by
  induction m with
  | zero => rw [Nat.add_zero, Rat.pow_zero, Rat.mul_one]
  | succ m ih => rw [Nat.add_succ, Rat.pow_succ, ih, Rat.pow_succ, Rat.mul_assoc]
theorem pow_times (x : Rat) (n m : Nat) : x^(n*m) = (x^n)^m := by
  induction m with
  | zero => rw [Nat.mul_zero, Rat.pow_zero, Rat.pow_zero]
  | succ m ih => rw [Nat.mul_succ, pow_plus, ih, Rat.pow_succ]
def theta (u : Nat) := (2:Rat) * ((8:Rat)/9)^u
theorem theta_nn (u : Nat) : 0 ≤ theta u :=
  Rat.mul_nonneg (by decide) (Rat.pow_nonneg (by grind))
theorem oneSize (hsym : ∀ x y, y ∈ G x → x ∈ G y) (H : Nat)
    (hd : ∀ v, (G v).length ≤ H) (root : V) (k : Nat)
    (support : E → List V) (p : E → Rat) (u : Nat) (F : List E)
    (unique : (F.map fun e => asSet (support e)).Nodup)
    (h : ∀ e ∈ F, (support e).Nodup ∧ ConnectedAt G root (support e) ∧
      (support e).length = k+1)
    (hp : ∀ e ∈ F, p e ≤ ((8:Rat)/9)^(u*(support e).length)) :
    charge support p F ≤ theta u * (theta u * (H:Rat)^2)^k := by
  have nc := count G hsym H hd root (k+1) support F unique h
  have h1 : charge support p F ≤ (theta u)^(k+1) * F.length := by
    apply charge_le
    intro e he
    have aux := Rat.mul_le_mul_of_nonneg_left (hp e he)
      (Rat.pow_nonneg (n:=(support e).length) (a:=(2:Rat)) (by decide))
    rw [Rat.mul_comm (p e), theta, pow_product, ← (h e he).2.2, ← pow_times]
    exact aux
  have h2 := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr nc)
    (Rat.pow_nonneg (n:=k+1) (theta_nn u))
  rw [Nat.add_sub_cancel, Nat.pow_mul, Rat.natCast_pow, Rat.natCast_pow, Rat.pow_succ] at h2
  apply Rat.le_trans h1
  rw [pow_product]
  grind
def series (t r : Rat) : Nat → Rat
  | 0 => 0
  | k+1 => t + r * series t r k
theorem series_succ (t r : Rat) (n : Nat) :
    series t r (n+1) = series t r n + t*r^n := by
  induction n with
  | zero => simp [series, Rat.pow_zero, Rat.mul_zero, Rat.add_zero, Rat.zero_add, Rat.mul_one]
  | succ n ih =>
    change t + r * series t r (n+1) = series t r (n+1) + t*r^(n+1)
    conv => rhs; arg 1; rw [series]
    rw [ih, Rat.pow_succ]
    grind
theorem series_bound (t r : Rat) (ht : t ≤ 1/32) (hr : r ≤ 1/2) (hn : 0 ≤ r)
    (n : Nat) : series t r n ≤ 1/16 := by
  induction n with
  | zero => rw [series]; grind
  | succ n ih =>
    have h := Rat.mul_le_mul_of_nonneg_left ih hn
    have h' := Rat.mul_le_mul_of_nonneg_right hr (show (0:Rat) ≤ 1/16 by grind)
    rw [series]
    grind
theorem series_charge (hsym : ∀ x y, y ∈ G x → x ∈ G y) (H : Nat)
    (hd : ∀ v, (G v).length ≤ H) (root : V)
    (support : E → List V) (p : E → Rat) (u : Nat) (F : List E)
    (unique : (F.map fun e => asSet (support e)).Nodup)
    (h : ∀ e ∈ F, (support e).Nodup ∧ ConnectedAt G root (support e))
    (hp : ∀ e ∈ F, p e ≤ ((8:Rat)/9)^(u*(support e).length))
    (n : Nat) (hl : ∀ e ∈ F, (support e).length ≤ n) :
    charge support p F ≤ series (theta u) (theta u * (H:Rat)^2) n := by
  induction n generalizing F with
  | zero =>
    cases F with
    | nil =>
      simp only [charge, List.map_nil, List.sum_nil, series]
      exact Rat.le_refl
    | cons e F =>
      have pos := List.length_pos_of_mem (h e (by simp)).2.1
      have := hl e (by simp)
      omega
  | succ n ih =>
    let f := fun e => decide ((support e).length = n+1)
    let A := F.filter fun e => !f e
    let B := F.filter f
    have subA : A.Sublist F := List.filter_sublist
    have subB : B.Sublist F := List.filter_sublist
    have hA := ih A ((subA.map _).nodup unique) (fun e he => h e (subA.subset he))
      (fun e he => hp e (subA.subset he)) (by
        intro e he
        have ha := (List.mem_filter.mp he).2
        simp only [f, Bool.not_eq_true', decide_eq_false_iff_not] at ha
        have := hl e (subA.subset he)
        omega)
    have hB := oneSize G hsym H hd root n support p u B
      ((subB.map _).nodup unique) (fun e he =>
        ⟨(h e (subB.subset he)).1,(h e (subB.subset he)).2,
          of_decide_eq_true (List.mem_filter.mp he).2⟩)
      (fun e he => hp e (subB.subset he))
    rw [split_charge support p F f,series_succ]
    change charge support p A + charge support p B ≤ _
    grind
theorem source_budget (hsym : ∀ x y, y ∈ G x → x ∈ G y) (H : Nat)
    (hd : ∀ v, (G v).length ≤ H) (root : V)
    (support : E → List V) (p : E → Rat) (u : Nat) (F : List E)
    (unique : (F.map fun e => asSet (support e)).Nodup)
    (h : ∀ e ∈ F, (support e).Nodup ∧ ConnectedAt G root (support e))
    (hp : ∀ e ∈ F, p e ≤ ((8:Rat)/9)^(u*(support e).length))
    (small : theta u ≤ 1/32) (ratio : theta u * (H:Rat)^2 ≤ 1/2) :
    charge support p F ≤ 1/16 := by
  have bounded : ∃ n : Nat, ∀ e ∈ F, (support e).length ≤ n := by
    clear unique h hp
    induction F with
    | nil => exact ⟨0, by simp⟩
    | cons e F ih =>
      obtain ⟨n,hn⟩ := ih
      refine ⟨n + (support e).length, ?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with he|ha
      · subst a; omega
      · have := hn a ha; omega
  obtain ⟨n,hn⟩ := bounded
  exact Rat.le_trans (series_charge G hsym H hd root support p u F unique h hp n hn)
    (series_bound _ _ small ratio
      (Rat.mul_nonneg (theta_nn u) (Rat.pow_nonneg Rat.natCast_nonneg)) n)
end ConnectedCuts
-- FourEvents
namespace FourEvents
open SourceLLL CycleEvents
variable {α E : Type}
structure Event (W : List (Draw α)) where
  bad : Draw α → Bool
  src : List Nat
  p : Rat
  nonempty : src ≠ []
  nodup : src.Nodup
  dep : SourceLLL.Supported bad src
  bound : SourceLLL.mass bad W ≤ p * SourceLLL.total W
variable {W : List (Draw α)}
def pack (W : List (Draw α)) (bad : Draw α → Bool) (src : List Nat) (p : Rat)
    (hne : src ≠ []) (dep : Supported bad src) (bound : mass bad W ≤ p * total W) :
    Event W where
  bad := bad
  src := distinct src
  p := p
  nonempty := by
    obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ hne
    exact List.ne_nil_of_mem ((distinct_mem i src).mpr hi)
  nodup := distinct_nodup _
  dep := by
    intro w v h
    exact dep w v (fun i hi => h i ((distinct_mem i src).mpr hi))
  bound := bound
def Fits (F : List (Event W)) : Prop :=
  ∀ i, SourceLLL.load Event.src Event.p i F ≤ 1/16
def Avoids (F : List (Event W)) (w : Draw α) : Prop := ∀ e ∈ F, e.bad w = false
theorem load_append (src : E → List Nat) (p : E → Rat) (i : Nat) (F G : List E) :
    load src p i (F ++ G) = load src p i F + load src p i G := by
  induction F with
  | nil => simp [load, Rat.zero_add]
  | cons e F ih =>
    rw [List.cons_append, load, ih, load, Rat.add_assoc]
theorem load_map (bundle : E → Event W) (i : Nat) (F : List E) :
    load Event.src Event.p i (F.map bundle) =
      load (fun e => (bundle e).src) (fun e => (bundle e).p) i F := by
  induction F with
  | nil => rfl
  | cons e F ih => simp only [List.map_cons, load, ih, cost]
theorem fits_map (bundle : E → Event W) (F : List E)
    (hb : ∀ i, load (fun e => (bundle e).src) (fun e => (bundle e).p) i F ≤ 1/16) :
    Fits (F.map bundle) := by
  intro i
  rw [load_map]
  exact hb i
theorem avoids_map (bundle : E → Event W) (F : List E) (w : Draw α) :
    Avoids (F.map bundle) w ↔ ∀ e ∈ F, (bundle e).bad w = false := by
  simp [Avoids]
theorem load_filter (src : E → List Nat) (p : E → Rat) (i : Nat) (F : List E) :
    load src p i F =
      ConnectedCuts.charge src p (F.filter fun e => decide (i ∈ src e)) := by
  induction F with
  | nil => rfl
  | cons e F ih =>
    rw [load, ih]
    by_cases he : i ∈ src e
    · simp [he, ConnectedCuts.charge, cost]
    · simp [he, Rat.zero_add]
theorem cut_load (G : Nat → List Nat) (hsym : ∀ x y, y ∈ G x → x ∈ G y)
    (H : Nat) (hd : ∀ v, (G v).length ≤ H)
    (src : E → List Nat) (p : E → Rat) (u : Nat) (F : List E)
    (unique : (F.map fun e => ConnectedCuts.asSet (src e)).Nodup)
    (hn : ∀ e ∈ F, (src e).Nodup)
    (hc : ∀ e ∈ F, ∀ i ∈ src e, ConnectedCuts.ConnectedAt G i (src e))
    (hp : ∀ e ∈ F, p e ≤ ((8:Rat)/9)^(u*(src e).length))
    (small : ConnectedCuts.theta u ≤ 1/32)
    (ratio : ConnectedCuts.theta u * (H:Rat)^2 ≤ 1/2) :
    ∀ i, load src p i F ≤ 1/16 := by
  intro i
  rw [load_filter]
  apply ConnectedCuts.source_budget G hsym H hd i src p u _
    ((List.filter_sublist.map _).nodup unique) _ _ small ratio
  · intro e he
    obtain ⟨hm,hi⟩ := List.mem_filter.mp he
    exact ⟨hn e hm, hc e hm i (of_decide_eq_true hi)⟩
  · intro e he
    exact hp e (List.mem_filter.mp he).1
theorem cuts_fit (G : Nat → List Nat) (hsym : ∀ x y, y ∈ G x → x ∈ G y)
    (H : Nat) (hd : ∀ v, (G v).length ≤ H) (u : Nat) (F : List (Event W))
    (unique : (F.map fun e => ConnectedCuts.asSet e.src).Nodup)
    (hc : ∀ e ∈ F, ∀ i ∈ e.src, ConnectedCuts.ConnectedAt G i e.src)
    (hp : ∀ e ∈ F, e.p ≤ ((8:Rat)/9)^(u*e.src.length))
    (small : ConnectedCuts.theta u ≤ 1/32)
    (ratio : ConnectedCuts.theta u * (H:Rat)^2 ≤ 1/2) :
    Fits F :=
  cut_load G hsym H hd Event.src Event.p u F unique (fun e _ => e.nodup) hc hp small ratio
theorem load_combined (dirty collision cycle cuts : List (Event W))
    (h₁ : Fits dirty) (h₂ : Fits collision) (h₃ : Fits cycle) (h₄ : Fits cuts) :
    ∀ i, 2 * load Event.src Event.p i (dirty ++ collision ++ cycle ++ cuts) ≤ 1 := by
  intro i
  rw [load_append, load_append, load_append]
  have a := h₁ i
  have b := h₂ i
  have c := h₃ i
  have d := h₄ i
  grind
theorem avoid_four (x₀ : α) (samples : Nat → List α) (d : Nat) (I : List Nat)
    (hne : ∀ i ∈ I, samples i ≠ [])
    (dirty collision cycle cuts : List (Event (space x₀ samples d I)))
    (h₁ : Fits dirty) (h₂ : Fits collision) (h₃ : Fits cycle) (h₄ : Fits cuts) :
    ∃ w ∈ space x₀ samples d I,
      Avoids dirty w ∧ Avoids collision w ∧ Avoids cycle w ∧ Avoids cuts w := by
  have rows_ne : ∀ i ∈ I, rows x₀ samples d i ≠ [] := by
    intro i hi
    exact nonempty_product _ _ _ (fun _ _ => hne i hi)
  obtain ⟨w,hw,ha⟩ := product_avoid Event.bad Event.src Event.p
    (fun _ _ => x₀) (rows x₀ samples d) I rows_ne (fun e => e.dep) (fun e => e.bound)
    (dirty ++ collision ++ cycle ++ cuts) (load_combined _ _ _ _ h₁ h₂ h₃ h₄)
    (fun e _ => e.nonempty)
  change Avoids (dirty ++ collision ++ cycle ++ cuts) w at ha
  refine ⟨w,hw,?_,?_,?_,?_⟩ <;> intro e he <;> exact ha e (by simp only [List.mem_append]; grind)
end FourEvents
-- CutTail
namespace CutTail
theorem mulmono {a b c d : Rat} (x : 0 ≤ a) (y : 0 ≤ c)
    (h : a ≤ b) (k : c ≤ d) : a * c ≤ b * d :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h y)
    (Rat.mul_le_mul_of_nonneg_left k (Rat.le_trans x h))
theorem powmono {a b : Rat} (n : Nat) (x : 0 ≤ a) (h : a ≤ b) : a ^ n ≤ b ^ n := by
  induction n with
  | zero => simp [Rat.pow_zero]
  | succ n ih =>
    rw [Rat.pow_succ, Rat.pow_succ]
    exact mulmono (Rat.pow_nonneg x) x ih h
theorem pmul (x y : Rat) (n : Nat) : (x*y)^n = x^n*y^n := by
  induction n with
  | zero => simp [Rat.pow_zero]
  | succ n ih =>
    rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_succ, ih]
    grind
theorem bernoulli (t : Rat) (ht : 0 ≤ t) (n : Nat) :
    (1-(n:Rat)*t)*(1+t)^n ≤ 1 := by
  induction n with
  | zero => simp [Rat.pow_zero] <;> grind
  | succ n ih =>
    have tt := Rat.mul_nonneg ht ht
    have aa := Rat.mul_nonneg (Rat.natCast_nonneg (a:=n)) tt
    have h : (1-((n:Rat)+1)*t)*(1+t) ≤ 1-(n:Rat)*t := by
      have e : (1-((n:Rat)+1)*t)*(1+t) = 1-(n:Rat)*t - (n:Rat)*(t*t) - t*t := by grind
      rw [e]; grind
    rw [Rat.pow_succ, Rat.natCast_add]
    have v := Rat.mul_le_mul_of_nonneg_right h (Rat.pow_nonneg (n:=n) (show (0:Rat) ≤ 1+t by grind))
    apply Rat.le_trans _ ih
    change (1-((n:Rat)+1)*t)*((1+t)^n*(1+t)) ≤ (1-(n:Rat)*t)*(1+t)^n
    rw [Rat.mul_comm ((1+t)^n), ← Rat.mul_assoc]
    exact v
def factor : List Rat → Rat
| [] => 1
| p :: ps => (1-p/2) * factor ps
theorem factorNN {ps : List Rat} (hp : ∀ p ∈ ps, p ≤ 1) : 0 ≤ factor ps := by
  induction ps with
  | nil => exact (by decide : (0:Rat) ≤ 1)
  | cons p ps ih =>
    have h := hp p (by simp)
    exact Rat.mul_nonneg (show 0 ≤ 1-p/2 by grind)
      (ih (fun x hx => hp x (by simp [hx])))
theorem sumNN {ps : List Rat} (hp : ∀ p ∈ ps, 0 ≤ p) : 0 ≤ ps.sum := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have := hp p (by simp)
    have := ih (fun x hx => hp x (by simp [hx]))
    rw [List.sum_cons]; grind
theorem scaled (ps : List Rat) (hp : ∀ p ∈ ps, 0 ≤ p ∧ p ≤ 1)
    (m : Nat) (hm : 0 < m) :
    factor ps * (1 + ps.sum * (2*(m:Rat))⁻¹)^m ≤ 1 := by
  have hm' : 0 < (m:Rat) := Rat.natCast_pos.mpr hm
  let u : Rat := (2*(m:Rat))⁻¹
  have hu : 0 < u := Rat.inv_pos.mpr (by grind)
  have eq : 2*(m:Rat)*u=1 := Rat.mul_inv_cancel _ (by grind)
  induction ps with
  | nil =>
    rw [List.sum_nil, factor, Rat.zero_mul, Rat.add_zero, Rat.one_mul]
    have eqone : ∀ k : Nat, (1:Rat)^k=1 := by
      intro k; induction k with
      | zero => rfl
      | succ k ih => rw [Rat.pow_succ, ih, Rat.one_mul]
    rw [eqone] <;> exact Rat.le_refl
  | cons p ps ih =>
    have h := hp p (by simp)
    have hh : ∀ x ∈ ps, 0 ≤ x ∧ x ≤ 1 := fun x hx => hp x (by simp [hx])
    have pu := Rat.mul_nonneg h.1 (show 0 ≤ u by grind)
    have su := Rat.mul_nonneg (sumNN (fun x hx => (hh x hx).1)) (show 0 ≤ u by grind)
    have inn := Rat.mul_nonneg pu su
    have pp : (m:Rat)*(p*u)=p/2 := by
      have eq' : 2*((m:Rat)*(p*u)) = p*(2*(m:Rat)*u) := by grind
      rw [eq] at eq'; grind
    have sh := bernoulli _ pu m
    rw [pp] at sh
    have h1 : 1+(p+ps.sum)*u ≤ (1+p*u)*(1+ps.sum*u) := by
      have e : (1+p*u)*(1+ps.sum*u) = 1+(p+ps.sum)*u + p*u*(ps.sum*u) := by grind
      rw [e]; grind
    have h2 : 0 ≤ 1+(p+ps.sum)*u := by rw [Rat.add_mul]; grind
    have pow := powmono m h2 h1
    rw [pmul] at pow
    have fn := factorNN (ps:=ps) (fun x hx => (hh x hx).2)
    have hn : 0 ≤ 1-p/2 := by grind
    have bound := Rat.mul_le_mul_of_nonneg_left pow (Rat.mul_nonneg hn fn)
    rw [factor,List.sum_cons]
    apply Rat.le_trans bound
    have endp := mulmono (Rat.mul_nonneg hn (Rat.pow_nonneg (n:=m) (show 0 ≤ 1+p*u by grind)))
     (Rat.mul_nonneg fn (Rat.pow_nonneg (n:=m) (show 0 ≤ 1+ps.sum*u by grind))) sh (ih hh)
    rw [Rat.one_mul] at endp
    have e : (1-p/2)*factor ps*((1+p*u)^m*(1+ps.sum*u)^m) =
             ((1-p/2)*(1+p*u)^m)*(factor ps*(1+ps.sum*u)^m) := by
      generalize (1+p*u)^m = x
      generalize (1+ps.sum*u)^m = y
      grind
    rw [e]; exact endp
end CutTail
namespace CutTail
theorem powTwice (q : Rat) (r : Nat) : q^(2*r) = (q*q)^r := by
  induction r with
  | zero => simp [Rat.pow_zero]
  | succ r ih =>
    rw [Nat.mul_succ, Rat.pow_succ q, Rat.pow_succ q, ih, Rat.pow_succ _ r, Rat.mul_assoc]
theorem onepow (n : Nat) : (1:Rat)^n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Rat.pow_succ, ih, Rat.one_mul]
theorem decay (ps : List Rat) (hp : ∀ p ∈ ps, 0 ≤ p ∧ p ≤ 1)
    (r : Nat) (hr : 0 < r) (big : ((2*r:Nat):Rat) ≤ ps.sum) :
    (2:Rat)^r * factor ps ≤ ((8:Rat)/9)^r := by
  let m := 2*r
  have hm : 0 < m := by unfold m; omega
  have h : 0 < (m:Rat) := Rat.natCast_pos.mpr hm
  have invpos : 0 < (2*(m:Rat))⁻¹ := Rat.inv_pos.mpr (by grind)
  have eq : 2*(m:Rat)*(2*(m:Rat))⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
  rw [Rat.mul_assoc] at eq
  have hs : (3:Rat)/2 ≤ 1 + ps.sum*(2*(m:Rat))⁻¹ := by
    have t := Rat.mul_le_mul_of_nonneg_right (show (m:Rat) ≤ ps.sum from big) (Rat.le_of_lt invpos)
    grind
  have aux := scaled ps hp m hm
  have f := factorNN (ps:=ps) (fun x hx => (hp x hx).2)
  have v := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (powmono m (by grind : (0:Rat) ≤ 3/2) hs) f) aux
  unfold m at v
  rw [powTwice] at v
  have b := Rat.mul_le_mul_of_nonneg_right v (Rat.pow_nonneg (n:=r) (by grind : (0:Rat) ≤ 8/9))
  rw [Rat.one_mul, Rat.mul_assoc, ← pmul, show ((3:Rat)/2*(3/2))*(8/9)=2 by grind, Rat.mul_comm] at b
  exact b
def avg (f : Nat → Rat) : List Rat → Nat → Rat
| [], a => f a
| p :: ps, a => (1-p)*avg f ps a + p*avg f ps (a+1)
theorem avgOrder (ps : List Rat) (hp : ∀ p ∈ ps, 0 ≤ p ∧ p ≤ 1)
    (f g : Nat → Rat) (h : ∀ k, f k ≤ g k) (a : Nat) :
    avg f ps a ≤ avg g ps a := by
  induction ps generalizing a with
  | nil => exact h a
  | cons p ps ih =>
    have H := hp p (by simp)
    have htail := ih (fun x hx => hp x (by simp [hx]))
    have v := Rat.mul_le_mul_of_nonneg_left (htail a) (show 0 ≤ 1-p by grind)
    have w := Rat.mul_le_mul_of_nonneg_left (htail (a+1)) H.1
    rw [avg,avg]; grind
theorem transform (ps : List Rat) (u : Rat) (a : Nat) :
    avg (fun k => u*((1:Rat)/2)^k) ps a = u*((1:Rat)/2)^a * factor ps := by
  induction ps generalizing a with
  | nil => rw [avg, factor, Rat.mul_one]
  | cons p ps ih =>
    rw [avg, ih, ih, Rat.pow_succ, factor]
    generalize factor ps = q
    generalize ((1:Rat)/2)^a = h
    grind
def below (r k : Nat) : Rat := if k ≤ r then 1 else 0
theorem markovPoint (r k : Nat) : below r k ≤ (2:Rat)^r*(1/2)^k := by
  unfold below
  split
  next hk =>
    have mono : ∀ l : Nat, k ≤ l → (2:Rat)^k ≤ 2^l := by
      intro l kl
      induction kl with
      | refl => exact Rat.le_refl
      | @step n h ih =>
        rw [Rat.pow_succ]
        have := Rat.pow_nonneg (n:=n) (by grind : (0:Rat) ≤ 2)
        grind
    have b := Rat.mul_le_mul_of_nonneg_right (mono r hk) (Rat.pow_nonneg (n:=k) (by grind : (0:Rat) ≤ 1/2))
    rw [← pmul,show (2:Rat)*(1/2)=1 by grind,onepow] at b
    exact b
  next =>
    exact Rat.mul_nonneg (Rat.pow_nonneg (by grind)) (Rat.pow_nonneg (by grind))
theorem lowerTail (ps : List Rat) (hp : ∀ p ∈ ps, 0 ≤ p ∧ p ≤ 1)
    (r : Nat) (hr : 0 < r) (big : ((2*r:Nat):Rat) ≤ ps.sum) :
    avg (below r) ps 0 ≤ ((8:Rat)/9)^r := by
  have b := avgOrder ps hp _ _ (markovPoint r) 0
  rw [transform, Rat.pow_zero, Rat.mul_one] at b
  exact Rat.le_trans b (decay ps hp r hr big)
end CutTail
-- TrialProduct
namespace CutTail
open SourceLLL
variable {α β : Type}
def amount (X : List α) := mass (fun _ => true) X
def raw (X : List α) (f : α → Rat) := (X.map f).sum
theorem raw_cons (x : α) (X : List α) (f : α → Rat) :
    raw (x::X) f = f x + raw X f := rfl
theorem raw_indicator (X : List α) (b : α → Bool) :
    raw X (fun x => if b x then 1 else 0) = mass b X := by
  induction X with
  | nil => rfl
  | cons x X ih => rw [raw_cons, ih, mass]
theorem raw_const (X : List α) (c : Rat) :
    raw X (fun _ => c) = amount X * c := by
  induction X with
  | nil => exact (Rat.zero_mul _).symm
  | cons x X ih =>
    rw [raw_cons, ih]; simp only [amount, mass, if_true, Rat.add_mul, Rat.one_mul]
theorem raw_scale (X : List α) (f : α → Rat) (c : Rat) :
    raw X (fun x => c * f x) = c * raw X f := by
  induction X with
  | nil => exact (Rat.mul_zero _).symm
  | cons x X ih => rw [raw_cons, raw_cons, ih, Rat.mul_add]
theorem raw_extend (i : Nat) (X : List α) (W : List (Assignment α))
    (f : Assignment α → Rat) :
    raw (extend i X W) f = raw X (fun x => raw W (fun w => f (setCoord i x w))) := by
  induction X with
  | nil => rfl
  | cons x X ih =>
    change raw (W.map (setCoord i x) ++ extend i X W) f = _
    rw [raw_cons, ← ih]
    simp [raw, List.sum_append, Function.comp_def]
theorem total_extend (i : Nat) (X : List α) (W : List (Assignment α)) :
    amount (extend i X W) = amount X * amount W := by
  have h := raw_extend i X W (fun _ => 1)
  simp only [raw_const, Rat.mul_one] at h
  exact h
theorem avg_append (ps qs : List Rat) (f : Nat → Rat) (k : Nat) :
    avg f (ps ++ qs) k = avg (avg f qs) ps k := by
  induction ps generalizing k with
  | nil => rfl
  | cons p ps ih => simp only [List.cons_append, avg, ih]
def Law (X : List α) (score : α → Nat) (ps : List Rat) : Prop :=
  ∀ (f : Nat → Rat) (a : Nat),
    raw X (fun x => f (a + score x)) = amount X * avg f ps a
theorem law_zero (X : List α) : Law X (fun _ => 0) [] := by
  intro f a
  exact raw_const X (f a)
theorem count_split (X : List α) (test : α → Bool) (u v : Rat) :
    raw X (fun x => if test x then v else u) =
      (amount X - mass test X) * u + mass test X * v := by
  induction X with
  | nil => change (0:Rat) = (0-0)*u+0*v; grind
  | cons x X ih =>
    rw [raw_cons, ih]; simp only [amount, mass, if_true]
    split <;> grind
theorem law_bit (X : List α) (test : α → Bool) (p : Rat)
    (h : mass test X = amount X * p) :
    Law X (fun x => if test x then 1 else 0) [p] := by
  intro f a
  have he : (fun x => f (a + if test x then 1 else 0)) =
      (fun x => if test x then f (a+1) else f a) := by
    funext x; split <;> rfl
  rw [he,count_split,h,avg,avg,avg]
  grind
def score (K : List Nat) (test : Nat → α → Nat) (w : Assignment α) : Nat :=
  (K.map (fun i => test i (w i))).sum
theorem score_cons (K : List Nat) (test : Nat → α → Nat) (i : Nat) (hi : i ∉ K)
    (x : α) (w : Assignment α) :
    score (i::K) test (setCoord i x w) = test i x + score K test w := by
  have ht : K.map (fun j => test j (setCoord i x w j)) =
      K.map (fun j => test j (w j)) := by
    apply List.map_congr_left
    intro j hj
    have h : j ≠ i := fun h => hi (h ▸ hj)
    simp [setCoord,h]
  unfold score
  rw [List.map_cons, List.sum_cons, ht]
  simp [setCoord]
theorem law_product (w₀ : Assignment α) (choices : Nat → List α)
    (K : List Nat) (hn : K.Nodup) (test : Nat → α → Nat) (rates : Nat → List Rat)
    (hl : ∀ i ∈ K, Law (choices i) (test i) (rates i)) :
    Law (productSpace w₀ choices K) (score K test) (K.flatMap rates) := by
  induction K with
  | nil => exact law_zero _
  | cons i K ih =>
    obtain ⟨hi,hK⟩ := List.nodup_cons.mp hn
    have htail := ih hK (fun j hj => hl j (.tail i hj))
    intro f a
    let W := productSpace w₀ choices K
    have he : (fun x => raw W (fun w => f (a + score (i::K) test (setCoord i x w)))) =
        (fun x => amount W * avg f (K.flatMap rates) (a + test i x)) := by
      funext x
      simp only [score_cons K test i hi, ← Nat.add_assoc]
      exact htail f (a + test i x)
    rw [productSpace, raw_extend, he, raw_scale, hl i (by simp), total_extend,
        List.flatMap_cons, avg_append, ← Rat.mul_assoc, Rat.mul_comm (amount W)]
theorem law_tail (X : List α) (count : α → Nat) (ps : List Rat)
    (hl : Law X count ps) (hp : ∀ p ∈ ps, 0 ≤ p ∧ p ≤ 1)
    (r : Nat) (hr : 0 < r) (hm : ((2*r : Nat):Rat) ≤ ps.sum) :
    mass (fun x => decide (count x ≤ r)) X ≤ ((8:Rat)/9)^r * amount X := by
  have h := hl (below r) 0
  simp only [Nat.zero_add] at h
  rw [← raw_indicator]
  simp only [decide_eq_true_eq]
  change raw X (fun x => below r (count x)) ≤ _
  rw [h, Rat.mul_comm _ (amount X)]
  exact Rat.mul_le_mul_of_nonneg_left (lowerTail ps hp r hr hm) (nonneg _ _)
end CutTail
-- CutEvent
namespace CutTail
open SourceLLL CycleEvents
variable {α : Type}
def rowCount (terminal : α → Nat) (U : List Nat) (d : Nat) (row : Assignment α) :=
  score (List.range d) (fun _ x => if terminal x ∈ U then 1 else 0) row
def outgoingCount (terminal : α → Nat) (U : List Nat) (d : Nat) (S : List Nat)
    (w : Draw α) : Nat :=
  score S (fun _ => rowCount terminal U d) w
def badCut (terminal : α → Nat) (U : List Nat) (d : Nat) (S : List Nat)
    (r : Nat) (w : Draw α) : Bool :=
  decide (outgoingCount terminal U d S w ≤ r)
theorem cut_supported (terminal : α → Nat) (U : List Nat) (d : Nat) (S : List Nat)
    (r : Nat) : Supported (badCut terminal U d S r) S := by
  intro w v hv
  have h : S.map (fun i => rowCount terminal U d (w i)) =
      S.map (fun i => rowCount terminal U d (v i)) := by
    apply List.map_congr_left
    intro i hi
    rw [hv i hi]
  simp only [badCut,outgoingCount,score,h]; rfl
theorem mass_zero (X : List α) : mass (fun _ => false) X = 0 := by
  induction X <;> simp_all [mass, Rat.add_zero]
theorem disjoint_union (X : List α) (f g : α → Bool) (h : ∀ x, f x → g x = false) :
    mass (fun x => f x || g x) X = mass f X + mass g X := by
  induction X with
  | nil => simp [mass, Rat.add_zero]
  | cons x X ih =>
    have hx := h x
    simp only [mass,ih]
    by_cases hf : f x = true
    · simp [hf,hx hf]; grind
    · simp [hf]; grind
theorem hit_mass (terminal : α → Nat) (samples : Nat → List α) (Q : Nat → Nat → Rat)
    (hQ : Marginals terminal samples Q) (U : List Nat) (hn : U.Nodup) (i : Nat) :
    mass (fun x => decide (terminal x ∈ U)) (samples i) =
      amount (samples i) * Routes.total U (Q i) := by
  induction U with
  | nil =>
    simp only [List.not_mem_nil, decide_false, mass_zero, Routes.total_nil, Rat.mul_zero]
  | cons u U ih =>
    obtain ⟨hu,hU⟩ := List.nodup_cons.mp hn
    have he : (fun x => decide (terminal x ∈ u::U)) =
        (fun x => (terminal x == u) || decide (terminal x ∈ U)) := by
      funext x
      by_cases he : terminal x = u <;> simp [he]
    rw [he,disjoint_union,hQ,ih hU,Routes.total_cons,Rat.mul_add,Rat.mul_comm (Q i u)]
    · rfl
    intro x hx
    simp only [beq_iff_eq] at hx
    simp [hx,hu]
def rates (q : Nat → Rat) (d i : Nat) : List Rat :=
  (List.range d).flatMap (fun _ => [q i])
theorem row_law (terminal : α → Nat) (samples : Nat → List α) (Q : Nat → Nat → Rat)
    (hQ : Marginals terminal samples Q) (U : List Nat) (hn : U.Nodup)
    (x₀ : α) (d i : Nat) :
    Law (rows x₀ samples d i) (rowCount terminal U d)
        (rates (fun j => Routes.total U (Q j)) d i) := by
  apply law_product _ _ _ List.nodup_range _ (fun _ => [Routes.total U (Q i)])
  intro j hj
  simpa only [decide_eq_true_eq] using law_bit (samples i) (fun x => decide (terminal x ∈ U)) _
    (hit_mass terminal samples Q hQ U hn i)
theorem cut_law (terminal : α → Nat) (samples : Nat → List α) (Q : Nat → Nat → Rat)
    (hQ : Marginals terminal samples Q) (U : List Nat)
    (x₀ : α) (d : Nat) (S K : List Nat) (hp : K.Perm (S++U)) (hn : (S++U).Nodup) :
    ∃ qs : List Rat, qs.Perm (S.flatMap (rates (fun j => Routes.total U (Q j)) d)) ∧
      Law (space x₀ samples d K) (outgoingCount terminal U d S) qs := by
  obtain ⟨hS,hU,hdis⟩ := List.nodup_append.mp hn
  let test := fun i (row : Assignment α) => if i ∈ S then rowCount terminal U d row else 0
  let q := fun j => Routes.total U (Q j)
  let ps := fun (i : Nat) => if i ∈ S then rates q d i else []
  have hl : ∀ i ∈ K, Law (rows x₀ samples d i) (test i) (ps i) := by
    intro i _
    by_cases hi : i ∈ S
    · simp only [test,ps, if_pos hi]
      exact row_law terminal samples Q hQ U hU x₀ d i
    · simp only [test,ps, if_neg hi]
      exact law_zero _
  have h := law_product (fun _ _ => x₀) (rows x₀ samples d) K (hp.symm.nodup hn) test ps hl
  have hz : ∀ i ∈ U, i ∉ S := fun i hi hi' => hdis i hi' i hi rfl
  have ht : score (S++U) test = outgoingCount terminal U d S := by
    funext w
    have h1 : S.map (fun i => test i (w i)) = S.map (fun i => rowCount terminal U d (w i)) :=
      List.map_congr_left (by intro i hi; simp [test,hi])
    have h2 : (U.map fun i => test i (w i)).sum = 0 := by
      suffices hz1 : ∀ L : List Nat, (∀ i ∈ L, i ∉ S) → (L.map fun i => test i (w i)).sum = 0 from hz1 U hz
      intro L hh
      induction L with
      | nil => rfl
      | cons u L ih =>
        rw [List.map_cons,List.sum_cons, ih (fun i hi => hh i (.tail u hi))]
        simp [test, hh u (by simp)]
    simp only [score, outgoingCount,List.map_append,List.sum_append,h1,h2,Nat.add_zero]
  have h1 : S.flatMap ps = S.flatMap (rates q d) := by
    suffices hh : ∀ L : List Nat, (∀ i ∈ L, i ∈ S) → L.flatMap ps = L.flatMap (rates q d) from hh S (by simp)
    intro L hh
    induction L with
    | nil => rfl
    | cons i L ih =>
      rw [List.flatMap_cons, List.flatMap_cons, ih (fun j hj => hh j (.tail i hj))]
      simp [ps,hh i (by simp)]
  have h2 : U.flatMap ps = [] :=
    List.flatMap_eq_nil_iff.mpr (fun i hi => by simp [ps,hz i hi])
  have perm := hp.flatMap_right ps
  rw [List.flatMap_append,h1,h2,List.append_nil] at perm
  have he : score K test = score (S++U) test := by
    funext w
    exact (hp.map (fun i => test i (w i))).sum_nat
  rw [he,ht] at h
  exact ⟨_,perm,h⟩
end CutTail
namespace CutTail
open SourceLLL CycleEvents
variable {α : Type}
theorem perm_sum {l m : List Rat} (h : l.Perm m) : l.sum = m.sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => rw [List.sum_cons,List.sum_cons,ih]
  | swap x y l => simp only [List.sum_cons]; grind
  | trans _ _ h₁ h₂ => exact h₁.trans h₂
theorem rates_sum (S : List Nat) (q : Nat → Rat) (d : Nat) :
    (S.flatMap (rates q d)).sum = Routes.total S (fun i =>
      Routes.total (List.range d) (fun _ => q i)) := by
  have aux : ∀ i (L : List Nat), (L.flatMap fun _ => [q i]).sum =
      Routes.total L (fun _ => q i) := by
    intro i L
    induction L with
    | nil => rfl
    | cons x L ih =>
      rw [List.flatMap_cons, List.singleton_append,List.sum_cons,ih,Routes.total_cons]
  induction S with
  | nil => rfl
  | cons i S ih =>
    rw [List.flatMap_cons,List.sum_append,ih,Routes.total_cons]
    unfold rates
    rw [aux]
theorem valid_rates {b p C : Rat} {S U : List Nat}
    (B : Routes.Blocks (S++U) b p C) (d : Nat) :
    ∀ x ∈ S.flatMap (rates (fun j => Routes.total U (B.Q j)) d), 0 ≤ x ∧ x ≤ 1 := by
  intro x hx
  obtain ⟨i,hi,hx⟩ := List.mem_flatMap.mp hx
  obtain ⟨_,_,he⟩ := List.mem_flatMap.mp hx
  rw [List.mem_singleton.mp he]
  have hi' : i ∈ S++U := List.mem_append_left _ hi
  have hs := B.Q_normalized hi'
  rw [Routes.total_append] at hs
  have hn : 0 ≤ Routes.total S (B.Q i) :=
    Routes.nonneg (fun j hj => B.Q_nonnegative hi' (List.mem_append_left _ hj))
  exact ⟨Routes.nonneg (fun j hj => B.Q_nonnegative hi' (List.mem_append_right _ hj)),by grind⟩
variable {b p C τ δ : Rat} {S U K : List Nat} {B : Routes.Blocks (S++U) b p C}
theorem cut_bound (terminal : α → Nat) (samples : Nat → List α) (x₀ : α)
    (hQ : Marginals terminal samples B.Q) (M : B.Mixing τ δ)
    (hperm : K.Perm (S++U)) (hn : (S++U).Nodup)
    (hs : 0 < S.length) (hlen : S.length ≤ U.length)
    (d u : Nat) (hu : 0 < u) (hd : ((2*u:Nat):Rat) ≤ 1/(4*(4*C)^2) * d) :
    mass (badCut terminal U d S (u * S.length)) (space x₀ samples d K) ≤
      ((8:Rat)/9)^(u * S.length) * total (space x₀ samples d K) := by
  obtain ⟨qs,hp,hl⟩ := cut_law terminal samples B.Q hQ U x₀ d S K hperm hn
  have hv := valid_rates B d
  have hdis : ∀ i ∈ U, i ∉ S := fun i hi hi' => (List.nodup_append.mp hn).2.2 i hi' i hi rfl
  have hmean := M.outgoing_slots (List.range d) hdis hs hlen
  rw [List.length_range] at hmean
  apply law_tail _ _ _ hl (fun x hx => hv x (hp.mem_iff.mp hx)) _ (Nat.mul_pos hu hs)
  rw [perm_sum hp,rates_sum,← Nat.mul_assoc, Rat.natCast_mul (2*u)]
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hd Rat.natCast_nonneg) hmean
def cutEvent (terminal : α → Nat) (samples : Nat → List α) (x₀ : α)
    (hQ : Marginals terminal samples B.Q) (M : B.Mixing τ δ)
    (hperm : K.Perm (S++U)) (hn : (S++U).Nodup)
    (hs : 0 < S.length) (hlen : S.length ≤ U.length)
    (d u : Nat) (hu : 0 < u) (hd : ((2*u:Nat):Rat) ≤ 1/(4*(4*C)^2) * d) :
    FourEvents.Event (space x₀ samples d K) where
  bad := badCut terminal U d S (u * S.length)
  src := S
  p := ((8:Rat)/9)^(u * S.length)
  nonempty := List.length_pos_iff.mp hs
  nodup := (List.nodup_append.mp hn).1
  dep := cut_supported _ _ _ _ _
  bound := cut_bound terminal samples x₀ hQ M hperm hn hs hlen d u hu hd
end CutTail
-- CutFamily
namespace CutTail
open FourEvents CycleEvents ConnectedCuts
variable {α : Type}
def outside (K S : List Nat) := K.filter (fun i => decide (i ∉ S))
theorem outside_mem {K S : List Nat} {i : Nat} :
    i ∈ outside K S ↔ i ∈ K ∧ i ∉ S := by simp [outside]
theorem split (K S : List Nat) (hn : K.Nodup) (hs : S.Nodup) (sub : S ⊆ K) :
    K.Perm (S ++ outside K S) := by
  have hu : (outside K S).Nodup := hn.sublist List.filter_sublist
  have nd := List.nodup_append.mpr ⟨hs,hu,fun i hi j hj eq => (outside_mem.mp hj).2 (eq ▸ hi)⟩
  apply (List.perm_ext_iff_of_nodup hn nd).mpr
  intro i
  simp only [List.mem_append,outside_mem]
  by_cases hi : i ∈ S
  · simp [hi,sub hi]
  · simp [hi]
def Connected (G : Nat → List Nat) (S : List Nat) :=
  ∀ i ∈ S, ConnectedAt G i S
def Small (K S : List Nat) := S.Nodup ∧ S ⊆ K ∧ 0 < S.length ∧ 2*S.length ≤ K.length
def flow (K : List Nat) (target : Nat → Nat → Nat) (d : Nat) (S : List Nat) : Nat :=
  (S.map (fun i => ((List.range d).map (fun j =>
    if target i j ∈ outside K S then 1 else 0)).sum)).sum
theorem flow_perm (K : List Nat) (target : Nat → Nat → Nat) (d : Nat) {S U : List Nat}
    (h : S.Perm U) : flow K target d S = flow K target d U := by
  have ho : outside K S = outside K U := by
    apply List.filter_congr
    intro i _
    simp [h.mem_iff]
  unfold flow
  rw [ho]
  exact (h.map _).sum_nat
theorem disconnected {S : List Nat} {G : Nat → List Nat}
    (_hn : S.Nodup) (hc : ¬Connected G S) :
    ∃ A B : List Nat, S.Perm (A++B) ∧ 0 < A.length ∧ 0 < B.length ∧
      ∀ i ∈ A, ∀ j ∈ B, j ∉ G i := by
  have h₀ : ∃ i ∈ S, ¬ConnectedAt G i S := by
    apply Classical.byContradiction
    intro h
    apply hc
    intro i hi
    exact Classical.byContradiction (fun z => h ⟨i,hi,z⟩)
  obtain ⟨i,hi,hu⟩ := h₀
  have h₁ : ∃ U : List Nat, U ⊆ S ∧ i ∈ U ∧ (∃ x ∈ S, x ∉ U) ∧
      ¬∃ x ∈ U, ∃ y ∈ S, y ∉ U ∧ y ∈ G x := by
    apply Classical.byContradiction
    intro h
    apply hu
    refine ⟨hi,?_⟩
    intro U hs hmem hne
    exact Classical.byContradiction (fun z => h ⟨U,hs,hmem,hne,z⟩)
  obtain ⟨U,hU,hiU,⟨x,hx,hxU⟩,hno⟩ := h₁
  let p := fun i => decide (i ∈ U)
  have ha : i ∈ S.filter p := by simp [p,hi,hiU]
  have hb : x ∈ S.filter (fun j => !p j) := by simp [p,hx,hxU]
  refine ⟨_,_,(List.filter_append_perm p S).symm, List.length_pos_of_mem ha,
    List.length_pos_of_mem hb,?_⟩
  intro v hv w hw he
  simp only [List.mem_filter,p,decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not] at hv hw
  exact hno ⟨v,hv.2,w,hw.1,hw.2,he⟩
theorem flow_split {G : Nat → List Nat} (K : List Nat) (target : Nat → Nat → Nat)
    (d : Nat) (host : ∀ i ∈ K, ∀ j < d, target i j = i ∨ target i j ∈ G i)
    (symm : ∀ x y, y ∈ G x → x ∈ G y) {A B : List Nat} (sub : A++B ⊆ K)
    (hn : (A++B).Nodup) (no : ∀ i ∈ A, ∀ j ∈ B, j ∉ G i) :
    flow K target d (A++B) = flow K target d A + flow K target d B := by
  let m := fun S i => ((List.range d).map (fun j =>
    if target i j ∈ outside K S then 1 else 0)).sum
  have aux : ∀ X Y : List Nat, X ⊆ K → (∀ i ∈ X, ∀ j ∈ Y, i ≠ j ∧ j ∉ G i) →
      X.map (m (X++Y)) = X.map (m X) := by
    intro X Y hx he
    apply List.map_congr_left
    intro i hi
    unfold m
    apply congrArg List.sum
    apply List.map_congr_left
    intro j hj
    have hnY : target i j ∉ Y := by
      intro h
      have ha := he i hi _ h
      rcases host i (hx hi) j (List.mem_range.mp hj) with eq|e
      · exact ha.1 eq.symm
      · exact ha.2 e
    simp [outside_mem, hnY]
  have nd := (List.nodup_append.mp hn).2.2
  have h₁ := aux A B (fun _ hi => sub (List.mem_append_left _ hi))
    (fun i hi j hj => ⟨nd i hi j hj,no i hi j hj⟩)
  have h₂ := aux B A (fun _ hi => sub (List.mem_append_right _ hi))
    (fun i hi j hj => ⟨(nd j hj i hi).symm,fun e => no j hj i hi (symm i j e)⟩)
  have eq : outside K (B++A) = outside K (A++B) := by
    apply List.filter_congr
    intro i _
    simp [or_comm]
  have mt : m (B++A) = m (A++B) := by unfold m; rw [eq]
  rw [mt] at h₂
  change ((A++B).map (m (A++B))).sum = (A.map (m A)).sum + (B.map (m B)).sum
  rw [List.map_append,List.sum_append,h₁,h₂]
theorem expand_all {G : Nat → List Nat} {K : List Nat} {target : Nat → Nat → Nat}
    {d u : Nat} (host : ∀ i ∈ K, ∀ j < d, target i j = i ∨ target i j ∈ G i)
    (symm : ∀ x y, y ∈ G x → x ∈ G y)
    (hc : ∀ S, Small K S → Connected G S → u * S.length ≤ flow K target d S) :
    ∀ S, Small K S → u * S.length ≤ flow K target d S := by
  suffices H : ∀ n : Nat, ∀ S, S.length ≤ n → Small K S →
      u * S.length ≤ flow K target d S from fun S => H S.length S (Nat.le_refl _)
  intro n
  induction n with
  | zero => intro S h hs; have := hs.2.2.1; omega
  | succ n ih =>
    intro S h hs
    by_cases conn : Connected G S
    · exact hc S hs conn
    obtain ⟨A,B,hp,ha,hb,hno⟩ := disconnected hs.1 conn
    have nd := hp.nodup hs.1
    have sub : A++B ⊆ K := fun _ hi => hs.2.1 (hp.mem_iff.mpr hi)
    have hl := hp.length_eq
    rw [List.length_append] at hl
    have hlen := hs.2.2.2
    have ha' := ih A (by omega) ⟨(List.nodup_append.mp nd).1,
      fun _ hi => sub (List.mem_append_left _ hi),ha,by omega⟩
    have hb' := ih B (by omega) ⟨(List.nodup_append.mp nd).2.1,
      fun _ hi => sub (List.mem_append_right _ hi),hb,by omega⟩
    rw [flow_perm K target d hp,flow_split K target d host symm sub nd hno,hl,Nat.mul_add]
    exact Nat.add_le_add ha' hb'
end CutTail
-- Lazy
namespace Cheeger
open Routes
variable {I : Type} [DecidableEq I]
def lazyP (A : List I) (w : I → I → Rat) (D : Rat) (i j : I) : Rat :=
  (if i = j then 1 else 0) + (w i j - (if i = j then total A (w i) else 0)) / (2 * D)
theorem pointMass {A : List I} (nd : A.Nodup) {i : I} (hi : i ∈ A) (f : I → Rat) :
    total A (fun j => if i = j then f j else 0) = f i := by
  induction A with
  | nil => simp at hi
  | cons x xs ih =>
    obtain ⟨hx,hd'⟩ := List.nodup_cons.mp nd
    rw [total_cons]
    rcases List.mem_cons.mp hi with e | h
    · subst x
      have h0 : total xs (fun j => if i = j then f j else 0) = total xs (fun _ => 0) := by
        apply total_eq
        intro j hj
        have hij : i ≠ j := fun e => hx (e.symm ▸ hj)
        simp [hij]
      rw [h0, const, Rat.mul_zero]
      simp [Rat.add_zero]
    · have hix : i ≠ x := fun e => hx (e ▸ h)
      rw [ih hd' h]
      simp [hix, Rat.zero_add]
variable {A : List I} {w : I → I → Rat} {D : Rat}
theorem lazySymm (symm : ∀ i ∈ A, ∀ j ∈ A, w i j = w j i)
    {i : I} (hi : i ∈ A) {j : I} (hj : j ∈ A) :
    lazyP A w D i j = lazyP A w D j i := by
  by_cases h : i = j
  · rw [h]
  simp [lazyP, h, Ne.symm h, symm i hi j hj]
theorem lazyNonnegative (hD : 0 < D) (hw : ∀ i ∈ A, ∀ j ∈ A, 0 ≤ w i j)
    (deg : ∀ i ∈ A, total A (w i) ≤ D) {i : I} (hi : i ∈ A) {j : I} (hj : j ∈ A) :
    0 ≤ lazyP A w D i j := by
  have hd : 0 < 2*D := Rat.mul_pos (by decide) hD
  have hn := hw i hi j hj
  have h := deg i hi
  apply Rat.le_of_mul_le_mul_right _ hd
  unfold lazyP
  rw [Rat.zero_mul, Rat.add_mul, Rat.div_mul_cancel (Rat.ne_of_gt hd)]
  split <;> grind
theorem lazyNormalized (nd : A.Nodup) {i : I} (hi : i ∈ A) :
    total A (lazyP A w D i) = 1 := by
  unfold lazyP
  simp only [Rat.div_def]
  rw [add, mul, sub, pointMass nd hi (fun _ => 1), pointMass nd hi (fun _ => total A (w i)),
    Rat.sub_self, Rat.zero_mul, Rat.add_zero]
end Cheeger
-- WalkKernel
namespace Routes
variable {V : Type} {A : List V} {P : V → V → Rat} {ρ : Rat}
structure Walk (A : List V) (P : V → V → Rat) (ρ : Rat) : Prop where
  simple : A.Nodup
  nonnegative : ∀ x ∈ A, ∀ y ∈ A, 0 ≤ P x y
  symmetric : ∀ x ∈ A, ∀ y ∈ A, P x y = P y x
  stochastic : ∀ x ∈ A, total A (P x) = 1
  positive : 0 < ρ
  psd : ∀ f : V → Rat, 0 ≤ dot A (fun _ => 1) f (act A P f)
  rayleigh : ∀ f : V → Rat, total A f = 0 →
    dot A (fun _ => 1) f (act A P f) ≤ ρ * dot A (fun _ => 1) f f
def step (A : List V) (P : V → V → Rat) (k : Nat) (f : V → Rat) : V → Rat :=
  match k with
  | 0 => f
  | t+1 => act A P (step A P t f)
theorem step_add (k l : Nat) (f : V → Rat) :
    step A P (k+l) f = step A P l (step A P k f) := by
  induction l with
  | zero => rfl
  | succ l ih => rw [Nat.add_succ, step, ih, ← step]
theorem step_commute (k : Nat) (f : V → Rat) :
    step A P k (act A P f) = act A P (step A P k f) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [step, ih, ← step]
def transition [DecidableEq V] (A : List V) (P : V → V → Rat) (k : Nat) (x y : V) :=
  step A P k (spike y) x
namespace Walk
variable (M : Walk A P ρ)
include M
theorem self_adjoint (f g : V → Rat) :
    dot A (fun _ => 1) f (act A P g) = dot A (fun _ => 1) (act A P f) g := by
  unfold dot act
  simp only [Rat.one_mul, ← scale, ← mul]
  rw [swap A A (fun i j => f i * (P i j * g j))]
  apply total_eq
  intro i hi
  apply total_eq
  intro j hj
  rw [M.symmetric j hj i hi]
  grind
theorem symmetric_step (t : Nat) (f g : V → Rat) :
    dot A (fun _ => 1) f (step A P t g) = dot A (fun _ => 1) (step A P t f) g := by
  induction t generalizing f with
  | zero => rfl
  | succ t ih =>
    rw [step, M.self_adjoint, ih, step_commute, ← step]
theorem invariant (f : V → Rat) : total A (act A P f) = total A f := by
  have h : dot A (fun _ => 1) (fun _ => 1) (act A P f) = dot A (fun _ => 1) (fun _ => 1) f := by
    rw [M.self_adjoint]
    apply dot_congr _ (fun _ _ => rfl)
    intro i hi
    unfold act
    simp only [Rat.mul_one, M.stochastic i hi]
  simpa only [dot, Rat.one_mul] using h
theorem step_invariant (k : Nat) (f : V → Rat) :
    total A (step A P k f) = total A f := by
  induction k with
  | zero => rfl
  | succ k ih => rw [step, M.invariant, ih]
theorem contraction (f : V → Rat) (hf : total A f = 0) :
    dot A (fun _ => 1) (act A P f) (act A P f) ≤ ρ*ρ*dot A (fun _ => 1) f f := by
  have hg : total A (act A P f) = 0 := by rw [M.invariant, hf]
  have h := M.psd (fun i => ρ*f i - act A P f i)
  rw [act_lin, dot_lin_left, dot_lin, dot_lin, M.self_adjoint f (act A P f)] at h
  have h₁ := Rat.mul_le_mul_of_nonneg_left (M.rayleigh f hf) (square ρ)
  have h₂ := M.rayleigh _ hg
  apply Rat.le_of_mul_le_mul_left _ M.positive
  grind
theorem norm_decay (t : Nat) (f : V → Rat) (hf : total A f = 0) :
    dot A (fun _ => 1) (step A P t f) (step A P t f) ≤ ρ^(2*t)*dot A (fun _ => 1) f f := by
  induction t with
  | zero =>
    rw [Nat.mul_zero, Rat.pow_zero, Rat.one_mul, step] <;> exact Rat.le_refl
  | succ t ih =>
    have ht : total A (step A P t f) = 0 := by rw [M.step_invariant, hf]
    rw [step, Nat.mul_succ, Rat.pow_succ, Rat.pow_succ]
    refine Rat.le_trans (M.contraction _ ht)
      (Rat.le_trans (Rat.mul_le_mul_of_nonneg_left ih (square ρ)) ?_)
    grind
theorem even_form (t : Nat) (f : V → Rat) :
    dot A (fun _ => 1) f (step A P (2*t) f) =
    dot A (fun _ => 1) (step A P t f) (step A P t f) := by
  rw [show 2*t = t+t by omega, step_add, M.symmetric_step]
theorem even_psd (t : Nat) (f : V → Rat) :
    0 ≤ dot A (fun _ => 1) f (step A P (2*t) f) := by
  rw [M.even_form]
  unfold dot
  simp only [Rat.one_mul]
  exact nonneg (fun i _ => square _)
variable [DecidableEq V]
theorem transition_nonnegative (t : Nat) (x : V) (hx : x ∈ A) (y : V) :
    0 ≤ transition A P t x y := by
  unfold transition
  induction t generalizing x with
  | zero =>
    rw [step]
    unfold spike
    split <;> first | exact Rat.le_refl | decide
  | succ t ih =>
    rw [step]
    exact nonneg (fun z hz => Rat.mul_nonneg (M.nonnegative x hx z hz) (ih z hz))
theorem transition_symmetric (t : Nat) (x : V) (hx : x ∈ A) (y : V) (hy : y ∈ A) :
    transition A P t x y = transition A P t y x := by
  have h := M.symmetric_step t (spike x) (spike y)
  rw [dot_spike x hx M.simple, dot_comm, dot_spike y hy M.simple,
    Rat.one_mul, Rat.one_mul] at h
  exact h
theorem transition_act (t : Nat) (f : V → Rat) (x : V) (hx : x ∈ A) :
    act A (transition A P t) f x = step A P t f x := by
  induction t generalizing x with
  | zero =>
    unfold act transition
    simp only [step]
    have hx' := eval_spike x hx M.simple f
    refine Eq.trans ?_ hx'
    apply total_eq
    intro y _
    rw [Rat.mul_comm]
    simp [spike, eq_comm]
  | succ t ih =>
    unfold act transition
    simp only [step, act, ← mul]
    rw [swap A A (fun j z => P x z * step A P t (spike j) z * f j)]
    apply total_eq
    intro z hz
    rw [← ih z hz]
    unfold act transition
    rw [← scale]
    apply total_eq
    intro y _
    rw [Rat.mul_assoc]
omit [DecidableEq V] in
theorem propagated {f : V → Rat} {a b : Rat} (t : Nat)
    (h : ∀ x ∈ A, a ≤ f x ∧ f x ≤ b) :
    ∀ x ∈ A, a ≤ step A P t f x ∧ step A P t f x ≤ b := by
  induction t with
  | zero => exact h
  | succ t ih =>
    intro x hx
    rw [step]
    have hc (c : Rat) : total A (fun y => P x y * c) = c := by
      rw [mul, M.stochastic x hx, Rat.one_mul]
    constructor
    · refine Rat.le_trans (b := total A (fun y => P x y * a))
        (by rw [hc] <;> exact Rat.le_refl) ?_
      exact mono (fun y hy => Rat.mul_le_mul_of_nonneg_left (ih y hy).1 (M.nonnegative x hx y hy))
    · refine Rat.le_trans ?_ (b := total A (fun y => P x y * b))
        (by rw [hc] <;> exact Rat.le_refl)
      exact mono (fun y hy => Rat.mul_le_mul_of_nonneg_left (ih y hy).2 (M.nonnegative x hx y hy))
end Walk
end Routes
-- Original
namespace Routes
variable {I V : Type} {A : List I} {X : List V} {P : V → V → Rat} {b p C ρ : Rat}
theorem total_perm {Y : List V} (h : X.Perm Y) (f : V → Rat) :
    total X f = total Y f := by
  induction h with
  | nil => rfl
  | cons x _ ih => rw [total_cons, total_cons, ih]
  | swap x y l => simp only [total_cons]; grind
  | trans _ _ ih₁ ih₂ => rw [ih₁, ih₂]
theorem total_flat (A : List I) (block : I → List V) (f : V → Rat) :
    total (A.flatMap block) f = total A (fun i => total (block i) f) := by
  induction A with
  | nil => rfl
  | cons i is ih => rw [List.flatMap_cons, total_append, ih, total_cons]
structure Terminals (A : List I) (X : List V) (b C : Rat) where
  nonempty : A ≠ []
  block : I → List V
  outside : List V
  label : V → Option I
  cover : X.Perm (A.flatMap block ++ outside)
  inside : ∀ i ∈ A, ∀ x ∈ block i, label x = some i
  off : ∀ x ∈ outside, label x = none
  hb : 0 < b
  hC : 1 ≤ C
  sizes : ∀ i ∈ A, b ≤ (block i).length ∧ ((block i).length : Rat) ≤ C*b
namespace Terminals
variable (R : Terminals A X b C)
def size (i : I) : Rat := (R.block i).length
def lift (f : I → Rat) (x : V) := ((R.label x).map f).getD 0
def weight (K : V → V → Rat) (i j : I) :=
  total (R.block i) (fun x => total (R.block j) (K x))
theorem member {i : I} (hi : i ∈ A) {x : V} (hx : x ∈ R.block i) : x ∈ X :=
  R.cover.mem_iff.mpr (List.mem_append_left _ (List.mem_flatMap.mpr ⟨i,hi,hx⟩))
theorem lift_inside (f : I → Rat) {i : I} (hi : i ∈ A) {x : V}
    (hx : x ∈ R.block i) : R.lift f x = f i := by simp [lift, R.inside i hi x hx]
theorem lift_off (f : I → Rat) {x : V} (hx : x ∈ R.outside) :
    R.lift f x = 0 := by simp [lift, R.off x hx]
theorem split (f : V → Rat) (h : ∀ x ∈ R.outside, f x = 0) :
    total X f = total A (fun i => total (R.block i) f) := by
  have ho : total R.outside f = total R.outside (fun _ => 0) := total_eq h
  rw [total_perm R.cover, total_append, total_flat, ho, const, Rat.mul_zero, Rat.add_zero]
theorem mass (f : I → Rat) :
    total X (R.lift f) = total A (fun i => R.size i * f i) := by
  rw [R.split _ (fun _ hx => R.lift_off f hx)]
  apply total_eq
  intro i hi
  rw [total_eq (f := R.lift f) (g := fun _ => f i)
    (fun _ hx => R.lift_inside f hi hx), const]
  rfl
theorem norm (f : I → Rat) :
    dot X (fun _ => 1) (R.lift f) (R.lift f) = dot A R.size f f := by
  unfold dot
  simp only [Rat.one_mul]
  rw [R.split _ (fun _ hx => by rw [R.lift_off f hx, Rat.zero_mul])]
  apply total_eq
  intro i hi
  rw [total_eq (A := R.block i) (f := fun x => R.lift f x * R.lift f x)
    (g := fun _ => f i * f i) (fun _ hx => by rw [R.lift_inside f hi hx]),
    const, ← Rat.mul_assoc]
  rfl
theorem action (K : V → V → Rat) (f : I → Rat) (x : V) :
    act X K (R.lift f) x =
      total A (fun j => total (R.block j) (K x) * f j) := by
  unfold act
  rw [R.split _ (fun _ hx => by rw [R.lift_off f hx, Rat.mul_zero])]
  apply total_eq
  intro j hj
  rw [← mul]
  apply total_eq
  intro y hy
  rw [R.lift_inside f hj hy]
theorem form (K : V → V → Rat) (f : I → Rat) :
    dot X (fun _ => 1) (R.lift f) (act X K (R.lift f)) =
      total A (fun i => total A (fun j => R.weight K i j * f i * f j)) := by
  unfold dot
  simp only [Rat.one_mul]
  rw [R.split _ (fun _ hx => by rw [R.lift_off f hx, Rat.zero_mul])]
  apply total_eq
  intro i hi
  have h : total (R.block i) (fun x => R.lift f x * act X K (R.lift f) x) =
      total (R.block i) (fun x => total A
        (fun j => total (R.block j) (K x) * f i * f j)) := by
    apply total_eq
    intro x hx
    rw [R.lift_inside f hi hx, R.action, ← scale]
    apply total_eq
    intro j _
    grind
  rw [h, swap (R.block i) A (fun x j => total (R.block j) (K x) * f i * f j)]
  apply total_eq
  intro j _
  rw [mul, mul]
  rfl
theorem weight_symm (K : V → V → Rat)
    (symm : ∀ x ∈ X, ∀ y ∈ X, K x y = K y x)
    (i : I) (hi : i ∈ A) (j : I) (hj : j ∈ A) :
    R.weight K i j = R.weight K j i := by
  unfold weight
  rw [swap (R.block i) (R.block j) K]
  apply total_eq
  intro y hy
  apply total_eq
  intro x hx
  exact symm x (R.member hi hx) y (R.member hj hy)
theorem weight_row (K : V → V → Rat) (i : I) :
    total A (R.weight K i) = total (R.block i) (act X K (R.lift (fun _ => 1))) := by
  unfold weight
  rw [swap A (R.block i) (fun j x => total (R.block j) (K x))]
  apply total_eq
  intro x _
  rw [R.action]
  simp only [Rat.mul_one]
theorem indicator (K : V → V → Rat) (x : V) :
    act X K (R.lift (fun _ => 1)) x = total (A.flatMap R.block) (K x) := by
  rw [R.action, total_flat]
  simp only [Rat.mul_one]
end Terminals
end Routes
namespace Routes.Terminals
variable {I V : Type} [DecidableEq V] {A : List I} {X : List V}
    {P : V → V → Rat} {b p C ρ : Rat} {T : Nat}
    (R : Terminals A X b C)
def Late (P : V → V → Rat) (T : Nat) (p : Rat) : Prop :=
  ∀ x ∈ X, p/2 ≤ total (A.flatMap R.block) (transition X P T x) ∧
    total (A.flatMap R.block) (transition X P T x) ≤ 2*p
theorem doubled (M : Walk X P ρ) (late : R.Late P T p) :
    ∀ x ∈ X, p/2 ≤ act X (transition X P (2*T)) (R.lift (fun _ => 1)) x ∧
      act X (transition X P (2*T)) (R.lift (fun _ => 1)) x ≤ 2*p := by
  intro x hx
  have h₁ : ∀ y ∈ X, p/2 ≤ step X P T (R.lift (fun _ => 1)) y ∧
      step X P T (R.lift (fun _ => 1)) y ≤ 2*p := by
    intro y hy
    rw [← M.transition_act T _ y hy, R.indicator]
    exact late y hy
  rw [M.transition_act _ _ x hx, show 2*T = T+T by omega, step_add]
  exact M.propagated T h₁ x hx
def chain (M : Walk X P ρ) (hp : 0 < p) (late : R.Late P T p) : Blocks A b p C where
  size := R.size
  W := R.weight (transition X P (2*T))
  hb := R.hb
  hp := hp
  hC := R.hC
  sizes := R.sizes
  weight := fun _ hi _ _ => nonneg (fun _ hx =>
    nonneg (fun _ _ => M.transition_nonnegative _ _ (R.member hi hx) _))
  symm := R.weight_symm _ (M.transition_symmetric _)
  lower := by
    intro i hi
    rw [R.weight_row]
    have h : total (R.block i) (fun _ => p/2) ≤
        total (R.block i) (act X (transition X P (2*T)) (R.lift (fun _ => 1))) :=
      mono (fun x hx => (R.doubled M late x (R.member hi hx)).1)
    rw [const] at h
    unfold size
    grind
  upper := by
    intro i hi
    rw [R.weight_row]
    rw [Rat.mul_comm]
    exact bound (fun x hx => (R.doubled M late x (R.member hi hx)).2)
theorem step_form (M : Walk X P ρ) (k : Nat) (f : I → Rat) :
    dot X (fun _ => 1) (R.lift f) (step X P k (R.lift f)) =
      total A (fun i => total A (fun j =>
        R.weight (transition X P k) i j * f i * f j)) := by
  rw [← R.form]
  exact dot_congr (fun _ _ => rfl) (fun x hx => (M.transition_act k _ x hx).symm)
theorem mixing (M : Walk X P ρ) (hp : 0 < p) (late : R.Late P T p)
    (small : 4*ρ^(2*T) ≤ p) :
    (R.chain M hp late).Mixing (ρ^(2*T)) (2*ρ^(2*T)/p) := by
  have pos : ∀ k : Nat, 0 < ρ^k := by
    intro k
    induction k with
    | zero => rw [Rat.pow_zero]; decide
    | succ k ih => rw [Rat.pow_succ]; exact Rat.mul_pos ih M.positive
  refine ⟨R.nonempty, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Rat.div_def]
    exact Rat.mul_pos (Rat.mul_pos (by decide) (pos _)) (Rat.inv_pos.mpr hp)
  · apply Rat.le_of_mul_le_mul_right _ hp
    rw [Rat.div_mul_cancel (Rat.ne_of_gt hp)]
    grind
  · rw [Rat.mul_comm p, Rat.div_mul_cancel (Rat.ne_of_gt hp)] <;> exact Rat.le_refl
  · intro f
    have h := M.even_psd T (R.lift f)
    rw [R.step_form M] at h
    exact h
  · intro f hf
    have hl : total X (R.lift f) = 0 := by rw [R.mass]; exact hf
    have h := M.norm_decay T _ hl
    rw [← M.even_form, R.step_form M, R.norm] at h
    exact h
end Routes.Terminals
-- AllCuts
namespace CutTail
open FourEvents CycleEvents ConnectedCuts Routes
variable {α : Type} {b p C τ δ : Rat} {K S U : List Nat}
def reorder (B : Blocks K b p C) {L : List Nat} (h : K.Perm L) : Blocks L b p C where
  size := B.size
  W := B.W
  hb := B.hb
  hp := B.hp
  hC := B.hC
  sizes := fun i hi => B.sizes i (h.mem_iff.mpr hi)
  weight := fun i hi j hj => B.weight i (h.mem_iff.mpr hi) j (h.mem_iff.mpr hj)
  symm := fun i hi j hj => B.symm i (h.mem_iff.mpr hi) j (h.mem_iff.mpr hj)
  lower := by
    intro i hi
    rw [← total_perm h]
    exact B.lower i (h.mem_iff.mpr hi)
  upper := by
    intro i hi
    rw [← total_perm h]
    exact B.upper i (h.mem_iff.mpr hi)
theorem reorder_Q (B : Blocks K b p C) {L : List Nat} (h : K.Perm L) :
    (reorder B h).Q = B.Q := by
  funext i j
  change B.W i j / total L (B.W i) = B.W i j / total K (B.W i)
  rw [total_perm h]
theorem reorder_mixing {B : Blocks K b p C} (M : B.Mixing τ δ) {L : List Nat} (h : K.Perm L) :
    (reorder B h).Mixing τ δ := by
  have eq : ∀ f : Nat → Rat,
      total L (fun i => total L (fun j => (reorder B h).W i j * f i * f j)) =
        total K (fun i => total K (fun j => B.W i j * f i * f j)) := by
    intro f
    rw [← total_perm h]
    apply total_eq
    intro i _
    exact total_perm h.symm _
  refine ⟨?_,M.positive,M.small,M.compare,?_,?_⟩
  · intro he
    exact M.nonempty (List.perm_nil.mp (he ▸ h))
  · intro f
    rw [eq]
    exact M.psd f
  · intro f hf
    rw [eq, dot, ← total_perm h]
    rw [← total_perm h] at hf
    exact M.upper f hf
def options : List Nat → List (List Nat)
  | [] => [[]]
  | i :: I => options I ++ (options I).map (i :: ·)
theorem filter_option (K : List Nat) (p : Nat → Bool) : K.filter p ∈ options K := by
  induction K with
  | nil => simp [options]
  | cons i I ih =>
    by_cases h : p i = true
    · rw [List.filter_cons, if_pos h, options]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨_,ih,rfl⟩)
    · simp [options, h, ih]
theorem all_option (K S : List Nat) (hn : K.Nodup) (hs : Small K S) :
    ∃ T ∈ options K, S.Perm T := by
  refine ⟨_, filter_option K (fun i => decide (i ∈ S)),?_⟩
  apply (List.perm_ext_iff_of_nodup hs.1 (hn.sublist List.filter_sublist)).mpr
  intro i
  simp only [List.mem_filter,decide_eq_true_eq]
  exact ⟨fun hi => ⟨hs.2.1 hi,hi⟩,fun h => h.2⟩
theorem connected_perm (G : Nat → List Nat) (h : S.Perm U) (hc : Connected G S) :
    Connected G U := by
  intro i hi
  refine ⟨hi,?_⟩
  intro T ht hiT hne
  obtain ⟨x,hx,hxt⟩ := hne
  obtain ⟨a,ha,y,hy,hyT,he⟩ := (hc i (h.mem_iff.mpr hi)).2 T
    (fun _ hj => h.mem_iff.mpr (ht hj)) hiT ⟨x,h.mem_iff.mpr hx,hxt⟩
  exact ⟨a,ha,y,h.mem_iff.mp hy,hyT,he⟩
theorem collect {W : List (Draw α)} (G : Nat → List Nat) (K : List Nat) (u : Nat)
    (prop : List Nat → Draw α → Prop)
    (mk : ∀ S, Small K S → Connected G S → ∃ e : Event W,
      e.src = S ∧ e.p ≤ ((8:Rat)/9)^(u*S.length) ∧ ∀ w, e.bad w = false → prop S w)
    (inv : ∀ S U : List Nat, S.Perm U → ∀ w, prop U w → prop S w) (L : List (List Nat)) :
    ∃ F : List (Event W), (F.map fun e => asSet e.src).Nodup ∧
      (∀ e ∈ F, Connected G e.src ∧ e.p ≤ ((8:Rat)/9)^(u*e.src.length) ∧
        ∀ w, e.bad w = false → prop e.src w) ∧
      ∀ w, Avoids F w → ∀ S ∈ L, Small K S → Connected G S → prop S w := by
  induction L with
  | nil => exact ⟨[], by simp,by simp,by simp⟩
  | cons S L ih =>
    obtain ⟨F,hn,hf,hc⟩ := ih
    by_cases ok : Small K S ∧ Connected G S
    · obtain ⟨e,es,ep,he⟩ := mk S ok.1 ok.2
      by_cases here : asSet S ∈ F.map (fun e => asSet e.src)
      · obtain ⟨f,hf',h⟩ := List.mem_map.mp here
        refine ⟨F,hn,hf,?_⟩
        intro w hw T ht ht' ct
        rcases List.mem_cons.mp ht with eq|hT
        · subst T
          have perm : S.Perm f.src := by
            apply (List.perm_ext_iff_of_nodup ok.1.1 f.nodup).mpr
            intro i
            exact Iff.of_eq (congrFun h.symm i)
          exact inv _ _ perm w ((hf f hf').2.2 w (hw f hf'))
        · exact hc w hw T hT ht' ct
      · refine ⟨e::F,by simpa only [List.map_cons,List.nodup_cons,es] using And.intro here hn,?_,?_⟩
        · intro f h
          rcases List.mem_cons.mp h with eq|h
          · subst f; rw [es]; exact ⟨ok.2,ep,he⟩
          · exact hf f h
        intro w hw T ht ht' ct
        rcases List.mem_cons.mp ht with eq|hT
        · subst T; exact he w (hw e (by simp))
        · exact hc w (fun f h => hw f (.tail _ h)) T hT ht' ct
    · refine ⟨F,hn,hf,?_⟩
      intro w hw T ht ht' ct
      rcases List.mem_cons.mp ht with eq|hT
      · subst T; exact (ok ⟨ht',ct⟩).elim
      · exact hc w hw T hT ht' ct
end CutTail
namespace CutTail
open FourEvents CycleEvents ConnectedCuts Routes
variable {α : Type} {b p C τ δ : Rat} {K : List Nat} {B : Blocks K b p C}
def ends (terminal : α → Nat) (w : Draw α) (i j : Nat) : Nat := terminal (w i j)
theorem cut_family (terminal : α → Nat) (samples : Nat → List α) (x₀ : α)
    (hQ : Marginals terminal samples B.Q) (M : B.Mixing τ δ)
    (hn : K.Nodup) (G : Nat → List Nat) (symm : ∀ i j, j ∈ G i → i ∈ G j)
    (H : Nat) (deg : ∀ i, (G i).length ≤ H)
    (d u : Nat) (hu : 0 < u) (hd : ((2*u:Nat):Rat) ≤ 1/(4*(4*C)^2) * d)
    (small : theta u ≤ 1/32) (ratio : theta u * (H:Rat)^2 ≤ 1/2) :
    ∃ F : List (Event (space x₀ samples d K)), Fits F ∧
      ∀ w, Avoids F w →
        (∀ i ∈ K, ∀ j < d, ends terminal w i j = i ∨ ends terminal w i j ∈ G i) →
        ∀ S, Small K S → u * S.length ≤ flow K (ends terminal w) d S := by
  let prop := fun (S : List Nat) (w : Draw α) =>
    u * S.length ≤ flow K (ends terminal w) d S
  have mk : ∀ S, Small K S → Connected G S →
      ∃ e : Event (space x₀ samples d K), e.src = S ∧ e.p ≤ ((8:Rat)/9)^(u*S.length) ∧
        ∀ w, e.bad w = false → prop S w := by
    intro S hs _
    have perm := split K S hn hs.1 hs.2.1
    have hlen : S.length ≤ (outside K S).length := by
      have hh := perm.length_eq
      rw [List.length_append] at hh
      have := hs.2.2.2
      omega
    have hQ' : Marginals terminal samples (reorder B perm).Q := by rw [reorder_Q]; exact hQ
    refine ⟨cutEvent terminal samples x₀ hQ' (reorder_mixing M perm) perm (perm.nodup hn)
      hs.2.2.1 hlen d u hu hd,rfl,Rat.le_refl,?_⟩
    intro w hw
    change decide (flow K (ends terminal w) d S ≤ u * S.length) = false at hw
    exact Nat.le_of_lt (Nat.lt_of_not_ge (of_decide_eq_false hw))
  have inv : ∀ S U : List Nat, S.Perm U → ∀ w, prop U w → prop S w := by
    intro S U h w
    unfold prop
    rw [flow_perm K _ d h,h.length_eq]
    exact id
  obtain ⟨F,hf,hc,ha⟩ := collect G K u prop mk inv (options K)
  refine ⟨F,cuts_fit G symm H deg u F hf (fun e he => (hc e he).1)
    (fun e he => (hc e he).2.1) small ratio,?_⟩
  intro w hw host
  apply expand_all host symm
  intro S hs conn
  obtain ⟨T,ht,hp⟩ := all_option K S hn hs
  have ht' : Small K T := by
    refine ⟨hp.nodup hs.1,fun _ h => hs.2.1 (hp.mem_iff.mpr h),?_⟩
    rw [← hp.length_eq]
    exact hs.2.2
  exact inv S T hp w (ha w hw T ht ht' (connected_perm G hp conn))
end CutTail
-- Lifting
namespace Lifting
variable {X Y : Type}
theorem addColumn (R : X → Y → Bool) (L : List X) (y : Y) (K : List Y) :
    (L.map (fun x => (y :: K).countP (R x))).sum =
    (L.map (fun x => K.countP (R x))).sum + L.countP (fun x => R x y) := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.map_cons, List.sum_cons, List.countP_cons] at *
    omega
theorem charging (R : X → Y → Bool) (L : List X) (K : List Y) (k : Nat)
    (has : ∀ x ∈ L, ∃ y ∈ K, R x y = true)
    (cap : ∀ y ∈ K, L.countP (fun x => R x y) ≤ k) :
    L.length ≤ k * K.length := by
  have lower : L.length ≤ (L.map (fun x => K.countP (R x))).sum := by
    clear cap
    induction L with
    | nil => simp
    | cons x L ih =>
      have pos : 0 < K.countP (R x) := List.countP_pos_iff.mpr (has x (by simp))
      have tail := ih (fun u hu => has u (by simp [hu]))
      rw [List.length_cons, List.map_cons, List.sum_cons]
      omega
  apply Nat.le_trans lower
  clear has lower
  induction K with
  | nil =>
    clear cap
    induction L with
    | nil => simp
    | cons x L ih => simpa using ih
  | cons y K ih =>
    have head := cap y (by simp)
    have tail := ih (fun z hz => cap z (by simp [hz]))
    rw [addColumn, List.length_cons, Nat.mul_succ]
    exact Nat.add_le_add tail head
theorem countOne (L : List X) (p : X → Bool) (hn : L.Nodup)
    (uniq : ∀ x ∈ L, ∀ y ∈ L, p x = true → p y = true → x = y) :
    L.countP p ≤ 1 := by
  induction L with
  | nil => simp
  | cons x L ih =>
    obtain ⟨out, nd⟩ := List.nodup_cons.mp hn
    by_cases hx : p x = true
    · have z : L.countP p = 0 := by
        apply List.countP_eq_zero.mpr
        intro y hy hpy
        have eq := uniq x (by simp) y (by simp [hy]) hx hpy
        exact out (eq.symm ▸ hy)
      simp [hx, z]
    · simp only [List.countP_cons, hx]
      exact ih nd (fun a ha b hb => uniq a (by simp [ha]) b (by simp [hb]))
theorem injectiveCharge (R : X → Y → Bool) (L : List X) (K : List Y)
    (hn : L.Nodup) (has : ∀ x ∈ L, ∃ y ∈ K, R x y = true)
    (unique : ∀ y ∈ K, ∀ x ∈ L, ∀ x' ∈ L, R x y = true → R x' y = true → x = x') :
    L.length ≤ K.length := by
  simpa using charging R L K 1 has (fun y hy => countOne L _ hn (unique y hy))
theorem countSub (p q : X → Bool) (L : List X) :
    (L.filter p).countP q ≤ L.countP q := by
  induction L with
  | nil => simp
  | cons x L ih =>
    cases hx : p x <;> simp [hx, List.countP_cons] <;> omega
theorem splitLength (L : List X) (p : X → Bool) :
    L.length = (L.filter p).length + (L.filter (fun x => !(p x))).length := by
  induction L with
  | nil => simp
  | cons x L ih =>
    cases hx : p x <;> simp only [List.filter_cons, hx, Bool.not_true,
      Bool.not_false, Bool.false_eq_true, if_false, if_true, List.length_cons] <;> omega
def full (B : X → Nat) (q : X) := B q == 0
def mixed (A B : X → Nat) (q : X) := (0 < A q) && (0 < B q)
theorem volume (Q : List X) (A B : X → Nat) (M : Nat)
    (size : ∀ q ∈ Q, A q + B q ≤ M) :
    (Q.map A).sum ≤ M * ((Q.filter (full B)).length + (Q.filter (mixed A B)).length) := by
  induction Q with
  | nil => simp
  | cons x Q ih =>
    have head := size x (by simp)
    have tail := ih (fun q hq => size q (by simp [hq]))
    rw [List.map_cons, List.sum_cons, List.filter_cons, List.filter_cons]
    by_cases h : B x = 0
    · have h1 : full B x = true := by simp [full, h]
      have h2 : mixed A B x ≠ true := by simp [mixed, h]
      rw [if_pos h1, if_neg h2, List.length_cons, Nat.succ_add, Nat.mul_succ]
      omega
    · have h1 : full B x ≠ true := by simp [full, h]
      rw [if_neg h1]
      by_cases k : A x = 0
      · have h2 : mixed A B x ≠ true := by simp [mixed, k]
        rw [if_neg h2, k, Nat.zero_add]
        exact tail
      · have h2 : mixed A B x = true := by simp [mixed]; omega
        rw [if_pos h2, List.length_cons, Nat.add_succ, Nat.mul_succ]
        omega
theorem algebra (a b M d s p z f u t : Nat)
    (countA : s ≤ M * (f + p)) (countB : s ≤ M * (u + p))
    (boundP : p ≤ z) (boundT : t ≤ z + d*p)
    (expands : a * min f u ≤ b * t) :
    a * s ≤ M * (b * (1+d) + a) * z := by
  have small : s ≤ M * (min f u + p) := by
    by_cases h : f ≤ u
    · rwa [Nat.min_eq_left h]
    · rwa [Nat.min_eq_right (by omega : u ≤ f)]
  have tt : t ≤ (1 + d)*z := by
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.le_trans boundT (Nat.add_le_add_left (Nat.mul_le_mul_left d boundP) _)
  have step : a * (min f u + p) ≤ (b * (1 + d) + a) * z := by
    rw [Nat.mul_add, Nat.add_mul, Nat.mul_assoc b]
    exact Nat.add_le_add (Nat.le_trans expands (Nat.mul_le_mul_left b tt)) (Nat.mul_le_mul_left a boundP)
  have h := Nat.mul_le_mul_left a small
  rw [← Nat.mul_assoc, Nat.mul_comm a M, Nat.mul_assoc] at h
  rw [Nat.mul_assoc M]
  exact Nat.le_trans h (Nat.mul_le_mul_left M step)
variable {Edge Arc : Type}
theorem complementVolume (Q : List X) (A B : X → Nat) (M : Nat)
    (size : ∀ q ∈ Q, A q + B q ≤ M) :
    (Q.map B).sum ≤ M * (Q.filter (fun q => !(full B q))).length := by
  induction Q with
  | nil => simp
  | cons x Q ih =>
    have head := size x (by simp)
    have tail := ih (fun q hq => size q (by simp [hq]))
    rw [List.map_cons, List.sum_cons, List.filter_cons]
    by_cases h : B x = 0
    · simpa [full, h] using tail
    · have ne : (!full B x) = true := by simp [full, h]
      rw [if_pos ne, List.length_cons, Nat.mul_succ]
      omega
theorem liftCut [DecidableEq X] [DecidableEq Edge]
    (Q : List X) (A B : X → Nat) (Z : List Edge) (T : List Arc)
    (dest : Arc → X) (rep : Arc → Edge) (owner : Edge → X)
    (a b M d : Nat)
    (qnd : Q.Nodup) (tnd : T.Nodup)
    (size : ∀ q ∈ Q, A q + B q ≤ M)
    (internal : ∀ q ∈ Q, 0 < A q → 0 < B q → ∃ e ∈ Z, owner e = q)
    (destination : ∀ i ∈ T, dest i ∈ Q ∧ 0 < B (dest i))
    (representative : ∀ i ∈ T, A (dest i) = 0 → rep i ∈ Z)
    (unique : ∀ i ∈ T, ∀ j ∈ T, rep i = rep j → i = j)
    (degree : ∀ q ∈ Q, T.countP (fun i => dest i == q) ≤ d)
    (expand : a * min (Q.filter (full B)).length
            (Q.filter (fun q => !(full B q))).length ≤ b * T.length) :
    a * min (Q.map A).sum (Q.map B).sum ≤ M * (b * (1+d) + a) * Z.length := by
  let P := Q.filter (mixed A B)
  have pz : P.length ≤ Z.length := by
    apply injectiveCharge (fun q e => owner e == q) P Z (qnd.sublist List.filter_sublist)
    · intro q hq
      obtain ⟨hq', split⟩ := List.mem_filter.mp hq
      simp [mixed] at split
      obtain ⟨e, he, heq⟩ := internal q hq' split.1 split.2
      exact ⟨e, he, beq_iff_eq.mpr heq⟩
    · intro e _ x _ y _ hex hey
      exact (beq_iff_eq.mp hex).symm.trans (beq_iff_eq.mp hey)
  let empty := fun i => A (dest i) == 0
  let X0 := T.filter empty
  let X1 := T.filter (fun i => !(empty i))
  have bound0 : X0.length ≤ Z.length := by
    apply injectiveCharge (fun i e => rep i == e) X0 Z (tnd.sublist List.filter_sublist)
    · intro i hi
      obtain ⟨hit, hzero⟩ := List.mem_filter.mp hi
      exact ⟨rep i, representative i hit (beq_iff_eq.mp hzero), by simp⟩
    · intro e _ i hi j hj hie hje
      exact unique i (List.mem_filter.mp hi).1 j (List.mem_filter.mp hj).1
        ((beq_iff_eq.mp hie).trans (beq_iff_eq.mp hje).symm)
  have bound1 : X1.length ≤ d * P.length := by
    apply charging (fun i q => dest i == q) X1 P d
    · intro i hi
      obtain ⟨hit, nz⟩ := List.mem_filter.mp hi
      obtain ⟨hq, hpos⟩ := destination i hit
      refine ⟨dest i, List.mem_filter.mpr ⟨hq, ?_⟩, by simp⟩
      simp [empty] at nz
      simp [mixed, hpos]
      omega
    · intro q hq
      exact Nat.le_trans (countSub _ _ _) (degree q (List.mem_filter.mp hq).1)
  have tz : T.length ≤ Z.length + d * P.length := by
    rw [splitLength T empty]
    exact Nat.add_le_add bound0 bound1
  refine algebra a b M d _ _ _ _ _ _ ?_ ?_ pz tz expand
  · exact Nat.le_trans (Nat.min_le_left _ _) (volume Q A B M size)
  · apply Nat.le_trans (Nat.min_le_right _ _)
    apply Nat.le_trans (complementVolume Q A B M size)
    exact Nat.mul_le_mul_left M (Nat.le_add_right _ _)
end Lifting
namespace Lifting
variable {V Edge X : Type}
inductive Within (src dst : Edge → V) (fiber : V → X) (E : List Edge) (q : X) :
    V → V → Prop where
  | refl (v : V) : Within src dst fiber E q v v
  | step {u v w : V} {e : Edge} (he : e ∈ E)
      (left : fiber (src e) = q) (right : fiber (dst e) = q)
      (ends : (src e = u ∧ dst e = v) ∨ (src e = v ∧ dst e = u))
      (tail : Within src dst fiber E q v w) : Within src dst fiber E q u w
def boundary (src dst : Edge → V) (side : V → Bool) (e : Edge) :=
  side (src e) != side (dst e)
theorem connectedCrossing {src dst : Edge → V} {fiber : V → X} {E : List Edge}
    {q : X} {u v : V} (side : V → Bool) (path : Within src dst fiber E q u v)
    (diff : side u ≠ side v) :
    ∃ e ∈ E.filter (boundary src dst side), fiber (src e) = q := by
  induction path with
  | refl => exact False.elim (diff rfl)
  | @step x y z e he l _ ends _ ih =>
    by_cases h : side x = side y
    · exact ih (fun bad => diff (h.trans bad))
    · refine ⟨e, List.mem_filter.mpr ⟨he, ?_⟩, l⟩
      rcases ends with ⟨i,j⟩ | ⟨i,j⟩
      · simp [boundary, i, j, h]
      · simp [boundary, i, j, Ne.symm h]
def coarseCut (src dst : Edge → V) (fiber : V → X) (link : Edge → Bool)
    (label : X → Bool) (e : Edge) :=
  link e && (label (fiber (src e)) != label (fiber (dst e)))
def outsideEnd (src dst : Edge → V) (fiber : V → X) (label : X → Bool) (e : Edge) :=
  if label (fiber (src e)) then fiber (dst e) else fiber (src e)
def incident [DecidableEq V] (src dst : Edge → V) (e : Edge) (v : V) :=
  src e == v || dst e == v
theorem volumes (side : V → Bool) (L : List V) :
    L.countP side + L.countP (fun v => !(side v)) = L.length := by
  rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
  exact (splitLength L side).symm
theorem fullSide (side : V → Bool) (L : List V) (v : V) (hv : v ∈ L)
    (zero : L.countP (fun x => !(side x)) = 0) : side v = true := by
  have h := List.countP_eq_zero.mp zero v hv
  simpa using h
theorem emptySide (side : V → Bool) (L : List V) (v : V) (hv : v ∈ L)
    (zero : L.countP side = 0) : side v = false := by
  have h := List.countP_eq_zero.mp zero v hv
  simpa using h
theorem liftGraph [DecidableEq V] [DecidableEq X] [DecidableEq Edge]
    (Q : List X) (verts : X → List V) (fiber : V → X)
    (E : List Edge) (src dst : Edge → V) (link : Edge → Bool)
    (a b M Δ : Nat)
    (qnd : Q.Nodup) (endd : E.Nodup)
    (covers : ∀ v, fiber v ∈ Q ∧ v ∈ verts (fiber v))
    (size : ∀ q ∈ Q, (verts q).length ≤ M)
    (conn : ∀ q ∈ Q, ∀ u ∈ verts q, ∀ v ∈ verts q, Within src dst fiber E q u v)
    (degree : ∀ v, E.countP (fun e => incident src dst e v) ≤ Δ)
    (expand : ∀ label : X → Bool,
      a * min (Q.filter label).length (Q.filter (fun q => !(label q))).length ≤
        b * (E.filter (coarseCut src dst fiber link label)).length)
    (side : V → Bool) :
    a * min (Q.map (fun q => (verts q).countP side)).sum
            (Q.map (fun q => (verts q).countP (fun v => !(side v)))).sum ≤
      M * (b * (1 + Δ * M) + a) * (E.filter (boundary src dst side)).length := by
  let A := fun q => (verts q).countP side
  let B := fun q => (verts q).countP (fun v => !(side v))
  let label := full B
  let T := E.filter (coarseCut src dst fiber link label)
  let dest := outsideEnd src dst fiber label
  have tnd : T.Nodup := endd.sublist List.filter_sublist
  have ends (e : Edge) (he : e ∈ T) :
      (label (fiber (src e)) = true ∧ label (fiber (dst e)) = false ∧ dest e = fiber (dst e)) ∨
      (label (fiber (dst e)) = true ∧ label (fiber (src e)) = false ∧ dest e = fiber (src e)) := by
    have h := (List.mem_filter.mp he).2
    cases x : label (fiber (src e)) <;> cases y : label (fiber (dst e)) <;>
      simp [coarseCut, dest, outsideEnd, x, y] at h ⊢
  apply liftCut Q A B (E.filter (boundary src dst side)) T dest id (fun e => fiber (src e))
    a b M (Δ * M) qnd tnd _ _ _ _ _ _ (expand label)
  · intro q hq
    change (verts q).countP side + (verts q).countP (fun v => !(side v)) ≤ M
    rw [volumes]
    exact size q hq
  · intro q hq ha hb
    obtain ⟨u, hu, su⟩ := List.countP_pos_iff.mp ha
    obtain ⟨v, hv, sv⟩ := List.countP_pos_iff.mp hb
    have diff : side u ≠ side v := by
      simp at sv
      simp [su, sv]
    exact connectedCrossing side (conn q hq u hu v hv) diff
  · intro e he
    rcases ends e he with ⟨_, h, eq⟩ | ⟨_, h, eq⟩
    · rw [eq]
      refine ⟨(covers (dst e)).1, ?_⟩
      simp [label, full] at h
      omega
    · rw [eq]
      refine ⟨(covers (src e)).1, ?_⟩
      simp [label, full] at h
      omega
  · intro e he zero
    refine List.mem_filter.mpr ⟨(List.mem_filter.mp he).1, ?_⟩
    rcases ends e he with ⟨h, _, eq⟩ | ⟨h, _, eq⟩
    · rw [eq] at zero
      have x := fullSide side _ _ (covers (src e)).2 (beq_iff_eq.mp h)
      have y := emptySide side _ _ (covers (dst e)).2 zero
      simp [boundary, x, y]
    · rw [eq] at zero
      have x := fullSide side _ _ (covers (dst e)).2 (beq_iff_eq.mp h)
      have y := emptySide side _ _ (covers (src e)).2 zero
      simp [boundary, x, y]
  · exact fun _ _ _ _ h => h
  · intro q hq
    rw [List.countP_eq_length_filter]
    apply Nat.le_trans _ (Nat.mul_le_mul_left Δ (size q hq))
    apply charging (incident src dst)
    · intro e he
      obtain ⟨het, eq⟩ := List.mem_filter.mp he
      have eq' : dest e = q := beq_iff_eq.mp eq
      rcases ends e het with ⟨_, _, hd⟩ | ⟨_, _, hd⟩
      · rw [← eq', hd]
        exact ⟨dst e, (covers (dst e)).2, by simp [incident]⟩
      · rw [← eq', hd]
        exact ⟨src e, (covers (src e)).2, by simp [incident]⟩
    · intro v _
      exact Nat.le_trans (countSub _ _ _) (Nat.le_trans (countSub _ _ _) (degree v))
end Lifting
namespace Lifting
variable {V X Edge : Type}
inductive Walk (src dst : Edge → V) : V → V → List Edge → Prop where
  | nil (u : V) : Walk src dst u u []
  | cons {u v w : V} {e : Edge} {P : List Edge}
      (step : (src e = u ∧ dst e = v) ∨ (src e = v ∧ dst e = u))
      (tail : Walk src dst v w P) : Walk src dst u w (e :: P)
variable {src dst : Edge → V} {u v : V} {L E : List Edge}
variable {fiber : V → X} {link : Edge → Bool}
theorem projectWalk (path : Walk src dst u v L) (sub : L ⊆ E)
    (localEdge : ∀ e ∈ E, link e = false → fiber (src e) = fiber (dst e)) :
    Walk (fun e => fiber (src e)) (fun e => fiber (dst e)) (fiber u) (fiber v)
      (L.filter link) := by
  induction path with
  | nil => exact Walk.nil _
  | @cons x y z e P step _ ih =>
    have he := sub (by simp : e ∈ e :: P)
    have rest := ih (fun e h => sub (by simp [h]))
    cases h : link e
    · have eq := localEdge e he h
      have xy : fiber x = fiber y := by
        rcases step with ⟨l,r⟩ | ⟨l,r⟩
        · simpa [l,r] using eq
        · simpa [l,r] using eq.symm
      simpa [h, xy] using rest
    · rw [List.filter_cons, if_pos h]
      apply Walk.cons _ rest
      rcases step with ⟨l,r⟩ | ⟨l,r⟩
      · exact Or.inl ⟨congrArg fiber l, congrArg fiber r⟩
      · exact Or.inr ⟨congrArg fiber l, congrArg fiber r⟩
theorem oneFiber (path : Walk src dst u v L) (sub : L ⊆ E)
    (localEdge : ∀ e ∈ E, link e = false → fiber (src e) = fiber (dst e))
    (none : L.filter link = []) :
    ∀ e ∈ L, fiber (src e) = fiber u ∧ fiber (dst e) = fiber u := by
  induction path with
  | nil => simp
  | @cons x y z e P step _ ih =>
    have he := sub (by simp : e ∈ e :: P)
    have h : link e = false := by
      cases h : link e <;> simp_all
    have eq := localEdge e he h
    have xy : fiber x = fiber y := by
      rcases step with ⟨l,r⟩ | ⟨l,r⟩
      · simpa [l,r] using eq
      · simpa [l,r] using eq.symm
    have rest := ih (fun e h => sub (by simp [h])) (by simpa [h] using none)
    intro f hf
    rcases List.mem_cons.mp hf with same | hm
    · subst f
      rcases step with ⟨l,r⟩ | ⟨l,r⟩ <;> simp [l,r,xy]
    · rw [xy]
      exact rest f hm
def GirthAtLeast (src dst : Edge → V) (E : List Edge) (g : Nat) : Prop :=
  ∀ u L, Walk src dst u u L → L ⊆ E → L.Nodup → L ≠ [] → g ≤ L.length
theorem liftGirth (src dst : Edge → V) (E : List Edge)
    (fiber : V → X) (link : Edge → Bool) (g : Nat)
    (localEdge : ∀ e ∈ E, link e = false → fiber (src e) = fiber (dst e))
    (forest : ∀ q u L, Walk src dst u u L → L ⊆ E → L.Nodup →
      (∀ e ∈ L, fiber (src e) = q ∧ fiber (dst e) = q) → L = [])
    (coarse : GirthAtLeast (fun e => fiber (src e)) (fun e => fiber (dst e))
      (E.filter link) g) : GirthAtLeast src dst E g := by
  intro u L path sub nd ne
  have projected := projectWalk path sub localEdge
  have nonempty : L.filter link ≠ [] :=
    fun h => ne (forest (fiber u) u L path sub nd (oneFiber path sub localEdge h))
  have inside : L.filter link ⊆ E.filter link := by
    intro e he
    obtain ⟨a,b⟩ := List.mem_filter.mp he
    exact List.mem_filter.mpr ⟨sub a,b⟩
  exact Nat.le_trans (coarse _ _ projected inside (nd.sublist List.filter_sublist) nonempty)
    (List.length_filter_le _ _)
end Lifting
namespace Lifting
variable {V X Edge : Type}
theorem liftExpansionAndGirth [DecidableEq V] [DecidableEq X] [DecidableEq Edge]
    (Q : List X) (verts : X → List V) (fiber : V → X)
    (E : List Edge) (src dst : Edge → V) (link : Edge → Bool)
    (a b M Δ g : Nat)
    (qnd : Q.Nodup) (endd : E.Nodup)
    (covers : ∀ v, fiber v ∈ Q ∧ v ∈ verts (fiber v))
    (size : ∀ q ∈ Q, (verts q).length ≤ M)
    (conn : ∀ q ∈ Q, ∀ u ∈ verts q, ∀ v ∈ verts q, Within src dst fiber E q u v)
    (degree : ∀ v, E.countP (fun e => incident src dst e v) ≤ Δ)
    (expand : ∀ label : X → Bool,
      a * min (Q.filter label).length (Q.filter (fun q => !(label q))).length ≤
        b * (E.filter (coarseCut src dst fiber link label)).length)
    (localEdge : ∀ e ∈ E, link e = false → fiber (src e) = fiber (dst e))
    (forest : ∀ q u L, Walk src dst u u L → L ⊆ E → L.Nodup →
      (∀ e ∈ L, fiber (src e) = q ∧ fiber (dst e) = q) → L = [])
    (coarse : GirthAtLeast (fun e => fiber (src e)) (fun e => fiber (dst e))
      (E.filter link) g) :
    GirthAtLeast src dst E g ∧
    ∀ side : V → Bool,
      a * min ((Q.flatMap verts).countP side)
              ((Q.flatMap verts).countP (fun v => !(side v))) ≤
        M * (b * (1 + Δ * M) + a) * (E.filter (boundary src dst side)).length := by
  refine ⟨liftGirth src dst E fiber link g localEdge forest coarse, ?_⟩
  intro side
  rw [List.countP_flatMap, List.countP_flatMap]
  exact liftGraph Q verts fiber E src dst link a b M Δ qnd endd covers size conn degree expand side
end Lifting
-- CrossLinks
namespace CycleEvents
open CutTail (ends flow outside outside_mem Small)
open Lifting (Walk GirthAtLeast coarseCut)
open CycleBound (Trace)
variable {V α : Type}
def crossEdge (f : V → Nat) (e : V × V) := decide (f e.1 ≠ f e.2)
structure CrossLinks (K : List Nat) (X : List V) (E : V → V → Prop)
    (f : V → Nat) (u g : Nat) (R : List (V × V)) : Prop where
  nodup : R.Nodup
  inside : ∀ e ∈ R, e.1 ∈ X ∧ e.2 ∈ X ∧ E e.1 e.2
  cross : ∀ e ∈ R, f e.1 ≠ f e.2
  reverse : ∀ e ∈ R, (e.2,e.1) ∉ R
  expand : ∀ L : List (V × V), ∀ label : Nat → Bool,
    u * min (K.filter label).length (K.filter (fun q => !(label q))).length ≤
      1 * ((L ++ R).filter (coarseCut Prod.fst Prod.snd f (crossEdge f) label)).length
  girth : ∀ L : List (V × V), (∀ e ∈ L, f e.1 = f e.2) →
    GirthAtLeast (fun e => f e.1) (fun e => f e.2)
      ((L ++ R).filter (crossEdge f)) (g+1)
def slotList (S : List Nat) (d : Nat) : List Slot :=
  S.flatMap fun i => (List.range d).map (fun j => (i,j))
theorem slot_mem {S : List Nat} {d : Nat} {s : Slot} :
    s ∈ slotList S d ↔ s.1 ∈ S ∧ s.2 < d := by
  rcases s with ⟨a,b⟩
  simp [slotList]
theorem slot_nodup {S : List Nat} (hn : S.Nodup) (d : Nat) : (slotList S d).Nodup := by
  induction S with
  | nil => simp [slotList]
  | cons i S ih =>
    obtain ⟨hne,hnd⟩ := List.nodup_cons.mp hn
    rw [slotList, List.flatMap_cons, List.nodup_append]
    refine ⟨?_,ih hnd,?_⟩
    · apply List.Pairwise.map _ _ List.nodup_range
      exact fun a b hab he => hab (congrArg Prod.snd he)
    · intro a ha b hb he
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
      subst b
      exact hne (slot_mem.mp hb).1
def exits (K : List Nat) (target : Nat → Nat → Nat) (S : List Nat) (s : Slot) :=
  decide (target s.1 s.2 ∈ outside K S)
theorem count_exit (K : List Nat) (target : Nat → Nat → Nat) (d : Nat) (S : List Nat) :
    flow K target d S = ((slotList S d).filter (exits K target S)).length := by
  rw [← List.countP_eq_length_filter, slotList, List.countP_flatMap]
  unfold flow
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  rw [Function.comp_apply, List.countP_map]
  generalize List.range d = L
  induction L with
  | nil => rfl
  | cons j L ih =>
    simp only [List.map_cons, List.sum_cons, List.countP_cons, ih, Function.comp_apply, exits,
      decide_eq_true_eq]
    split <;> omega
variable {K : List Nat} {d g u : Nat} {terminal : α → Nat} {w : Draw α}
variable {X : List V} {E : V → V → Prop} {f : V → Nat}
theorem slot_unique (hclose : ∀ i ∈ K, ∀ j < d, ends terminal w i j ∈ K)
    (h₂ : ¬hasTrail K d 2 terminal w)
    {s t : Slot} (hs : s ∈ slotList K d) (ht : t ∈ slotList K d)
    (he : joins (readArc terminal w t) s.1 (ends terminal w s.1 s.2)) : s = t := by
  obtain ⟨hi,hj⟩ := slot_mem.mp hs
  by_cases eq : s = t
  · exact eq
  · exact (h₂ ((parallel_iff K d terminal w).mpr
      ⟨_,hi,_,hclose _ hi _ hj,s,t,eq,hj,(slot_mem.mp ht).2,Or.inl ⟨rfl,rfl⟩,he⟩)).elim
def represents (X : List V) (E : V → V → Prop) (f : V → Nat)
    (target : Nat → Nat → Nat) (s : Slot) (e : V × V) :=
  e.1 ∈ X ∧ e.2 ∈ X ∧ E e.1 e.2 ∧ f e.1 = s.1 ∧ f e.2 = target s.1 s.2
theorem choose_reps (hn : K.Nodup)
    (hclose : ∀ i ∈ K, ∀ j < d, ends terminal w i j ∈ K)
    (h₂ : ¬hasTrail K d 2 terminal w)
    (hrep : ∀ i ∈ K, ∀ j < d, ∃ x ∈ X, ∃ y ∈ X, E x y ∧ f x = i ∧ f y = ends terminal w i j) :
    ∃ (R : List (V × V)) (key : V × V → Slot),
      R.Nodup ∧ R.map key = slotList K d ∧
      ∀ e ∈ R, represents X E f (ends terminal w) (key e) e := by
  classical
  let S := slotList K d
  have hc (s : {s // s ∈ S}) : ∃ e, represents X E f (ends terminal w) s.val e := by
    obtain ⟨hi,hj⟩ := slot_mem.mp s.property
    obtain ⟨x,hx,y,hy,her,he₁,he₂⟩ := hrep _ hi _ hj
    exact ⟨(x,y),hx,hy,her,he₁,he₂⟩
  let pick := fun s => (hc s).choose
  have hp (s) : represents X E f (ends terminal w) s.val (pick s) := (hc s).choose_spec
  have inj (s t : {s // s ∈ S}) (he : pick s = pick t) : s.val = t.val := by
    apply slot_unique hclose h₂ s.property t.property
    have hs := hp s
    have ht := hp t
    rw [he] at hs
    exact Or.inl ⟨ht.2.2.2.1.symm.trans hs.2.2.2.1, ht.2.2.2.2.symm.trans hs.2.2.2.2⟩
  let key := fun e => if h : ∃ s, pick s = e then h.choose.val else (0,0)
  have hk (s) : key (pick s) = s.val := by
    change (if h : ∃ t, pick t = pick s then h.choose.val else (0,0)) = _
    split
    · rename_i h; exact inj _ _ h.choose_spec
    · rename_i h; exact (h ⟨s,rfl⟩).elim
  have hmap : (S.attach.map pick).map key = S := by
    rw [List.map_map]
    have ha : key ∘ pick = fun s => s.val := funext hk
    rw [ha]
    exact (List.attach_map_val (l:=S) (f:=id)).trans (List.map_id _)
  refine ⟨S.attach.map pick,key,?_,hmap,?_⟩
  · have hh : ((S.attach.map pick).map key).Nodup := by rw [hmap]; exact slot_nodup hn d
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map] at hh
    exact List.Pairwise.imp (fun h e => h (congrArg key e)) hh
  · intro e he
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp he
    rw [hk]
    exact hp s
theorem map_nd_on {A B : Type} {s : List A} (f : A → B) (h : s.Nodup)
    (inj : ∀ x ∈ s, ∀ y ∈ s, f x = f y → x = y) : (s.map f).Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
  exact List.Pairwise.imp_of_mem (fun {x y} hx hy hne he => hne (inj x hx y hy he)) h
theorem map_inj_on {A B : Type} {s : List A} {f : A → B} (h : (s.map f).Nodup) :
    ∀ x ∈ s, ∀ y ∈ s, f x = f y → x = y := by
  induction s with
  | nil => simp
  | cons a s ih =>
    rw [List.map_cons, List.nodup_cons] at h
    intro x hx y hy he
    rcases List.mem_cons.mp hx with rfl | hx₂ <;> rcases List.mem_cons.mp hy with rfl | hy₂
    · rfl
    · exact (h.1 (List.mem_map.mpr ⟨_,hy₂,he.symm⟩)).elim
    · exact (h.1 (List.mem_map.mpr ⟨_,hx₂,he⟩)).elim
    · exact ih h.2 x hx₂ y hy₂ he
variable {R : List (V × V)} {key : V × V → Slot}
theorem coarse_girth
    (hn : K.Nodup)
    (hclose : ∀ i ∈ K, ∀ j < d, ends terminal w i j ∈ K)
    (hcy : ∀ k, 1 ≤ k → k ≤ g → ¬hasTrail K d k terminal w)
    (hk : R.map key = slotList K d)
    (hr : ∀ e ∈ R, represents X E f (ends terminal w) (key e) e) :
    GirthAtLeast (fun e => f e.1) (fun e => f e.2) R (g+1) := by
  have endsIn (e : V × V) (he : e ∈ R) :
      f e.1 ∈ K ∧ f e.2 ∈ K ∧ (key e).2 < d := by
    obtain ⟨hi,hj⟩ := slot_mem.mp (show key e ∈ slotList K d from
      hk ▸ List.mem_map.mpr ⟨e,he,rfl⟩)
    obtain ⟨_,_,_,hx,hy⟩ := hr e he
    rw [hx,hy]
    exact ⟨hi,hclose _ hi _ hj,hj⟩
  have steps (i j : Nat) (P : List (V × V))
      (walk : Walk (fun e => f e.1) (fun e => f e.2) i j P) (hs : P ⊆ R) :
      (P ≠ [] → i ∈ K) ∧ Trace K d P.length i j ((P.map key).map (readArc terminal w)) := by
    induction walk with
    | nil => exact ⟨by simp, .nil _⟩
    | @cons i j t e P step tail ih =>
      have he := hs (List.mem_cons_self ..)
      obtain ⟨hsrc,hdst,hslt⟩ := endsIn e he
      obtain ⟨_,_,_,hx,hy⟩ := hr e he
      obtain ⟨_,hp⟩ := ih (fun _ h => hs (.tail _ h))
      rw [List.map_cons, List.map_cons, List.length_cons]
      rcases step with ⟨hi,hj⟩ | ⟨hj,hi⟩
      · exact ⟨fun _ => hi ▸ hsrc,
          .cons (hj ▸ hdst) hslt (.inl ⟨hx.symm.trans hi,hy.symm.trans hj⟩) hp⟩
      · exact ⟨fun _ => hi ▸ hdst,
          .cons (hj ▸ hsrc) hslt (.inr ⟨hx.symm.trans hj,hy.symm.trans hi⟩) hp⟩
  intro i P walk hs hnd hne
  have hm : (R.map key).Nodup := by rw [hk]; exact slot_nodup hn d
  have nodup : (P.map key).Nodup :=
    map_nd_on key hnd (fun a ha b hb => map_inj_on hm a (hs ha) b (hs hb))
  obtain ⟨hi,htrace⟩ := steps i i P walk hs
  have hp := List.length_pos_iff.mpr hne
  have hno : ¬P.length ≤ g := fun h => hcy _ hp h ⟨_,nodup,i,hi hne,htrace⟩
  omega
theorem flow_to_link (L : List (V × V)) (label : Nat → Bool)
    (hk : R.map key = slotList K d)
    (hr : ∀ e ∈ R, represents X E f (ends terminal w) (key e) e) (hn : K.Nodup)
    (p : Nat → Bool) (hside : ∀ i j, p i = true → p j = false → label i ≠ label j) :
    flow K (ends terminal w) d (K.filter p) ≤
      ((L ++ R).filter (coarseCut Prod.fst Prod.snd f (crossEdge f) label)).length := by
  rw [count_exit]
  apply Lifting.injectiveCharge (fun s e => key e == s)
  · exact (slot_nodup (hn.sublist List.filter_sublist) d).sublist List.filter_sublist
  · intro s hs
    obtain ⟨hin,hout⟩ := List.mem_filter.mp hs
    obtain ⟨hi,hj⟩ := slot_mem.mp hin
    obtain ⟨hi',hpi⟩ := List.mem_filter.mp hi
    have hm : s ∈ R.map key := by rw [hk]; exact slot_mem.mpr ⟨hi',hj⟩
    obtain ⟨e,he,hke⟩ := List.mem_map.mp hm
    have hex : ends terminal w s.1 s.2 ∈ outside K (K.filter p) := of_decide_eq_true hout
    obtain ⟨hy,hout'⟩ := outside_mem.mp hex
    have hpj : p (ends terminal w s.1 s.2) = false :=
      Bool.eq_false_iff.mpr fun h => hout' (List.mem_filter.mpr ⟨hy,h⟩)
    obtain ⟨_,_,_,hx,hd⟩ := hr e he
    have hdif : label (f e.1) ≠ label (f e.2) := by
      rw [hx,hd,hke]
      exact hside _ _ hpi hpj
    have hn' : f e.1 ≠ f e.2 := fun h => hdif (congrArg label h)
    refine ⟨e,List.mem_filter.mpr ⟨List.mem_append_right _ he,?_⟩,beq_iff_eq.mpr hke⟩
    simp [coarseCut,crossEdge,hn',hdif]
  · intro e _ x _ y _ hx hy
    exact (beq_iff_eq.mp hx).symm.trans (beq_iff_eq.mp hy)
theorem coarse_expand (hn : K.Nodup)
    (hflow : ∀ S, Small K S → u * S.length ≤ flow K (ends terminal w) d S)
    (hk : R.map key = slotList K d)
    (hr : ∀ e ∈ R, represents X E f (ends terminal w) (key e) e)
    (L : List (V × V)) (label : Nat → Bool) :
    u * min (K.filter label).length (K.filter (fun q => !(label q))).length ≤
      1 * ((L ++ R).filter (coarseCut Prod.fst Prod.snd f (crossEdge f) label)).length := by
  rw [Nat.one_mul]
  have aux (p : Nat → Bool) (hp : 2*(K.filter p).length ≤ K.length)
      (hside : ∀ i j, p i = true → p j = false → label i ≠ label j) :
      u * (K.filter p).length ≤
      ((L ++ R).filter (coarseCut Prod.fst Prod.snd f (crossEdge f) label)).length := by
    by_cases h : 0 < (K.filter p).length
    · exact Nat.le_trans (hflow _ ⟨hn.sublist List.filter_sublist,List.filter_sublist.subset,h,hp⟩)
        (flow_to_link L label hk hr hn p hside)
    · rw [show (K.filter p).length = 0 by omega, Nat.mul_zero]; exact Nat.zero_le _
  have len := Lifting.splitLength K label
  by_cases h : (K.filter label).length ≤ (K.filter (fun q => !(label q))).length
  · rw [Nat.min_eq_left h]
    exact aux label (by omega) (by intro i j hi hj; simp [hi,hj])
  · rw [Nat.min_eq_right (Nat.le_of_not_ge h)]
    exact aux _ (by omega) (by intro i j hi hj; simp at hi hj; simp [hi,hj])
theorem cross_links (K : List Nat) (X : List V) (E : V → V → Prop)
    (f : V → Nat) (d g u : Nat) (terminal : α → Nat) (w : Draw α)
    (hn : K.Nodup) (hg : 2 ≤ g)
    (hclose : ∀ i ∈ K, ∀ j < d, ends terminal w i j ∈ K)
    (hcy : ∀ k, 1 ≤ k → k ≤ g → ¬hasTrail K d k terminal w)
    (hflow : ∀ S, Small K S → u * S.length ≤ flow K (ends terminal w) d S)
    (hrep : ∀ i ∈ K, ∀ j < d, ∃ x ∈ X, ∃ y ∈ X,
      E x y ∧ f x = i ∧ f y = ends terminal w i j) :
    ∃ R : List (V × V), CrossLinks K X E f u g R := by
  have h₁ := hcy 1 (by decide) (by omega)
  have h₂ := hcy 2 (by decide) hg
  obtain ⟨R,key,hnd,hk,hr⟩ := choose_reps hn hclose h₂ hrep
  have hslot (e : V × V) (he : e ∈ R) : key e ∈ slotList K d := by
    rw [← hk]
    exact List.mem_map.mpr ⟨_,he,rfl⟩
  have cross (e : V × V) (he : e ∈ R) : f e.1 ≠ f e.2 := by
    obtain ⟨_,_,_,hx,hy⟩ := hr e he
    obtain ⟨hi,hj⟩ := slot_mem.mp (hslot e he)
    intro eq
    exact h₁ ((loop_iff K d terminal w).mpr ⟨_,hi,_,hj,hy.symm.trans (eq.symm.trans hx)⟩)
  refine ⟨R,hnd,?_,cross,?_,coarse_expand hn hflow hk hr,?_⟩
  · intro e he
    obtain ⟨hx,hy,her,_⟩ := hr e he
    exact ⟨hx,hy,her⟩
  · intro e he rev
    obtain ⟨_,_,_,hx,hy⟩ := hr e he
    obtain ⟨_,_,_,hrx,hry⟩ := hr _ rev
    have hs : key e = key (e.2,e.1) := slot_unique hclose h₂ (hslot _ he) (hslot _ rev)
      (Or.inr ⟨hrx.symm.trans hy,hry.symm.trans hx⟩)
    exact cross e he (hx.trans ((congrArg Prod.fst hs).trans hrx.symm))
  · intro L hl
    have left : L.filter (crossEdge f) = [] :=
      List.filter_eq_nil_iff.mpr (fun e he => by simp [crossEdge,hl e he])
    have right : R.filter (crossEdge f) = R :=
      List.filter_eq_self.mpr (fun e he => decide_eq_true (cross e he))
    rw [List.filter_append,left,right,List.nil_append]
    exact coarse_girth hn hclose hcy hk hr
end CycleEvents
-- Blocks
namespace Blocks
variable {V : Type} {G : V → V → Prop}
inductive Path (G : V → V → Prop) (S : List V) : V → V → Prop where
  | refl {x} (hx : x ∈ S) : Path G S x x
  | edge {x y} (hx : x ∈ S) (hy : y ∈ S) (h : G x y) : Path G S x y
  | symm {x y} (h : Path G S x y) : Path G S y x
  | trans {x y z} (h : Path G S x y) (k : Path G S y z) : Path G S x z
def Connected (G : V → V → Prop) (S : List V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, Path G S x y
def Touch (G : V → V → Prop) (S T : List V) : Prop :=
  ∃ x ∈ S, ∃ y ∈ T, G x y
theorem Path.enlarge {S U : List V} {x y : V} (sub : S ⊆ U)
    (h : Path G S x y) : Path G U x y := by
  induction h with
  | refl hx => exact .refl (sub hx)
  | edge hx hy h => exact .edge (sub hx) (sub hy) h
  | symm _ ih => exact .symm ih
  | trans _ _ p q => exact .trans p q
theorem Connected.join {S T : List V} (s : Connected G S)
    (t : Connected G T) (adj : Touch G S T) : Connected G (S ++ T) := by
  obtain ⟨x, hx, y, hy, edge⟩ := adj
  have left : S ⊆ S ++ T := fun _ h => List.mem_append.mpr (.inl h)
  have right : T ⊆ S ++ T := fun _ h => List.mem_append.mpr (.inr h)
  have toAll (z : V) (hz : z ∈ S ++ T) : Path G (S ++ T) x z := by
    rcases List.mem_append.mp hz with a | b
    · exact (s x hx z a).enlarge left
    · exact .trans (.edge (left hx) (right hy) edge) ((t y hy z b).enlarge right)
  exact fun a ha b hb => .trans (.symm (toAll a ha)) (toAll b hb)
inductive Rooted (G : V → V → Prop) (D : Nat) : V → Nat → List V → Prop where
  | tip (x : V) : Rooted G D x 0 [x]
  | graft {x y : V} {k j : Nat} {S T : List V}
      (left : Rooted G D x k S) (right : Rooted G D y j T)
      (limit : k + 1 ≤ D) (edge : G x y) : Rooted G D x (k+1) (S ++ T)
variable {D b k : Nat} {S : List V} {r : V}
theorem Rooted.bound (tree : Rooted G D r k S) : k ≤ D := by
  cases tree with
  | tip => exact Nat.zero_le _
  | graft _ _ limit _ => exact limit
def Good (G : V → V → Prop) (D b : Nat) (U : List V) : Prop :=
  Connected G U ∧ b ≤ U.length ∧ U.length ≤ 1 + D * (b-1)
def Front (G : V → V → Prop) (R : List V) (P : List (List V)) : Prop :=
  ∀ A L, P = A :: L → Touch G R A
theorem regroup (R W : List V) (P Q : List (List V)) :
    ((R ++ W) ++ (P ++ Q).flatten).Perm
       ((R ++ P.flatten) ++ (W ++ Q.flatten)) := by
  have sw : (W ++ P.flatten).Perm (P.flatten ++ W) := List.perm_append_comm
  have h := (sw.append_right Q.flatten).append_left R
  simpa only [List.flatten_append, List.append_assoc] using h
theorem frontJoin {R W : List V} {P Q : List (List V)}
    (a : Front G R P) (b' : Front G W Q) : Front G (R ++ W) (P ++ Q) := by
  intro A L eq
  cases P with
  | nil =>
    obtain ⟨x, hx, y, hy, adj⟩ := b' A L (by simpa using eq)
    exact ⟨x, List.mem_append.mpr (.inr hx), y, hy, adj⟩
  | cons B M =>
    have h : B = A := (List.cons.inj eq).1
    subst B
    obtain ⟨x, hx, y, hy, adj⟩ := a A M rfl
    exact ⟨x, List.mem_append.mpr (.inl hx), y, hy, adj⟩
theorem prune (hb : 0 < b) (tree : Rooted G D r k S) :
    ∃ R : List V, ∃ P : List (List V),
      (R ++ P.flatten).Perm S ∧ r ∈ R ∧ Connected G R ∧
      R.length ≤ 1 + k * (b-1) ∧
      (∀ A ∈ P, Good G D b A) ∧ Front G R P := by
  induction tree with
  | tip x =>
    refine ⟨[x], [], by simp, by simp, ?_, by simp, by simp, ?_⟩
    · intro a ha c hc
      simp at ha hc
      subst a c
      exact .refl (by simp)
    · intro A L eq
      contradiction
  | @graft x y i j U T left right limit edge ihU ihT =>
    obtain ⟨R,P,permP,hx,connR,szR,goodP,frontP⟩ := ihU
    obtain ⟨W,Q,permQ,hy,connW,szW,goodQ,frontQ⟩ := ihT
    have adj : Touch G R W := ⟨x,hx,y,hy,edge⟩
    have allGood : ∀ A ∈ P ++ Q, Good G D b A := by
      intro A hA
      rcases List.mem_append.mp hA with h | h
      · exact goodP _ h
      · exact goodQ _ h
    have reord := (regroup R W P Q).trans (permP.append permQ)
    by_cases large : b ≤ W.length
    · have up : W.length ≤ 1 + D * (b-1) :=
        Nat.le_trans szW (Nat.add_le_add_left (Nat.mul_le_mul_right _ right.bound) _)
      refine ⟨R, W :: (P ++ Q), ?_, hx, connR, ?_, ?_, ?_⟩
      · simpa only [List.flatten_cons, List.append_assoc] using reord
      · rw [Nat.succ_mul]
        omega
      · intro A hA
        rcases List.mem_cons.mp hA with h | h
        · subst A
          exact ⟨connW, large, up⟩
        · exact allGood _ h
      · intro A L eq
        exact (List.cons.inj eq).1 ▸ adj
    · refine ⟨R ++ W, P ++ Q, reord, List.mem_append.mpr (.inl hx),
        connR.join connW adj, ?_, allGood, frontJoin frontP frontQ⟩
      rw [List.length_append, Nat.succ_mul]
      omega
theorem partitionSharp (hb : 0 < b) (tree : Rooted G D r k S)
    (many : b ≤ S.length) (nd : S.Nodup) :
    ∃ P : List (List V), P.flatten.Perm S ∧ P.flatten.Nodup ∧
      ∀ A ∈ P, Connected G A ∧ b ≤ A.length ∧ A.length ≤ 1 + (D+1) * (b-1) := by
  obtain ⟨R,P,perm,hx,conn,sz,ok,front⟩ := prune hb tree
  have extend : ∀ A ∈ P, Connected G A ∧ b ≤ A.length ∧
      A.length ≤ 1 + (D+1)*(b-1) := by
    intro A ha
    obtain ⟨c,lo,up⟩ := ok A ha
    refine ⟨c,lo,?_⟩
    rw [Nat.succ_mul]
    omega
  by_cases large : b ≤ R.length
  · have per : (R :: P).flatten.Perm S := perm
    refine ⟨R :: P, per, per.symm.nodup nd, ?_⟩
    intro A ha
    rcases List.mem_cons.mp ha with h | h
    · subst A
      exact ⟨conn, large, Nat.le_trans sz (Nat.add_le_add_left
        (Nat.mul_le_mul_right _ (Nat.le_succ_of_le tree.bound)) _)⟩
    · exact extend _ h
  · cases P with
    | nil =>
      have eq := perm.length_eq
      simp at eq
      omega
    | cons A L =>
      have per : ((R ++ A) :: L).flatten.Perm S := by
        simpa only [List.flatten_cons, List.append_assoc] using perm
      refine ⟨(R ++ A) :: L, per, per.symm.nodup nd, ?_⟩
      intro B hB
      rcases List.mem_cons.mp hB with h | h
      · subst B
        obtain ⟨ca,lo,up⟩ := ok A (by simp)
        refine ⟨conn.join ca (front A L rfl), ?_, ?_⟩
        · rw [List.length_append]
          omega
        · rw [List.length_append, Nat.succ_mul]
          omega
      · exact extend _ (List.mem_cons.mpr (.inr h))
theorem partition (hb : 0 < b) (tree : Rooted G D r k S)
    (many : b ≤ S.length) (nd : S.Nodup) :
    ∃ P : List (List V), P.flatten.Perm S ∧ P.flatten.Nodup ∧
      ∀ A ∈ P, Connected G A ∧ b ≤ A.length ∧ A.length ≤ (D+1) * b := by
  obtain ⟨P, per, nodup, ok⟩ := partitionSharp hb tree many nd
  refine ⟨P, per, nodup, ?_⟩
  intro A ha
  obtain ⟨conn,low,up⟩ := ok A ha
  refine ⟨conn,low,?_⟩
  have eq : (D+1)*b = (D+1)*(b-1) + (D+1) := by
    rw [← Nat.mul_succ, show (b-1).succ = b by omega]
  omega
end Blocks
namespace Blocks
variable {V : Type} {G : V → V → Prop}
variable {D b k : Nat} {S E : List V} {r : V}
def DegreeBound (G : V → V → Prop) (E : List V) (D : Nat) : Prop :=
  ∀ x ∈ E, ∀ L : List V, L ⊆ E → L.Nodup → (∀ y ∈ L, G x y) → L.length ≤ D
theorem Rooted.rootMem (tr : Rooted G D r k S) : r ∈ S := by
  induction tr with
  | tip => simp
  | graft _ _ _ _ ih _ => exact List.mem_append.mpr (.inl ih)
theorem Rooted.children (tr : Rooted G D r k S) (nd : S.Nodup) :
    ∃ L : List V, L ⊆ S ∧ L.Nodup ∧ (∀ y ∈ L, G r y) ∧ L.length = k := by
  induction tr with
  | tip => exact ⟨[], by simp, by simp, by simp, rfl⟩
  | @graft x y i j U T _ right _ edge ih _ =>
    obtain ⟨hU, _, disjoint⟩ := List.nodup_append.mp nd
    obtain ⟨L, sub, hn, adj, len⟩ := ih hU
    have outside : y ∉ L := fun h => disjoint y (sub h) y right.rootMem rfl
    refine ⟨y :: L, ?_, List.nodup_cons.mpr ⟨outside, hn⟩, ?_, by simp [len]⟩
    · intro z hz
      rcases List.mem_cons.mp hz with eq | h
      · subst z
        exact List.mem_append.mpr (.inr right.rootMem)
      · exact List.mem_append.mpr (.inl (sub h))
    · intro z hz
      rcases List.mem_cons.mp hz with eq | h
      · exact eq.symm ▸ edge
      · exact adj z h
theorem Rooted.extendRoot (tr : Rooted G D r k S) (deg : DegreeBound G E D)
    (nd : S.Nodup) (sub : S ⊆ E) {y : V} (hy : y ∈ E) (new : y ∉ S)
    (edge : G r y) : Rooted G D r (k+1) (S ++ [y]) := by
  obtain ⟨L, inS, hn, adj, len⟩ := tr.children nd
  have out : y ∉ L := fun h => new (inS h)
  have bound : (y :: L).length ≤ D := by
    apply deg r (sub tr.rootMem) (y :: L) _ (List.nodup_cons.mpr ⟨out, hn⟩)
    · intro z hz
      rcases List.mem_cons.mp hz with eq | h
      · exact eq.symm ▸ edge
      · exact adj z h
    · intro z hz
      rcases List.mem_cons.mp hz with eq | h
      · exact eq.symm ▸ hy
      · exact sub (inS h)
  exact .graft tr (.tip y) (by simpa [len] using bound) edge
theorem Rooted.extend (tr : Rooted G D r k S) (deg : DegreeBound G E D)
    (nd : S.Nodup) (sub : S ⊆ E) {y : V} (hy : y ∈ E) (new : y ∉ S)
    {x : V} (hx : x ∈ S) (edge : G x y) :
    ∃ j U, Rooted G D r j U ∧ U.Perm (y :: S) ∧ (x ≠ r → j = k) := by
  classical
  induction tr with
  | tip z =>
    have eq : x = z := by simpa using hx
    subst x
    refine ⟨1, [z] ++ [y], (Rooted.tip z).extendRoot deg nd sub hy new edge, ?_, ?_⟩
    · exact List.perm_append_comm (l₁ := [z]) (l₂ := [y])
    · simp
  | @graft u v i j U T left right limit old ihU ihT =>
    by_cases atRoot : x = u
    · subst x
      refine ⟨_, _, (Rooted.graft left right limit old).extendRoot deg nd sub hy new edge, ?_, ?_⟩
      · exact List.perm_append_comm (l₁ := U ++ T) (l₂ := [y])
      · simp
    · obtain ⟨nu, nt, _⟩ := List.nodup_append.mp nd
      rcases List.mem_append.mp hx with inU | inT
      · obtain ⟨l, W, tree, perm, same⟩ := ihU nu
          (fun _ h => sub (List.mem_append.mpr (.inl h)))
          (fun h => new (List.mem_append.mpr (.inl h))) inU
        have eq := same atRoot
        subst l
        exact ⟨_, _, .graft tree right limit old, perm.append_right T, fun _ => rfl⟩
      · obtain ⟨l, W, tree, perm, _⟩ := ihT nt
          (fun _ h => sub (List.mem_append.mpr (.inr h)))
          (fun h => new (List.mem_append.mpr (.inr h))) inT
        exact ⟨_, _, .graft left tree limit old, (perm.append_left U).trans
          (List.perm_cons_append_cons y (.refl (U ++ T))).symm, fun _ => rfl⟩
theorem Path.closedSide (sym : ∀ x y, G x y → G y x)
    {x y : V} (path : Path G E x y)
    (closed : ∀ u ∈ E, ∀ v ∈ E, u ∈ S → G u v → v ∈ S) :
    x ∈ S ↔ y ∈ S := by
  induction path with
  | refl => exact Iff.rfl
  | @edge u v hu hv edge =>
    exact ⟨fun h => closed u hu v hv h edge, fun h => closed v hv u hu h (sym u v edge)⟩
  | symm _ ih => exact ih.symm
  | trans _ _ p q => exact p.trans q
theorem spanFrom {k : Nat} {S : List V} (sym : ∀ x y, G x y → G y x) (deg : DegreeBound G E D)
    (conn : Connected G E) (nd : E.Nodup) (tr : Rooted G D r k S)
    (U : List V) (perm : (U ++ S).Perm E) : ∃ j W, Rooted G D r j W ∧ W.Perm E := by
  classical
  cases U with
  | nil => exact ⟨k, S, tr, by simpa using perm⟩
  | cons z L =>
    have nd' := perm.symm.nodup nd
    obtain ⟨_, nS, disj⟩ := List.nodup_append.mp nd'
    have sub : S ⊆ E := fun _ h => perm.mem_iff.mp (List.mem_append.mpr (.inr h))
    have zE : z ∈ E := perm.mem_iff.mp (List.mem_append.mpr (.inl (by simp)))
    have out : z ∉ S := fun hz => disj z (by simp) z hz rfl
    have boundary : ∃ x ∈ S, ∃ y ∈ E, y ∉ S ∧ G x y := by
      apply Classical.byContradiction
      intro no
      apply out
      apply ((conn r (sub tr.rootMem) z zE).closedSide sym _).mp tr.rootMem
      intro u hu v hv inside adj
      apply Classical.byContradiction
      intro outside
      exact no ⟨u, inside, v, hv, outside, adj⟩
    obtain ⟨x, hx, y, hy, fresh, edge⟩ := boundary
    have old : y ∈ z :: L := (List.mem_append.mp (perm.mem_iff.mpr hy)).resolve_right fresh
    obtain ⟨i, T, grow, pt, _⟩ := tr.extend deg nS sub hy fresh hx edge
    let W := (z :: L).erase y
    have rearrange : (W ++ T).Perm E := by
      have p : (z :: L).Perm (y :: W) := List.perm_cons_erase old
      have shift : (y :: (W ++ S)).Perm (W ++ y :: S) :=
        List.perm_cons_append_cons y (.refl _)
      exact ((pt.append_left W).trans shift.symm).trans ((p.symm.append_right S).trans perm)
    have small : W.length < (z :: L).length := by
      unfold W
      rw [List.length_erase_of_mem old,List.length_cons]
      omega
    exact spanFrom sym deg conn nd grow W rearrange
termination_by U.length
theorem connectedPartition (sym : ∀ x y, G x y → G y x)
    (deg : DegreeBound G E D) (conn : Connected G E)
    (hb : 0 < b) (many : b ≤ E.length) (nd : E.Nodup) :
    ∃ P : List (List V), P.flatten.Perm E ∧ P.flatten.Nodup ∧
      ∀ A ∈ P, Connected G A ∧ b ≤ A.length ∧ A.length ≤ 1 + (D+1)*(b-1) := by
  cases E with
  | nil => simp at many; omega
  | cons r L =>
    have p : (L ++ [r]).Perm (r :: L) := List.perm_append_comm (l₁ := L) (l₂ := [r])
    obtain ⟨j, W, tree, span⟩ := spanFrom sym deg conn nd (.tip r) L p
    obtain ⟨P, pp, nodup, good⟩ := partitionSharp hb tree (by rwa [span.length_eq]) (span.symm.nodup nd)
    exact ⟨P, pp.trans span, nodup, good⟩
end Blocks
-- Forest
namespace Forest
open Lifting
variable {V : Type} {L H : List (V × V)} {x y z : V}
inductive Reach (L : List (V × V)) : V → V → Prop where
  | refl (x : V) : Reach L x x
  | step {x y z : V} {e : V × V} (he : e ∈ L)
      (ends : (e.1 = x ∧ e.2 = y) ∨ (e.1 = y ∧ e.2 = x))
      (tail : Reach L y z) : Reach L x z
theorem Reach.trans (p : Reach L x y) (q : Reach L y z) : Reach L x z := by
  induction p with
  | refl => exact q
  | step he ends _ ih => exact .step he ends (ih q)
theorem Reach.symm (p : Reach L x y) : Reach L y x := by
  induction p with
  | refl => exact .refl _
  | step he ends _ ih => exact ih.trans (.step he ends.symm (.refl _))
theorem Reach.edge {e : V × V} (he : e ∈ L) : Reach L e.1 e.2 :=
  .step he (.inl ⟨rfl,rfl⟩) (.refl _)
theorem Reach.enlarge (p : Reach L x y) (s : L ⊆ H) : Reach H x y := by
  induction p with
  | refl => exact .refl _
  | step he ends _ ih => exact .step (s he) ends ih
theorem Reach.within {f : V → Nat} {i : Nat}
    (p : Reach L x y) (s : L ⊆ H) (hf : ∀ e ∈ L, f e.1 = f e.2)
    (hx : f x = i) : Within Prod.fst Prod.snd f H i x y := by
  induction p with
  | refl => exact .refl _
  | @step x y z e he ends _ ih =>
    have eq := hf e he
    have hh : f e.1 = i ∧ f e.2 = i ∧ f y = i := by
      rcases ends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> grind
    exact .step (s he) hh.1 hh.2.1 ends (ih hh.2.2)
section Trail
variable {Edge : Type} {a b : Edge → V} {u v : V} {P : List Edge}
theorem stepCross (side : V → Bool) {e : Edge}
    (step : (a e = u ∧ b e = v) ∨ (a e = v ∧ b e = u)) :
    boundary a b side e = true ↔ side u ≠ side v := by
  rcases step with ⟨x, y⟩ | ⟨x, y⟩
  · simp [boundary, x, y]
  · simp [boundary, x, y, ne_comm]
theorem noCrossing (side : V → Bool) (h : Walk a b u v P)
    (no : ∀ e ∈ P, boundary a b side e ≠ true) : side u = side v := by
  induction h with
  | nil => rfl
  | @cons x y z e L step _ ih =>
    have same : side x = side y := by
      apply Classical.byContradiction
      intro hne
      exact no e (by simp) ((stepCross side step).mpr hne)
    exact same.trans (ih (fun f hf => no f (by simp [hf])))
theorem oneCrossing (side : V → Bool) (h : Walk a b u v P)
    (nodup : P.Nodup) (f : Edge) (hf : f ∈ P) (cf : boundary a b side f = true)
    (uniq : ∀ e ∈ P, boundary a b side e = true → e = f) : side u ≠ side v := by
  induction h with
  | nil => simp at hf
  | @cons x y z e L step tail ih =>
    obtain ⟨out, nd⟩ := List.nodup_cons.mp nodup
    rcases List.mem_cons.mp hf with eq | hf'
    · subst f
      have same := noCrossing side tail (by
        intro d hd cross
        have heq := uniq d (by simp [hd]) cross
        exact out (heq ▸ hd))
      exact fun bad => (stepCross side step).mp cf (bad.trans same.symm)
    · have same : side x = side y := by
        apply Classical.byContradiction
        intro bad
        have eq := uniq e (by simp) ((stepCross side step).mpr bad)
        exact out (eq.symm ▸ hf')
      have diff := ih nd hf' (fun d hd => uniq d (by simp [hd]))
      exact fun bad => diff (same.symm.trans bad)
end Trail
def Acyclic (L : List (V × V)) : Prop :=
  ∀ (v : V) (P : List (V × V)), Walk Prod.fst Prod.snd v v P →
    P ⊆ L → P.Nodup → P = []
theorem Acyclic.noReverse (ac : Acyclic L) (e : V × V) (he : e ∈ L) :
    (e.2,e.1) ∉ L := by
  intro rev
  by_cases eq : e.1 = e.2
  · have w : Walk Prod.fst Prod.snd e.1 e.1 [e] :=
      .cons (.inl ⟨rfl,eq.symm⟩) (.nil _)
    exact List.cons_ne_nil _ _ (ac _ _ w (by simp [he]) (by simp))
  · have w : Walk Prod.fst Prod.snd e.1 e.1 [e,(e.2,e.1)] :=
      .cons (.inl ⟨rfl,rfl⟩) (.cons (.inl ⟨rfl,rfl⟩) (.nil _))
    have neq : e ≠ (e.2,e.1) := fun h => eq (congrArg Prod.fst h)
    exact List.cons_ne_nil _ _ (ac _ _ w (by simp [he,rev]) (by simp [neq]))
theorem Acyclic.insert {e : V × V} (ac : Acyclic L)
    (dis : ¬Reach L e.1 e.2) : Acyclic (e :: L) := by
  classical
  intro u P walk sub nd
  by_cases he : e ∈ P
  · let side := fun v => decide (Reach L e.1 v)
    have cr : boundary Prod.fst Prod.snd side e = true := by
      simp [boundary, side, Reach.refl, dis]
    exfalso
    apply oneCrossing side walk nd e he cr _ rfl
    intro d hd cd
    rcases List.mem_cons.mp (sub hd) with eq | old
    · exact eq
    · have edge := Reach.edge old
      have iff : Reach L e.1 d.1 ↔ Reach L e.1 d.2 :=
        ⟨fun p => p.trans edge, fun p => p.trans edge.symm⟩
      simp [boundary,side,iff] at cd
  · apply ac u P walk _ nd
    intro d hd
    exact (List.mem_cons.mp (sub hd)).resolve_left (fun eq => he (eq ▸ hd))
theorem greedy (U : List (V × V)) :
    ∃ L, L ⊆ U ∧ L.Nodup ∧ Acyclic L ∧ ∀ e ∈ U, Reach L e.1 e.2 := by
  induction U with
  | nil =>
    refine ⟨[], List.Subset.refl _, by simp, ?_, by simp⟩
    intro u P w sub nd
    simpa using sub
  | cons e U ih =>
    obtain ⟨L,sub,nd,ac,span⟩ := ih
    by_cases h : Reach L e.1 e.2
    · refine ⟨L, fun d hd => List.mem_cons_of_mem _ (sub hd), nd, ac, ?_⟩
      intro d hd
      rcases List.mem_cons.mp hd with rfl | old
      · exact h
      · exact span d old
    · have out : e ∉ L := fun he => h (Reach.edge he)
      refine ⟨e::L, List.cons_subset_cons _ sub, List.nodup_cons.mpr ⟨out,nd⟩,
        ac.insert h, ?_⟩
      intro d hd
      rcases List.mem_cons.mp hd with rfl | old
      · exact Reach.edge (List.mem_cons_self ..)
      · exact (span d old).enlarge (fun _ h => List.mem_cons_of_mem _ h)
theorem select (X : List V) (E : V → V → Prop) (K : List Nat) (f : V → Nat)
    (conn : ∀ i ∈ K, Blocks.Connected E (X.filter (fun v => f v == i))) :
    ∃ L : List (V × V), L.Nodup ∧ Acyclic L ∧
      (∀ e ∈ L, e.1 ∈ X ∧ e.2 ∈ X ∧ E e.1 e.2) ∧
      (∀ e ∈ L, f e.1 = f e.2) ∧
      ∀ i ∈ K, ∀ x ∈ X.filter (fun v => f v == i),
        ∀ y ∈ X.filter (fun v => f v == i), Reach L x y := by
  classical
  let U := (X.flatMap fun a => X.map (Prod.mk a)).filter
    (fun d => decide (E d.1 d.2 ∧ f d.1 = f d.2))
  have mem (d : V × V) :
      d ∈ U ↔ (d.1 ∈ X ∧ d.2 ∈ X ∧ E d.1 d.2) ∧ f d.1 = f d.2 := by
    obtain ⟨a,b⟩ := d
    simp [U, List.mem_flatMap, List.mem_map, and_assoc]
  obtain ⟨L,sub,nd,ac,span⟩ := greedy U
  refine ⟨L, nd, ac, fun d hd => ((mem d).mp (sub hd)).1,
    fun d hd => ((mem d).mp (sub hd)).2, ?_⟩
  intro i hi x hx y hy
  have path := conn i hi x hx y hy
  clear hx hy
  induction path with
  | refl => exact .refl _
  | @edge x y hx hy he =>
    obtain ⟨a,u⟩ := List.mem_filter.mp hx
    obtain ⟨b,v⟩ := List.mem_filter.mp hy
    exact span (x,y) ((mem _).mpr ⟨⟨a,b,he⟩,(beq_iff_eq.mp u).trans (beq_iff_eq.mp v).symm⟩)
  | symm _ ih => exact ih.symm
  | trans _ _ p q => exact p.trans q
theorem extend (X : List V) (E : V → V → Prop) (K : List Nat) (f : V → Nat)
    (conn : ∀ i ∈ K, Blocks.Connected E (X.filter (fun v => f v == i)))
    (R : List (V × V)) (nd : R.Nodup)
    (inside : ∀ e ∈ R, e.1 ∈ X ∧ e.2 ∈ X ∧ E e.1 e.2)
    (cross : ∀ e ∈ R, f e.1 ≠ f e.2)
    (rev : ∀ e ∈ R, (e.2,e.1) ∉ R) :
    ∃ L : List (V × V), (L ++ R).Nodup ∧
      (∀ e ∈ L ++ R, e.1 ∈ X ∧ e.2 ∈ X ∧ E e.1 e.2) ∧
      (∀ e ∈ L ++ R, (e.2,e.1) ∉ L ++ R) ∧
      (∀ e ∈ L, f e.1 = f e.2) ∧
      (∀ q ∈ K, ∀ u ∈ X.filter (fun v => f v == q),
        ∀ v ∈ X.filter (fun v => f v == q),
          Within Prod.fst Prod.snd f (L ++ R) q u v) ∧
      (∀ q u P, Walk Prod.fst Prod.snd u u P → P ⊆ L ++ R → P.Nodup →
        (∀ e ∈ P, f e.1 = q ∧ f e.2 = q) → P = []) := by
  obtain ⟨L, ln, ac, valid, same, span⟩ := select X E K f conn
  refine ⟨L, ?_, ?_, ?_, same, ?_, ?_⟩
  · rw [List.nodup_append]
    exact ⟨ln,nd,fun x hx y hy eq => cross y hy (eq ▸ same x hx)⟩
  · intro e he
    exact (List.mem_append.mp he).elim (valid e) (inside e)
  · intro e he hr
    rcases List.mem_append.mp he with hl | ht <;>
      rcases List.mem_append.mp hr with hrl | hrt
    · exact ac.noReverse e hl hrl
    · exact cross _ hrt (same e hl).symm
    · exact cross _ ht (same _ hrl).symm
    · exact rev _ ht hrt
  · intro q hq u hu v hv
    exact (span q hq u hu v hv).within (fun _ h => List.mem_append.mpr (.inl h))
      same (beq_iff_eq.mp (List.mem_filter.mp hu).2)
  · intro q u P w sub np localEdges
    apply ac u P w _ np
    intro e he
    obtain ⟨a,b⟩ := localEdges e he
    exact (List.mem_append.mp (sub he)).resolve_right (fun h => cross e h (a.trans b.symm))
end Forest
-- Fine
namespace Forest
open Lifting
variable {V : Type}
theorem perm (X : List V) (K : List Nat) (f : V → Nat) (nd : X.Nodup)
    (kn : K.Nodup) (cover : ∀ v ∈ X, f v ∈ K) :
    (K.flatMap (fun i => X.filter (fun v => f v == i))).Perm X := by
  have clean : (K.flatMap (fun i => X.filter (fun v => f v == i))).Nodup := by
    clear cover
    induction K with
    | nil => simp
    | cons i K ih =>
      obtain ⟨out, rest⟩ := List.nodup_cons.mp kn
      rw [List.flatMap_cons,List.nodup_append]
      refine ⟨nd.sublist List.filter_sublist, ih rest, ?_⟩
      intro u hu v hv eq
      subst v
      obtain ⟨j,hj,h⟩ := List.mem_flatMap.mp hv
      have a := beq_iff_eq.mp (List.mem_filter.mp hu).2
      have b := beq_iff_eq.mp (List.mem_filter.mp h).2
      exact out ((b.symm.trans a) ▸ hj)
  rw [List.perm_ext_iff_of_nodup clean nd]
  intro v
  constructor
  · intro hv
    obtain ⟨_,_,h⟩ := List.mem_flatMap.mp hv
    exact (List.mem_filter.mp h).1
  · intro hv
    exact List.mem_flatMap.mpr ⟨f v,cover v hv,List.mem_filter.mpr ⟨hv,by simp⟩⟩
theorem degree [DecidableEq V] (X : List V) (E : V → V → Prop)
    (sym : ∀ x y, E x y → E y x) (D : Nat) (deg : Blocks.DegreeBound E X D)
    (L : List (V × V)) (nd : L.Nodup)
    (inside : ∀ e ∈ L, e.1 ∈ X ∧ e.2 ∈ X ∧ E e.1 e.2)
    (rev : ∀ e ∈ L, (e.2,e.1) ∉ L) :
    ∀ v, L.countP (fun e => incident Prod.fst Prod.snd e v) ≤ D := by
  intro v
  let T := L.filter (fun e => incident Prod.fst Prod.snd e v)
  let nbr := fun e : V × V => if e.1 = v then e.2 else e.1
  have facts (e : V × V) (he : e ∈ T) :
      v ∈ X ∧ nbr e ∈ X ∧ E v (nbr e) ∧
      (e = (v,nbr e) ∨ e = (nbr e,v)) := by
    obtain ⟨x,y⟩ := e
    obtain ⟨hl,hi⟩ := List.mem_filter.mp he
    obtain ⟨hx,hy,hxy⟩ := inside _ hl
    simp [incident] at hi
    by_cases eq : x = v
    · subst x
      simpa [nbr] using (show v ∈ X ∧ y ∈ X ∧ E v y from ⟨hx,hy,hxy⟩)
    · have h := hi.resolve_left eq
      subst y
      simpa [nbr,eq] using (show v ∈ X ∧ x ∈ X ∧ E v x from ⟨hy,hx,sym _ _ hxy⟩)
  rw [List.countP_eq_length_filter]
  change T.length ≤ D
  by_cases hv : v ∈ X
  · rw [← List.length_map (f := nbr)]
    apply deg v hv
    · intro u hu
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hu
      exact (facts _ he).2.1
    · have tn : T.Nodup := nd.sublist List.filter_sublist
      rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
      apply List.Pairwise.imp_of_mem _ (List.nodup_iff_pairwise_ne.mp tn)
      intro e d he hd ne eq
      have outside := rev e (List.mem_filter.mp he).1
      have mem := (List.mem_filter.mp hd).1
      have a := (facts _ he).2.2.2
      have b := (facts _ hd).2.2.2
      rcases a with a|a <;> rcases b with b|b
      · exact ne (by rw [a,b,eq])
      · exact outside (by rw [a,eq]; rw [b] at mem; exact mem)
      · exact outside (by rw [a,eq]; rw [b] at mem; exact mem)
      · exact ne (by rw [a,b,eq])
    · intro u hu
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hu
      exact (facts _ he).2.2.1
  · have empty : T = [] := List.eq_nil_iff_forall_not_mem.mpr
      (fun e he => hv (facts e he).1)
    simp [empty]
end Forest
-- SlotLifting
namespace CycleEvents
open CutTail (ends Small flow)
open Lifting (GirthAtLeast boundary)
variable {V α : Type}
theorem slot_lifting [DecidableEq V]
    (K : List Nat) (X : List V) (E : V → V → Prop) (f : V → Nat)
    (d g u M Δ : Nat) (terminal : α → Nat) (w : Draw α)
    (hn : K.Nodup) (xnd : X.Nodup) (hX : ∀ v, v ∈ X)
    (symm : ∀ x y, E x y → E y x) (hdeg : Blocks.DegreeBound E X Δ)
    (hf : ∀ v, f v ∈ K)
    (hsize : ∀ i ∈ K, (X.filter (fun v => f v == i)).length ≤ M)
    (conn : ∀ i ∈ K, Blocks.Connected E (X.filter (fun v => f v == i)))
    (hg : 2 ≤ g)
    (hclose : ∀ i ∈ K, ∀ j < d, ends terminal w i j ∈ K)
    (hcy : ∀ k, 1 ≤ k → k ≤ g → ¬hasTrail K d k terminal w)
    (hflow : ∀ S, Small K S → u * S.length ≤ flow K (ends terminal w) d S)
    (hrep : ∀ i ∈ K, ∀ j < d, ∃ x ∈ X, ∃ y ∈ X,
      E x y ∧ f x = i ∧ f y = ends terminal w i j) :
    ∃ F : List (V × V), F.Nodup ∧
      (∀ e ∈ F, e.1 ∈ X ∧ e.2 ∈ X ∧ E e.1 e.2) ∧
      (∀ e ∈ F, (e.2,e.1) ∉ F) ∧
      GirthAtLeast Prod.fst Prod.snd F (g+1) ∧
      ∀ side : V → Bool,
        u * min (X.countP side) (X.countP (fun v => !(side v))) ≤
          M * (1 + Δ * M + u) * (F.filter (boundary Prod.fst Prod.snd side)).length := by
  obtain ⟨R,H⟩ := cross_links K X E f d g u terminal w hn hg hclose hcy hflow hrep
  obtain ⟨L,nd,inside,rev,same,connect,forest⟩ :=
    Forest.extend X E K f conn R H.nodup H.inside H.cross H.reverse
  have deg := Forest.degree X E symm Δ hdeg (L++R) nd inside rev
  let verts := fun i => X.filter (fun v => f v == i)
  have covers (v : V) : f v ∈ K ∧ v ∈ verts (f v) :=
    ⟨hf v,List.mem_filter.mpr ⟨hX v,by simp⟩⟩
  have localEdge (e : V × V) (_ : e ∈ L ++ R) (he : crossEdge f e = false) :
      f e.1 = f e.2 := by simpa [crossEdge] using he
  obtain ⟨girth,expand⟩ :=
    Lifting.liftExpansionAndGirth K verts f (L++R) Prod.fst Prod.snd (crossEdge f)
      u 1 M Δ (g+1) hn nd covers hsize connect deg (H.expand L) localEdge forest (H.girth L same)
  refine ⟨L++R,nd,inside,rev,girth,?_⟩
  intro side
  have hperm : (K.flatMap verts).Perm X := Forest.perm X K f xnd hn (fun v _ => hf v)
  have he := expand side
  rw [hperm.countP_eq side, hperm.countP_eq (fun v => !(side v)), Nat.one_mul] at he
  exact he
end CycleEvents
-- Grow
namespace Realize
open Blocks
variable {V : Type} {X : List V} {E : V → V → Prop} {K : List Nat}
def part (X : List V) (f : V → Option Nat) (i : Nat) :=
  X.filter (fun x => f x == some i)
theorem mem_part {f : V → Option Nat} {i : Nat} {x : V} :
    x ∈ part X f i ↔ x ∈ X ∧ f x = some i := by simp [part]
def Stays (X : List V) (f g : V → Option Nat) :=
  ∀ x ∈ X, ∀ i, f x = some i → g x = some i
def Named (X : List V) (K : List Nat) (f : V → Option Nat) :=
  ∀ x ∈ X, ∀ i, f x = some i → i ∈ K
def Near (E : V → V → Prop) (X : List V) (f : V → Option Nat) (v : V) (i : Nat) :=
  ∃ x ∈ X, f x = some i ∧ (x = v ∨ E x v)
noncomputable def nextLabel (E : V → V → Prop) (X : List V) (f : V → Option Nat)
    (v : V) : Option Nat := by
  classical
  exact if f v = none then
    if h : ∃ i, Near E X f v i then some (Classical.choose h) else none
    else f v
theorem fixed (E : V → V → Prop) (X : List V) (f : V → Option Nat) :
    Stays X f (nextLabel E X f) := by
  intro x _ i hi
  simp [nextLabel,hi]
theorem reached {f : V → Option Nat} {v : V} {i : Nat} (hn : Near E X f v i) :
    ∃ j, nextLabel E X f v = some j := by
  have h : ∃ j, Near E X f v j := ⟨i,hn⟩
  cases hv : f v <;> simp [nextLabel,hv,h]
theorem parent {f : V → Option Nat} {v : V} {i : Nat} (hv : v ∈ X)
    (h : nextLabel E X f v = some i) : Near E X f v i := by
  unfold nextLabel at h
  split at h
  · split at h
    next he =>
      have hi := Classical.choose_spec he
      exact Option.some.inj h ▸ hi
    next => contradiction
  · exact ⟨v,hv,h,.inl rfl⟩
theorem named_step (E : V → V → Prop) {f : V → Option Nat} (h : Named X K f) :
    Named X K (nextLabel E X f) := by
  intro x hx i he
  obtain ⟨y,hy,hf,_⟩ := parent hx he
  exact h y hy i hf
theorem connected_step (E : V → V → Prop) {f : V → Option Nat} (i : Nat)
    (hc : Connected E (part X f i)) :
    Connected E (part X (nextLabel E X f) i) := by
  let A := part X (nextLabel E X f) i
  have sub : part X f i ⊆ A := by
    intro x hx
    obtain ⟨hx,hf⟩ := mem_part.mp hx
    exact mem_part.mpr ⟨hx,fixed E X f x hx i hf⟩
  have link : ∀ v ∈ A, ∃ x ∈ part X f i, Path E A x v := by
    intro v hv
    obtain ⟨x,hx,hf,h⟩ := parent (mem_part.mp hv).1 (mem_part.mp hv).2
    have hm := mem_part.mpr ⟨hx,hf⟩
    refine ⟨x,hm,?_⟩
    rcases h with eq|he
    · subst v; exact .refl hv
    · exact .edge (sub hm) hv he
  intro x hx y hy
  obtain ⟨u,hu,px⟩ := link x hx
  obtain ⟨v,hv,py⟩ := link y hy
  exact .trans (.symm px) (.trans ((hc u hu v hv).enlarge sub) py)
def Reach (X : List V) (E : V → V → Prop) (start : V → Prop) : Nat → V → Prop
  | 0, v => v ∈ X ∧ start v
  | n+1, v => v ∈ X ∧ ∃ x, Reach X E start n x ∧ (x = v ∨ E x v)
theorem inX {start : V → Prop} {v : V} {n : Nat} (h : Reach X E start n v) :
    v ∈ X := by cases n <;> exact h.1
theorem waitStep {start : V → Prop} {v : V} {n m : Nat} (h : Reach X E start n v)
    (le : n ≤ m) : Reach X E start m v := by
  induction le with
  | refl => exact h
  | step _ ih => exact ⟨inX ih,v,ih,.inl rfl⟩
noncomputable def grow (X : List V) (E : V → V → Prop) (f : V → Option Nat) :
    Nat → V → Option Nat
  | 0 => f
  | n+1 => nextLabel E X (grow X E f n)
theorem extend (E : V → V → Prop) (X : List V) (f : V → Option Nat) (n : Nat) :
    Stays X f (grow X E f n) := by
  induction n with
  | zero => exact fun _ _ _ h => h
  | succ n ih => exact fun v hv i h => fixed E X _ v hv i (ih v hv i h)
theorem cover {f : V → Option Nat} {n : Nat} {v : V}
    (h : Reach X E (fun x => ∃ i, f x = some i) n v) :
    ∃ i, grow X E f n v = some i := by
  induction n generalizing v with
  | zero => exact h.2
  | succ n ih =>
    obtain ⟨_,x,hx,he⟩ := h
    obtain ⟨i,hi⟩ := ih hx
    exact reached (i:=i) ⟨x,inX hx,hi,he⟩
theorem named_grow (E : V → V → Prop) (n : Nat) {f : V → Option Nat} (h : Named X K f) :
    Named X K (grow X E f n) := by
  induction n with
  | zero => exact h
  | succ _ ih => exact named_step E ih
theorem connected_grow (E : V → V → Prop) (n : Nat) {f : V → Option Nat} (i : Nat)
    (h : Connected E (part X f i)) : Connected E (part X (grow X E f n) i) := by
  induction n with
  | zero => exact h
  | succ _ ih => exact connected_step E i ih
theorem reach_grow {a : V → Prop} {f : V → Option Nat} {r : Nat} (i : Nat)
    (init : ∀ v ∈ X, f v = some i → Reach X E a r v) (n : Nat) :
    ∀ v ∈ X, grow X E f n v = some i → Reach X E a (r+n) v := by
  induction n with
  | zero => exact init
  | succ n ih =>
    intro v hv hh
    obtain ⟨x,hx,hf,he⟩ := parent hv hh
    exact ⟨hv,x,ih x hx hf,he⟩
def Balls (X : List V) (E : V → V → Prop) (C : Nat) :=
  ∀ x ∈ X, ∃ L : List V, L.length ≤ C ∧ ∀ y ∈ X, x = y ∨ E x y → y ∈ L
theorem surround {C : Nat} (h : Balls X E C) (A : List V) (hA : A ⊆ X) :
    ∃ B : List V, B.length ≤ A.length*C ∧
      ∀ x ∈ A, ∀ y ∈ X, x = y ∨ E x y → y ∈ B := by
  induction A with
  | nil => exact ⟨[],by simp⟩
  | cons x A ih =>
    obtain ⟨L,hL,hl⟩ := h x (hA (by simp))
    obtain ⟨B,hB,hb⟩ := ih (fun _ ha => hA (.tail _ ha))
    refine ⟨L++B,?_,?_⟩
    · rw [List.length_append,List.length_cons,Nat.succ_mul]; omega
    intro v hv y hy he
    rcases List.mem_cons.mp hv with rfl|ha
    · exact List.mem_append_left _ (hl y hy he)
    · exact List.mem_append_right _ (hb v ha y hy he)
theorem reach_size {C m : Nat} (h : Balls X E C) (hn : X.Nodup) (a : V → Prop)
    (A : List V) (hA : A.length ≤ m) (start : ∀ x ∈ X, a x → x ∈ A)
    (r : Nat) (Y : List V) (hy : Y.Nodup) (hY : ∀ v ∈ Y, Reach X E a r v) :
    Y.length ≤ m*C^r := by
  classical
  induction r generalizing Y with
  | zero =>
    rw [Nat.pow_zero,Nat.mul_one]
    apply Nat.le_trans _ hA
    exact hy.length_le_of_subset (fun v hv => start v (hY v hv).1 (hY v hv).2)
  | succ r ih =>
    let L := X.filter (fun x => decide (Reach X E a r x))
    have ha : L ⊆ X := List.filter_sublist.subset
    have hb : L.length ≤ m*C^r := ih L (hn.sublist List.filter_sublist)
      (fun _ hx => of_decide_eq_true (List.mem_filter.mp hx).2)
    obtain ⟨B,hB,he⟩ := surround h L ha
    have hsub : Y ⊆ B := by
      intro v hv
      obtain ⟨hX,x,hx,he'⟩ := hY v hv
      exact he x (List.mem_filter.mpr ⟨inX hx,decide_eq_true hx⟩) v hX he'
    rw [Nat.pow_succ,← Nat.mul_assoc]
    exact Nat.le_trans (hy.length_le_of_subset hsub)
      (Nat.le_trans hB (Nat.mul_le_mul_right _ hb))
end Realize
-- RouteEvents
namespace RouteEvents
open SourceLLL CycleEvents FourEvents
variable {α Ω : Type}
theorem integrate_linear (w₀ : Assignment α) (choices : Nat → List α)
    (I : List Nat) (i : Nat) (hi : i ∈ I)
    (f : Assignment α → Bool) (g : Ω → Assignment α → Bool)
    (X : List Ω) (p : Ω → Rat)
    (h : ∀ w, mass (fun x => f (setCoord i x w)) (choices i) =
      Routes.total X (fun y => p y * mass (fun x => g y (setCoord i x w)) (choices i))) :
    mass f (productSpace w₀ choices I) =
      Routes.total X (fun y => p y * mass (g y) (productSpace w₀ choices I)) := by
  induction I generalizing f g with
  | nil => simp at hi
  | cons j I ih =>
    by_cases he : i = j
    · subst j
      rw [productSpace]
      generalize productSpace w₀ choices I = L
      induction L with
      | nil =>
        have hx : extend i (choices i) ([] : List (Assignment α)) = [] :=
          List.flatMap_eq_nil_iff.mpr (by simp)
        simp [hx, mass, Rat.mul_zero, Routes.const]
      | cons w L recL =>
        simp only [mass_extend_cons, h, recL, Rat.mul_add, Routes.add]
    have hi' : i ∈ I := (List.mem_cons.mp hi).resolve_left he
    have h' (y : α) := ih hi' (fun w => f (setCoord j y w))
      (fun z w => g z (setCoord j y w)) (fun w => by
        simp only [commute (Ne.symm he) y]
        exact h (setCoord j y w))
    rw [productSpace]
    generalize choices j = ys
    induction ys with
    | nil => simp [extend, mass, Rat.mul_zero, Routes.const]
    | cons y ys ih' =>
      simp only [extend, List.flatMap_cons, mass_append, mass_map,
        Rat.mul_add, Routes.add, h' y] at ih' ⊢
      rw [ih']
def OneLaw (samples : Nat → List α) (I : List Nat) (X : List α)
    (w : Nat → α → Rat) : Prop :=
  ∀ i ∈ I, ∀ f : α → Bool, mass f (samples i) =
    Routes.prob X (w i) (fun x => f x = true) * mass (fun _ => true) (samples i)
structure Slot (I : List Nat) (d : Nat) where
  i : Nat
  a : Nat
  hi : i ∈ I
  ha : a < d
variable {samples : Nat → List α} {I : List Nat} {d : Nat}
  {X : List α} {w : Nat → α → Rat}
theorem single (law : OneLaw samples I X w) (x₀ : α) (s : Slot I d) (f : α → Bool) :
    mass (fun z => f (z s.i s.a)) (space x₀ samples d I) =
      Routes.prob X (w s.i) (fun x => f x = true) * total (space x₀ samples d I) := by
  apply integrate _ _ I s.i s.hi
  intro z
  apply integrate _ _ (List.range d) s.a (List.mem_range.mpr s.ha)
  intro row
  simpa only [setCoord, ↓reduceIte] using law s.i s.hi f
noncomputable def pairProb (X : List α) (w : Nat → α → Rat) (bad : α → α → Bool) (i j : Nat) :=
  Routes.total X fun x => w i x * Routes.prob X (w j) (fun y => bad x y = true)
theorem pair (law : OneLaw samples I X w) (x₀ : α) (s t : Slot I d)
    (ne : (s.i, s.a) ≠ (t.i, t.a)) (f : α → α → Bool) :
    mass (fun z => f (z s.i s.a) (z t.i t.a)) (space x₀ samples d I) =
      pairProb X w f s.i t.i * total (space x₀ samples d I) := by
  let g := fun x (z : Draw α) => f x (z t.i t.a)
  have h : mass (fun z => f (z s.i s.a) (z t.i t.a)) (space x₀ samples d I) =
      Routes.total X (fun x => w s.i x * mass (g x) (space x₀ samples d I)) := by
    apply integrate_linear _ _ I s.i s.hi
    intro z
    apply integrate_linear _ _ (List.range d) s.a (List.mem_range.mpr s.ha)
    intro row
    let v := (setCoord s.i row z) t.i t.a
    have same (x : α) :
        setCoord s.i (setCoord s.a x row) z t.i t.a = v := by
      by_cases h : t.i = s.i
      · have h' : t.a ≠ s.a := fun h' => ne (by rw [h, h'])
        simp [setCoord, v, h, h']
      · simp [setCoord, v, h]
    have head (x : α) :
        setCoord s.i (setCoord s.a x row) z s.i s.a = x := by simp [setCoord]
    simp only [g, same, head]
    rw [law s.i s.hi (fun x => f x v), Routes.prob, ← Routes.mul]
    congr 1
    funext x
    cases he : f x v <;> simp [Routes.pay, mass_false, Rat.mul_zero, Rat.zero_mul]
  rw [h, pairProb, ← Routes.mul]
  congr 1
  funext x
  unfold g
  rw [single law x₀ t (f x), Rat.mul_assoc]
theorem pair_nonneg (hw : ∀ i ∈ I, ∀ x ∈ X, 0 ≤ w i x)
    (bad : α → α → Bool) {i j : Nat} (hi : i ∈ I) (hj : j ∈ I) :
    0 ≤ pairProb X w bad i j := by
  apply Routes.nonneg
  intro x hx
  exact Rat.mul_nonneg (hw i hi x hx) (Routes.nonneg
    (fun y hy => Routes.pay_nonneg (hw j hj y hy) _))
theorem pair_symm (bad : α → α → Bool) (hs : ∀ x y, bad x y = bad y x)
    (i j : Nat) : pairProb X w bad i j = pairProb X w bad j i := by
  have step (i j : Nat) : pairProb X w bad i j =
      Routes.total X (fun x => Routes.total X (fun y =>
        Routes.pay (w i x * w j y) (bad x y = true))) := by
    unfold pairProb Routes.prob
    congr 1
    funext x
    rw [Rat.mul_comm, ← Routes.mul]
    congr 1
    funext y
    unfold Routes.pay
    split <;> grind
  rw [step, step j i, Routes.swap X X (fun x y =>
    Routes.pay (w i x * w j y) (bad x y = true))]
  congr 1
  funext x
  congr 1
  funext y
  rw [hs y x, Rat.mul_comm]
def slots (I : List Nat) (d : Nat) : List (Slot I d) :=
  (List.range d).attach.flatMap fun a =>
    I.attach.map fun i => ⟨i.val,a.val,i.property,List.mem_range.mp a.property⟩
theorem in_slots (s : Slot I d) : s ∈ slots I d := by
  refine List.mem_flatMap.mpr ⟨⟨s.a,List.mem_range.mpr s.ha⟩,List.mem_attach _ _,?_⟩
  exact List.mem_map.mpr ⟨⟨s.i,s.hi⟩,List.mem_attach _ _,rfl⟩
theorem flat_total {Y : Type} (A : List Ω) (f : Ω → List Y) (g : Y → Rat) :
    Routes.total (A.flatMap f) g = Routes.total A (fun a => Routes.total (f a) g) := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    rw [List.flatMap_cons, Routes.total_cons, ← ih]
    generalize f a = u
    induction u with
    | nil => simp [Rat.zero_add]
    | cons y u hy => rw [List.cons_append, Routes.total_cons, hy, Routes.total_cons, Rat.add_assoc]
theorem sum_slots (I : List Nat) (d : Nat) (f : Nat → Nat → Rat) :
    Routes.total (slots I d) (fun s => f s.a s.i) =
      Routes.total (List.range d) (fun a => Routes.total I (f a)) := by
  rw [slots, flat_total]
  unfold Routes.total
  simp only [List.map_map, Function.comp_def, List.attach_map_val]
  exact congrArg List.sum (List.attach_map_val (l:=List.range d) (f:=fun a => (List.map (f a) I).sum))
theorem focus (I : List Nat) (hn : I.Nodup) (i : Nat) (f : Nat → Rat) :
    Routes.total I (fun j => if i = j then f j else 0) = if i ∈ I then f i else 0 := by
  induction I with
  | nil => simp
  | cons j I ih =>
    obtain ⟨h1,h2⟩ := List.nodup_cons.mp hn
    rw [Routes.total_cons, ih h2]
    by_cases he : i = j
    · subst i; simp [h1,Rat.add_zero]
    · simp [he,Rat.zero_add]
variable (x₀ : α)
noncomputable def dirtyOne (law : OneLaw samples I X w) (bad : Nat → α → Bool)
    (s : Slot I d) : Event (space x₀ samples d I) where
  bad := fun z => bad s.i (z s.i s.a)
  src := [s.i]
  p := Routes.prob X (w s.i) (fun x => bad s.i x = true)
  nonempty := by simp
  nodup := by simp
  dep := by
    intro z v h
    simp only [h s.i (by simp)]
  bound := by
    rw [single law x₀ s (bad s.i)] <;> exact Rat.le_refl
noncomputable def dirtyFamily (law : OneLaw samples I X w) (d : Nat)
    (bad : Nat → α → Bool) :=
  (slots I d).map (dirtyOne x₀ law bad)
noncomputable def collideOne (law : OneLaw samples I X w)
    (hw : ∀ i ∈ I, ∀ x ∈ X, 0 ≤ w i x) (bad : α → α → Bool)
    (s t : Slot I d) : Event (space x₀ samples d I) :=
  pack _ (fun z => if (s.i,s.a) = (t.i,t.a) then false else bad (z s.i s.a) (z t.i t.a))
    [s.i,t.i] (pairProb X w bad s.i t.i) (by simp) (by
      intro z v h
      simp only [h s.i (by simp), h t.i (by simp)]) (by
      by_cases he : (s.i,s.a) = (t.i,t.a)
      · simp only [he, ↓reduceIte, mass_false]
        exact Rat.mul_nonneg (pair_nonneg hw bad s.hi t.hi) (SourceLLL.nonneg _ _)
      · simp only [he, ↓reduceIte]
        rw [pair law x₀ s t he bad] <;> exact Rat.le_refl)
noncomputable def collideFamily (law : OneLaw samples I X w) (d : Nat)
    (hw : ∀ i ∈ I, ∀ x ∈ X, 0 ≤ w i x) (bad : α → α → Bool) :=
  (slots I d).flatMap fun s => (slots I d).map (collideOne x₀ law hw bad s)
theorem avoid_dirty (law : OneLaw samples I X w) (bad : Nat → α → Bool)
    (z : Draw α) (h : Avoids (dirtyFamily x₀ law d bad) z) :
    ∀ i ∈ I, ∀ a < d, bad i (z i a) = false := by
  intro i hi a ha
  let s : Slot I d := ⟨i,a,hi,ha⟩
  exact h (dirtyOne x₀ law bad s) (List.mem_map.mpr ⟨s,in_slots s,rfl⟩)
theorem avoid_collide (law : OneLaw samples I X w)
    (hw : ∀ i ∈ I, ∀ x ∈ X, 0 ≤ w i x) (bad : α → α → Bool)
    (z : Draw α) (h : Avoids (collideFamily x₀ law d hw bad) z) :
    ∀ i ∈ I, ∀ a < d, ∀ j ∈ I, ∀ k < d, (i,a) ≠ (j,k) →
      bad (z i a) (z j k) = false := by
  intro i hi a ha j hj k hk ne
  let s : Slot I d := ⟨i,a,hi,ha⟩
  let t : Slot I d := ⟨j,k,hj,hk⟩
  have ht := h (collideOne x₀ law hw bad s t)
    (List.mem_flatMap.mpr ⟨s,in_slots s,List.mem_map.mpr ⟨t,in_slots t,rfl⟩⟩)
  change (if (i,a) = (j,k) then false else bad (z i a) (z j k)) = false at ht
  rwa [if_neg ne] at ht
def fee {W : List (Draw α)} (i : Nat) (e : Event W) : Rat :=
  if i ∈ e.src then cost Event.src Event.p e else 0
theorem load_fee {W : List (Draw α)} (i : Nat) (F : List (Event W)) :
    load Event.src Event.p i F = Routes.total F (fee i) := by
  induction F with
  | nil => rfl
  | cons e F ih => rw [load, Routes.total_cons, ih]; rfl
theorem dirty_fit (law : OneLaw samples I X w) (hn : I.Nodup)
    (bad : Nat → α → Bool) (q : Rat)
    (hb : ∀ i ∈ I, Routes.prob X (w i) (fun x => bad i x = true) ≤ q)
    (small : (d:Rat) * (q*2) ≤ 1/16) :
    Fits (dirtyFamily x₀ law d bad) := by
  intro i
  rw [load_fee]
  let f := fun j => Routes.prob X (w j) (fun x => bad j x = true) * 2
  have eq : Routes.total (dirtyFamily x₀ law d bad) (fee i) =
      Routes.total (slots I d) (fun s => if i = s.i then f s.i else 0) := by
    unfold Routes.total dirtyFamily
    rw [List.map_map]
    congr 1
    apply List.map_congr_left
    intro s _
    simp [dirtyOne, fee, cost, f, Rat.pow_succ, Rat.pow_zero, Rat.one_mul]
  rw [eq, sum_slots I d (fun _ j => if i = j then f j else 0)]
  simp only [focus I hn i f, Routes.const, List.length_range]
  by_cases hi : i ∈ I
  · rw [if_pos hi]
    exact Rat.le_trans
      (Rat.mul_le_mul_of_nonneg_left (Rat.mul_le_mul_of_nonneg_right (hb i hi)
        (show (0:Rat) ≤ 2 by decide)) Rat.natCast_nonneg) small
  · rw [if_neg hi, Rat.mul_zero]; grind
noncomputable def bill (X : List α) (w : Nat → α → Rat) (bad : α → α → Bool)
    (i : Nat) (s t : Slot I d) : Rat :=
  if i = s.i then pairProb X w bad s.i t.i * 4 else 0
theorem fee_pair (law : OneLaw samples I X w)
    (hw : ∀ i ∈ I, ∀ x ∈ X, 0 ≤ w i x) (bad : α → α → Bool)
    (hs : ∀ x y, bad x y = bad y x) (i : Nat) (s t : Slot I d) :
    fee i (collideOne x₀ law hw bad s t) ≤
      bill X w bad i s t + bill X w bad i t s := by
  have hn := pair_nonneg hw bad s.hi t.hi
  unfold fee cost collideOne pack bill
  simp only [pair_symm (X:=X) (w:=w) bad hs t.i s.i]
  by_cases e : s.i = t.i
  · by_cases h : i = t.i <;>
      simp [distinct, e, h, Rat.pow_succ, Rat.pow_zero] at * <;> grind
  · by_cases h : i = s.i <;> by_cases h' : i = t.i <;>
      simp [distinct, e, h, h', Rat.pow_succ, Rat.pow_zero] <;> grind
variable {V Time : Type} {times : List Time} {pos : Nat → α → Time → V}
  {b p : Rat}
theorem bill_sum (H : Routes.Bridge I times X w pos b p) (hn : I.Nodup)
    (bad : α → α → Bool) (sub : ∀ i ∈ I, ∀ j ∈ I, ∀ x ∈ X, ∀ y ∈ X,
      bad x y = true → ∃ t ∈ times, ∃ u ∈ times, pos j y u = pos i x t)
    (i d : Nat) :
    Routes.total (slots I d) (fun s =>
      Routes.total (slots I d) (fun t => bill X w bad i s t)) ≤
      (4 * (d:Rat)^2 * (times.length:Rat)^2 / b) * 4 := by
  let f := fun j => Routes.total (List.range d) (fun _ =>
    Routes.total I (fun l => pairProb X w bad j l))
  have he (s : Slot I d) :
      Routes.total (slots I d) (fun t => bill X w bad i s t) =
        if i = s.i then f s.i * 4 else 0 := by
    by_cases h : i = s.i
    · simp only [bill, h, ↓reduceIte]
      rw [Routes.mul, sum_slots I d (fun _ j => pairProb X w bad s.i j)]
    · simp only [bill, h, ↓reduceIte, Routes.const, Rat.mul_zero]
  simp only [he]
  rw [sum_slots I d (fun _ j => if i = j then f j * 4 else 0)]
  simp only [focus I hn i (fun j => f j * 4)]
  by_cases hi : i ∈ I
  · simp only [hi, ↓reduceIte]
    rw [Routes.mul]
    have h := Routes.collision_bound H i hi (List.range d)
      (fun _ _ _ x y => bad x y = true)
      (fun _ _ _ _ j hj x hx y hy => sub i hi j hj x hx y hy)
    rw [List.length_range] at h
    exact Rat.mul_le_mul_of_nonneg_right h (by decide)
  · simp only [hi, ↓reduceIte, Routes.const, Rat.mul_zero]
    rw [Rat.div_def]
    exact Rat.mul_nonneg (Rat.mul_nonneg
      (Rat.mul_nonneg (Rat.mul_nonneg (by decide) (Rat.pow_nonneg Rat.natCast_nonneg))
        (Rat.pow_nonneg Rat.natCast_nonneg))
      (Rat.le_of_lt (Rat.inv_pos.mpr H.hb))) (by decide)
theorem collide_fit (law : OneLaw samples I X w) (H : Routes.Bridge I times X w pos b p)
    (hn : I.Nodup) (bad : α → α → Bool) (hs : ∀ x y, bad x y = bad y x)
    (sub : ∀ i ∈ I, ∀ j ∈ I, ∀ x ∈ X, ∀ y ∈ X,
      bad x y = true → ∃ t ∈ times, ∃ u ∈ times, pos j y u = pos i x t)
    (small : 32 * (d:Rat)^2 * (times.length:Rat)^2 / b ≤ 1/16) :
    Fits (collideFamily x₀ law d H.nonnegative bad) := by
  intro i
  rw [load_fee, collideFamily, flat_total]
  let z := slots I d
  let f := bill (I:=I) (d:=d) X w bad i
  refine Rat.le_trans (b := Routes.total z (fun s =>
    Routes.total z (fun t => f s t + f t s))) ?_ ?_
  · apply Routes.mono
    intro s _
    unfold Routes.total
    rw [List.map_map]
    change Routes.total z (fun t => fee i (collideOne x₀ law H.nonnegative bad s t)) ≤ _
    exact Routes.mono (fun t _ => fee_pair x₀ law H.nonnegative bad hs i s t)
  · simp only [Routes.add]
    have sw := Routes.swap z z f
    have bd := bill_sum H hn bad sub i d
    change Routes.total z (fun s => Routes.total z (f s)) ≤ _ at bd
    rw [← sw]
    rw [Rat.div_def] at small bd
    grind
end RouteEvents
-- RouteSelection
namespace RouteEvents
open SourceLLL CycleEvents FourEvents
variable {α V : Type}
def IsClean (times : List Nat) (T : Nat) (loc : α → Nat → V) (owner : V → Option Nat)
    (dst : α → Nat) (i : Nat) (x : α) : Prop :=
  ∀ t ∈ times, ∀ k, owner (loc x t) = some k →
    (t ≤ T → k = i) ∧ (T ≤ t → k = dst x)
noncomputable def dirty (times : List Nat) (T : Nat) (loc : α → Nat → V)
    (owner : V → Option Nat) (dst : α → Nat) (i : Nat) (x : α) : Bool := by
  classical
  exact decide (¬IsClean times T loc owner dst i x)
noncomputable def meet (times : List Nat) (loc : α → Nat → V) (owner : V → Option Nat)
    (x y : α) : Bool := by
  classical
  exact decide (∃ t ∈ times, ∃ u ∈ times, loc y u = loc x t ∧ owner (loc x t) = none)
theorem meet_symm (times : List Nat) (loc : α → Nat → V) (owner : V → Option Nat)
    (x y : α) : meet times loc owner x y = meet times loc owner y x := by
  have f (a b : α) : meet times loc owner a b = true → meet times loc owner b a = true := by
    simp only [meet, decide_eq_true_eq]
    rintro ⟨t,ht,u,hu,he,ho⟩
    exact ⟨u,hu,t,ht,he.symm,by rw [he, ho]⟩
  exact Bool.eq_iff_iff.mpr ⟨f x y, f y x⟩
def DisjointOutside (I : List Nat) (d : Nat) (times : List Nat) (loc : α → Nat → V)
    (owner : V → Option Nat) (z : Draw α) : Prop :=
  ∀ i ∈ I, ∀ a < d, ∀ j ∈ I, ∀ k < d, (i,a) ≠ (j,k) →
  ∀ t ∈ times, ∀ u ∈ times, loc (z j k) u = loc (z i a) t →
    owner (loc (z i a) t) ≠ none
theorem select_routes (x₀ : α) (samples : Nat → List α) (d : Nat) (I : List Nat)
    (hne : ∀ i ∈ I, samples i ≠ []) (hn : I.Nodup)
    (times : List Nat) (T : Nat) (loc : α → Nat → V) (owner : V → Option Nat)
    (dst : α → Nat) (X : List α) (w : Nat → α → Rat) (b p q : Rat)
    (law : OneLaw samples I X w)
    (H : Routes.Bridge I times X w (fun _ => loc) b p)
    (unclean : ∀ i ∈ I, Routes.prob X (w i)
      (fun x => ¬IsClean times T loc owner dst i x) ≤ q)
    (smallD : (d:Rat) * (q*2) ≤ 1/16)
    (smallC : 32 * (d:Rat)^2 * (times.length:Rat)^2 / b ≤ 1/16)
    (cycles cuts : List (Event (space x₀ samples d I)))
    (hcy : Fits cycles) (hcu : Fits cuts) :
    ∃ z ∈ space x₀ samples d I,
      (∀ i ∈ I, ∀ a < d, IsClean times T loc owner dst i (z i a)) ∧
      DisjointOutside I d times loc owner z ∧ Avoids cycles z ∧ Avoids cuts z := by
  have hd := dirty_fit x₀ law hn (dirty times T loc owner dst) q
    (fun i hi => by simpa only [dirty, decide_eq_true_eq] using unclean i hi) smallD
  have hc := collide_fit x₀ law H hn (meet times loc owner) (meet_symm times loc owner)
    (by
      intro i hi j hj x hx y hy h
      simp only [meet, decide_eq_true_eq] at h
      obtain ⟨t,ht,u,hu,he,_⟩ := h
      exact ⟨t,ht,u,hu,he⟩) smallC
  obtain ⟨z,hz,hd',hc',hcy',hcu'⟩ := avoid_four x₀ samples d I hne _ _ cycles cuts hd hc hcy hcu
  refine ⟨z,hz,?_,?_,hcy',hcu'⟩
  · intro i hi a ha
    have h := avoid_dirty x₀ law _ z hd' i hi a ha
    simpa [dirty] using h
  · intro i hi a ha j hj k hk ne t ht u hu he ho
    have h := avoid_collide x₀ law H.nonnegative _ z hc' i hi a ha j hj k hk ne
    simp only [meet, decide_eq_false_iff_not] at h
    exact h ⟨t,ht,u,hu,he,ho⟩
end RouteEvents
-- Core
namespace Realize
open Blocks RouteEvents CycleEvents CutTail
variable {V α : Type} {X : List V} {K : List Nat} {E : V → V → Prop}
    {owner : V → Option Nat} {loc : α → Nat → V} {dst : α → Nat}
    {T d : Nat} {w : Draw α}
structure RoutesOK (X : List V) (E : V → V → Prop) (K : List Nat)
    (owner : V → Option Nat) (loc : α → Nat → V) (dst : α → Nat)
    (T d : Nat) (w : Draw α) : Prop where
  named : Named X K owner
  connected : ∀ i ∈ K, Blocks.Connected E (part X owner i)
  start : ∀ i ∈ K, ∀ a < d, owner (loc (w i a) 0) = some i
  finish : ∀ i ∈ K, ∀ a < d, owner (loc (w i a) (2*T)) = some (dst (w i a))
  inside : ∀ i ∈ K, ∀ a < d, ∀ t ≤ 2*T, loc (w i a) t ∈ X
  step : ∀ i ∈ K, ∀ a < d, ∀ t < 2*T, loc (w i a) t = loc (w i a) (t+1) ∨
    E (loc (w i a) t) (loc (w i a) (t+1))
  clean : ∀ i ∈ K, ∀ a < d,
    IsClean (List.range (2*T+1)) T loc owner dst i (w i a)
  disjoint : DisjointOutside K d (List.range (2*T+1)) loc owner w
  loopless : ∀ i ∈ K, ∀ a < d, dst (w i a) ≠ i
namespace RoutesOK
variable (r : RoutesOK X E K owner loc dst T d w)
def Safe (i a t : Nat) : Prop :=
  ∀ s ≤ t, ∀ j, owner (loc (w i a) s) = some j → j = i
def Forced (v : V) (i : Nat) : Prop :=
  i ∈ K ∧ (owner v = some i ∨
    ∃ a < d, ∃ t ≤ 2*T, loc (w i a) t = v ∧ Safe (owner:=owner) (loc:=loc) (w:=w) i a t)
noncomputable def core (_r : RoutesOK X E K owner loc dst T d w) (v : V) : Option Nat := by
  classical
  exact if h : ∃ i, Forced (K:=K) (T:=T) (d:=d) (w:=w) (owner:=owner) (loc:=loc) v i
    then some (Classical.choose h) else none
abbrev assigned (_ : RoutesOK X E K owner loc dst T d w) :=
  Forced (K:=K) (T:=T) (d:=d) (w:=w) (owner:=owner) (loc:=loc)
theorem match_terminal {i j : Nat} {v : V} (hi : r.assigned v i)
    (hj : owner v = some j) : j = i := by
  rcases hi.2 with h|⟨a,_,t,_,he,h⟩
  · exact Option.some.inj (hj.symm.trans h)
  · exact h t (Nat.le_refl _) j (he ▸ hj)
theorem unique {i j : Nat} {v : V} (hi : r.assigned v i) (hj : r.assigned v j) :
    i = j := by
  cases hv : owner v with
  | some k => exact (r.match_terminal hi hv).symm.trans (r.match_terminal hj hv)
  | none =>
    obtain ⟨hik,ho|⟨a,ha,t,ht,he,_⟩⟩ := hi
    · rw [hv] at ho; contradiction
    obtain ⟨hjk,ho|⟨b,hb,s,hs,he',_⟩⟩ := hj
    · rw [hv] at ho; contradiction
    by_cases eq : (i,a) = (j,b)
    · exact congrArg Prod.fst eq
    exact (r.disjoint i hik a ha j hjk b hb eq t (List.mem_range.mpr (by omega))
      s (List.mem_range.mpr (by omega)) (he'.trans he.symm) (by rw [he,hv])).elim
theorem core_iff {v : V} {i : Nat} : r.core v = some i ↔ r.assigned v i := by
  classical
  change (if h : ∃ j, r.assigned v j then some (Classical.choose h) else none) = some i ↔ _
  split
  next h =>
    have hc := Classical.choose_spec h
    exact ⟨fun he => (Option.some.inj he) ▸ hc,fun hi => congrArg some (r.unique hc hi)⟩
  next h => exact ⟨by simp,fun hi => (h ⟨i,hi⟩).elim⟩
theorem extends_owner : Stays X owner r.core := by
  intro v hv i h
  exact r.core_iff.mpr ⟨r.named v hv i h,.inl h⟩
theorem core_named : Named X K r.core := by
  intro v _ i h
  exact (r.core_iff.mp h).1
theorem path_to_start {i a : Nat} (hi : i ∈ K) (ha : a < d) (t : Nat)
    (ht : t ≤ 2*T) (h : Safe (owner:=owner) (loc:=loc) (w:=w) i a t) :
    Path E (part X r.core i) (loc (w i a) 0) (loc (w i a) t) := by
  have mem : ∀ s ≤ t, loc (w i a) s ∈ part X r.core i := by
    intro s hs
    have lt := Nat.le_trans hs ht
    exact mem_part.mpr ⟨r.inside i hi a ha s lt,
      r.core_iff.mpr ⟨hi,.inr ⟨a,ha,s,lt,rfl,fun j hj => h j (Nat.le_trans hj hs)⟩⟩⟩
  induction t with
  | zero => exact .refl (mem 0 (by omega))
  | succ t ih =>
    have hpre := ih (by omega) (fun j hj => h j (by omega)) (fun s hs => mem s (by omega))
    rcases r.step i hi a ha t (by omega) with eq|he
    · exact eq ▸ hpre
    · exact .trans hpre (.edge (mem t (by omega)) (mem (t+1) (by omega)) he)
theorem core_connected (i : Nat) (hi : i ∈ K) : Blocks.Connected E (part X r.core i) := by
  have sub : part X owner i ⊆ part X r.core i := by
    intro v hv
    obtain ⟨hx,he⟩ := mem_part.mp hv
    exact mem_part.mpr ⟨hx,r.extends_owner v hx i he⟩
  have link : ∀ v ∈ part X r.core i, ∃ x ∈ part X owner i, Path E (part X r.core i) x v := by
    intro v hv
    obtain ⟨hx,hf⟩ := mem_part.mp hv
    rcases (r.core_iff.mp hf).2 with ho|⟨a,ha,t,ht,rfl,h⟩
    · exact ⟨v,mem_part.mpr ⟨hx,ho⟩,.refl hv⟩
    exact ⟨_,mem_part.mpr ⟨r.inside i hi a ha 0 (by omega),r.start i hi a ha⟩,
      r.path_to_start hi ha t ht h⟩
  intro x hx y hy
  obtain ⟨u,hu,px⟩ := link x hx
  obtain ⟨v,hv,py⟩ := link y hy
  exact .trans (.symm px) (.trans ((r.connected i hi u hu v hv).enlarge sub) py)
theorem core_reach (i : Nat) (v : V) (hv : v ∈ X) (h : r.core v = some i) :
    Reach X E (fun x => owner x = some i) (2*T) v := by
  obtain ⟨hi,ho|⟨a,ha,t,ht,rfl,_⟩⟩ := r.core_iff.mp h
  · exact waitStep (n:=0) ⟨hv,ho⟩ (Nat.zero_le _)
  have hpath : ∀ s ≤ 2*T, Reach X E (fun x => owner x = some i) s (loc (w i a) s) := by
    intro s hs
    induction s with
    | zero => exact ⟨r.inside i hi a ha 0 hs,r.start i hi a ha⟩
    | succ s ih => exact ⟨r.inside i hi a ha _ hs,_,ih (by omega),r.step i hi a ha s (by omega)⟩
  exact waitStep (hpath t ht) ht
end RoutesOK
end Realize
namespace Realize
open Blocks RouteEvents CycleEvents CutTail
variable {V α : Type} {X : List V} {K : List Nat} {E : V → V → Prop}
    {owner : V → Option Nat} {loc : α → Nat → V} {dst : α → Nat}
    {T d : Nat} {w : Draw α}
theorem first_bad {P : Nat → Prop} (h : ¬ P 0) (n : Nat) (hn : P n) :
    ∃ k < n, P (k+1) ∧ ∀ t ≤ k, ¬ P t := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => contradiction
    | succ n =>
      by_cases he : ∃ t ≤ n, P t
      · obtain ⟨t,ht,hp⟩ := he
        obtain ⟨k,hk,h₁,h₂⟩ := ih t (by omega) hp
        exact ⟨k,by omega,h₁,h₂⟩
      · exact ⟨n,Nat.lt_succ_self n,hn,fun t ht hp => he ⟨t,ht,hp⟩⟩
namespace RoutesOK
variable (r : RoutesOK X E K owner loc dst T d w)
theorem crossing (i : Nat) (hi : i ∈ K) (a : Nat) (ha : a < d) :
    ∃ x ∈ X, ∃ y ∈ X, E x y ∧ r.core x = some i ∧ r.core y = some (ends dst w i a) := by
  let bad := fun t => ∃ j, owner (loc (w i a) t) = some j ∧ j ≠ i
  have hz : ¬bad 0 := by
    rintro ⟨j,hj,hne⟩
    exact hne (Option.some.inj (hj.symm.trans (r.start i hi a ha)))
  have endbad : bad (2*T) := ⟨_,r.finish i hi a ha,r.loopless i hi a ha⟩
  obtain ⟨k,hk,⟨j,hj,hne⟩,he⟩ := first_bad hz _ endbad
  have clean := r.clean i hi a ha (k+1) (List.mem_range.mpr (by omega)) j hj
  have hlate : T ≤ k+1 := by
    have := fun h => hne (clean.1 h)
    omega
  have hright : owner (loc (w i a) (k+1)) = some (ends dst w i a) := by
    rw [hj,clean.2 hlate]; rfl
  have safe : Safe (owner:=owner) (loc:=loc) (w:=w) i a k := by
    intro s hs b hb
    exact Classical.byContradiction (fun hn => he s hs ⟨b,hb,hn⟩)
  have hx := r.inside i hi a ha k (by omega)
  have hy := r.inside i hi a ha (k+1) hk
  refine ⟨_,hx,_,hy,?_,r.core_iff.mpr ⟨hi,.inr ⟨a,ha,k,by omega,rfl,safe⟩⟩,
    r.extends_owner _ hy _ hright⟩
  rcases r.step i hi a ha k hk with eq|h
  · exact (hne (safe k (by omega) j (by rw [eq,hj]))).elim
  · exact h
theorem reach_mono {a b : V → Prop} {v : V} {t : Nat} (h : Reach X E a t v)
    (sub : ∀ x ∈ X, a x → b x) : Reach X E b t v := by
  induction t generalizing v with
  | zero => exact ⟨h.1,sub v h.1 h.2⟩
  | succ n ih =>
    obtain ⟨hv,x,hx,he⟩ := h
    exact ⟨hv,x,ih hx,he⟩
include r in
theorem partition {C m : Nat} (nd : X.Nodup) (hs : Balls X E C)
    (size : ∀ i ∈ K, (part X owner i).length ≤ m)
    (near : ∀ x ∈ X, Reach X E (fun v => ∃ i, owner v = some i) T x) :
    ∃ f : V → Nat, (∀ x ∈ X, f x ∈ K) ∧
      (∀ i ∈ K, Blocks.Connected E (X.filter (fun v => f v == i))) ∧
      (∀ i ∈ K, (X.filter (fun v => f v == i)).length ≤ m*C^(2*T+T)) ∧
      (∀ i ∈ K, ∀ j < d, ∃ x ∈ X, ∃ y ∈ X, E x y ∧ f x = i ∧ f y = ends dst w i j) := by
  let g := grow X E r.core T
  let f := fun x => (g x).getD 0
  have h : ∀ x ∈ X, g x = some (f x) := by
    intro x hx
    have hh := reach_mono (b:=fun v => ∃ i, r.core v = some i) (near x hx) (by
      rintro v hv ⟨i,hi⟩
      exact ⟨i,r.extends_owner v hv i hi⟩)
    obtain ⟨i,hi⟩ := Realize.cover hh
    change g x = some i at hi
    simp [f,hi]
  have eq : ∀ i, X.filter (fun v => f v == i) = part X g i := by
    intro i
    apply List.filter_congr
    intro x hx
    rw [h x hx]; simp
  refine ⟨f,fun x hx => named_grow E T r.core_named x hx _ (h x hx),?_,?_,?_⟩
  · intro i hi
    rw [eq i]
    exact connected_grow E T i (r.core_connected i hi)
  · intro i hi
    rw [eq i]
    apply reach_size hs nd (fun v => owner v = some i) _ (size i hi)
      (fun _ hx he => mem_part.mpr ⟨hx,he⟩) _ _ (nd.sublist List.filter_sublist)
    intro v hv
    obtain ⟨hx,hf⟩ := mem_part.mp hv
    exact reach_grow i (r.core_reach i) T v hx hf
  intro i hi j hj
  obtain ⟨x,hx,y,hy,he,h₁,h₂⟩ := r.crossing i hi j hj
  exact ⟨x,hx,y,hy,he,
    Option.some.inj ((h x hx).symm.trans (extend E X r.core T x hx _ h₁)),
    Option.some.inj ((h y hy).symm.trans (extend E X r.core T y hy _ h₂))⟩
end RoutesOK
end Realize
-- Pointwise
namespace Routes
variable {V : Type} {A : List V} {P : V → V → Rat} {ρ : Rat}
theorem power_double (ρ : Rat) (t : Nat) : ρ^(2*t) = ρ^t * ρ^t := by
  induction t with
  | zero => rw [Nat.mul_zero, Rat.pow_zero, Rat.one_mul]
  | succ t ih => rw [Nat.mul_succ, Rat.pow_succ, Rat.pow_succ, ih, Rat.pow_succ]; grind
theorem le_of_sq {x y : Rat} (hy : 0 ≤ y) (h : x*x ≤ y*y) : x ≤ y := by
  by_cases hxy : x ≤ y
  · exact hxy
  have h' : y < x := by grind
  have hx : 0 < x := by grind
  have h₁ := Rat.mul_lt_mul_of_pos_right h' hx
  have h₂ := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt h') hy
  grind
namespace Walk
variable (M : Walk A P ρ)
include M
theorem step_shift (t : Nat) (f : V → Rat) (c : Rat) (x : V) (hx : x ∈ A) :
    step A P t (fun j => f j - c) x = step A P t f x - c := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    have hc : act A P (fun _ => c) x = c := by
      unfold act
      rw [mul, M.stochastic x hx, Rat.one_mul]
    rw [step, step, act_congr (Q := P) (f := step A P t (fun j => f j - c))
      (g := fun j => step A P t f j - c) ih]
    simpa only [Rat.one_mul, hc] using
      congrFun (act_lin A P (step A P t f) (fun _ => c) 1) x
variable [DecidableEq V]
theorem pointwise (t : Nat) (x : V) (hx : x ∈ A) (y : V) (hy : y ∈ A) :
    transition A P t x y ≤ 1 / A.length + ρ^t := by
  let c : Rat := 1/A.length
  let f := fun j => spike y j - c
  have ha : A ≠ [] := by intro e; rw [e] at hx; simp at hx
  have hn : 0 < (A.length : Rat) := Rat.natCast_pos.mpr (List.length_pos_iff.mpr ha)
  have hc : (A.length : Rat)*c = 1 := by
    unfold c
    rw [Rat.mul_comm, Rat.div_mul_cancel (Rat.ne_of_gt hn)]
  have hcp : 0 ≤ c := by
    unfold c
    rw [Rat.div_def, Rat.one_mul]
    exact Rat.le_of_lt (Rat.inv_pos.mpr hn)
  have hs : total A (spike y) = 1 := by
    simpa only [Rat.one_mul] using eval_spike y hy M.simple (fun _ => 1)
  have hf : total A f = 0 := by
    unfold f
    rw [sub, const, hc, hs, Rat.sub_self]
  have norm : dot A (fun _ => 1) f f ≤ 1 := by
    unfold f
    rw [dot_shift_left A (fun _ => 1) (spike y) (fun _ => c),
      dot_shift A _ (spike y) (spike y) (fun _ => c),
      dot_shift A _ (fun _ => c) (spike y) (fun _ => c), dot_const,
      dot_spike y hy M.simple, dot_spike y hy M.simple,
      dot_comm A _ (fun _ => c) (spike y), dot_spike y hy M.simple,
      show spike y y = 1 by simp [spike], const]
    simp only [Rat.mul_one, hc]
    grind
  have sum := Rat.le_trans (M.norm_decay t f hf)
    (Rat.mul_le_mul_of_nonneg_left norm (Rat.pow_nonneg (Rat.le_of_lt M.positive)))
  unfold dot at sum
  simp only [Rat.one_mul, Rat.mul_one, power_double] at sum
  have h := Rat.le_trans
    (one_term (f := fun j => step A P t f j * step A P t f j) hx (fun _ _ => square _)) sum
  have h' := le_of_sq (Rat.pow_nonneg (Rat.le_of_lt M.positive)) h
  unfold f at h'
  rw [M.step_shift t _ _ x hx] at h'
  unfold transition
  unfold c at h'
  grind
theorem block_probability (t : Nat) (x : V) (hx : x ∈ A) (S : List V)
    (hS : ∀ y ∈ S, y ∈ A) :
    total S (transition A P t x) ≤ S.length * (1 / A.length + ρ^t) :=
  bound (fun y hy => M.pointwise t x hx y (hS y hy))
end Walk
end Routes
namespace Routes.Terminals
variable {I V : Type} [DecidableEq V] {A : List I} {X : List V}
    {P : V → V → Rat} {b p C ρ : Rat} {r T : Nat}
    (R : Terminals A X b C)
theorem window (M : Walk X P ρ) {l u : Rat}
    (start : ∀ x ∈ X, l ≤ total (A.flatMap R.block) (transition X P r x) ∧
      total (A.flatMap R.block) (transition X P r x) ≤ u)
    (t : Nat) (ht : r ≤ t) :
    ∀ x ∈ X, l ≤ total (A.flatMap R.block) (transition X P t x) ∧
      total (A.flatMap R.block) (transition X P t x) ≤ u := by
  have h : ∀ x ∈ X, l ≤ step X P r (R.lift (fun _ => 1)) x ∧
      step X P r (R.lift (fun _ => 1)) x ≤ u := by
    intro x hx
    rw [← M.transition_act _ _ x hx, R.indicator]
    exact start x hx
  intro x hx
  rw [← R.indicator (transition X P t) x, M.transition_act _ _ x hx]
  have h' := M.propagated (t-r) h x hx
  rw [← step_add, Nat.add_sub_of_le ht] at h'
  exact h'
theorem late_all (M : Walk X P ρ) (h : R.Late P T p) (t : Nat) (ht : T ≤ t) :
    R.Late P t p := R.window M h t ht
theorem early_all [DecidableEq I] (M : Walk X P ρ) (nd : A.Nodup)
    (separated : ∀ x ∈ X, ∃ i ∈ A, ∀ j ∈ A, j ≠ i →
      ∀ y ∈ R.block j, transition X P r x y = 0)
    (t : Nat) (ht : r ≤ t) (x : V) (hx : x ∈ X) :
    total (A.flatMap R.block) (transition X P t x) ≤ C*b*(1/X.length+ρ^r) := by
  have hbase : ∀ v ∈ X, 0 ≤ total (A.flatMap R.block) (transition X P r v) ∧
      total (A.flatMap R.block) (transition X P r v) ≤ C*b*(1/X.length+ρ^r) := by
    intro v hv
    refine ⟨nonneg (fun y _ => M.transition_nonnegative r v hv y), ?_⟩
    obtain ⟨i,hi,hs⟩ := separated v hv
    let F := fun j => total (R.block j) (transition X P r v)
    have h : total A F = total A (fun j => F j * spike i j) := by
      apply total_eq
      intro j hj
      by_cases he : j = i
      · simp [spike, he, Rat.mul_one]
      have hz : F j = total (R.block j) (fun _ => 0) := total_eq (hs j hj he)
      rw [const, Rat.mul_zero] at hz
      rw [hz, Rat.zero_mul]
    rw [eval_spike _ hi nd] at h
    rw [total_flat, h]
    have hX : X ≠ [] := by intro he; rw [he] at hv; simp at hv
    have hn := Rat.natCast_pos.mpr (List.length_pos_iff.mpr hX)
    have hu : 0 ≤ 1/(X.length : Rat)+ρ^r := by
      rw [Rat.div_def, Rat.one_mul]
      exact Rat.add_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr hn))
        (Rat.pow_nonneg (Rat.le_of_lt M.positive))
    exact Rat.le_trans (M.block_probability r v hv (R.block i)
      (fun _ hy => R.member hi hy)) (Rat.mul_le_mul_of_nonneg_right (R.sizes i hi).2 hu)
  exact (R.window M hbase t ht x hx).2
end Routes.Terminals
-- Trajectories
namespace Routes
variable {V : Type} {X : List V} {P : V → V → Rat} {row : V → List V} {M : Nat}
structure Rows (X : List V) (P : V → V → Rat) (row : V → List V) (M : Nat) : Prop where
  positive : 0 < M
  law : ∀ x ∈ X, ∀ f : V → Rat, total (row x) f = (M:Rat) * act X P f x
  inside : ∀ x ∈ X, ∀ y ∈ row x, y ∈ X
  legal : ∀ x ∈ X, ∀ y ∈ row x, 0 < P x y
def prepend (x : V) (path : Nat → V) : Nat → V
  | 0 => x
  | t+1 => path t
def paths (row : V → List V) (x : V) (n : Nat) : List (Nat → V) :=
  match n with
  | 0 => [fun _ => x]
  | t+1 => (row x).flatMap (fun y => (paths row y t).map (prepend x))
theorem paths_start {x : V} {n : Nat} {path : Nat → V}
    (h : path ∈ paths row x n) : path 0 = x := by
  cases n with
  | zero =>
    rw [paths, List.mem_singleton] at h
    rw [h]
  | succ n =>
    rw [paths, List.mem_flatMap] at h
    obtain ⟨y,_,hy⟩ := h
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hy
    rfl
theorem total_map {U : Type} (xs : List V) (g : V → U) (f : U → Rat) :
    total (xs.map g) f = total xs (fun x => f (g x)) := by
  unfold total
  rw [List.map_map]
  rfl
theorem total_paths (x : V) (n : Nat) (F : (Nat → V) → Rat) :
    total (paths row x (n+1)) F =
      total (row x) (fun y => total (paths row y n) (fun z => F (prepend x z))) := by
  rw [paths, total_flat]
  apply total_eq
  intro y _
  rw [total_map]
namespace Rows
variable (R : Rows X P row M)
include R
theorem valid {x : V} (hx : x ∈ X) {n : Nat} {path : Nat → V}
    (h : path ∈ paths row x n) (t : Nat) : path t ∈ X := by
  induction n generalizing x path t with
  | zero =>
    rw [paths, List.mem_singleton] at h
    rw [h]
    exact hx
  | succ n ih =>
    rw [paths, List.mem_flatMap] at h
    obtain ⟨y,hy,hyp⟩ := h
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hyp
    cases t with
    | zero => exact hx
    | succ t => exact ih (R.inside x hx y hy) hp t
theorem legal_step {x : V} (hx : x ∈ X) {n : Nat} {path : Nat → V}
    (h : path ∈ paths row x n) (t : Nat) (ht : t < n) :
    0 < P (path t) (path (t+1)) := by
  induction n generalizing x path t with
  | zero => omega
  | succ n ih =>
    rw [paths, List.mem_flatMap] at h
    obtain ⟨y,hy,hyp⟩ := h
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hyp
    cases t with
    | zero =>
      change 0 < P x (p 0)
      rw [paths_start hp]
      exact R.legal x hx y hy
    | succ t => exact ih (R.inside x hx y hy) hp t (by omega)
theorem endpoint (x : V) (hx : x ∈ X) (n : Nat) (g : V → Rat) :
    total (paths row x n) (fun path => g (path n)) =
      (M:Rat)^n * step X P n g x := by
  induction n generalizing x with
  | zero => simp [paths, step, Rat.pow_zero, Rat.one_mul, Rat.add_zero]
  | succ n ih =>
    rw [total_paths]
    have h : total (row x) (fun y => total (paths row y n) (fun z => g (prepend x z (n+1)))) =
        total (row x) (fun y => (M:Rat)^n * step X P n g y) :=
      total_eq (fun y hy => ih y (R.inside x hx y hy))
    rw [h, scale, R.law x hx, step, Rat.pow_succ, Rat.mul_assoc]
theorem joint (x : V) (hx : x ∈ X) (n t : Nat) (ht : t ≤ n) (f g : V → Rat) :
    total (paths row x n) (fun path => f (path t) * g (path n)) =
      (M:Rat)^n * step X P t (fun v => f v * step X P (n-t) g v) x := by
  induction t generalizing n x with
  | zero =>
    have h : total (paths row x n) (fun path => f (path 0) * g (path n)) =
        total (paths row x n) (fun path => f x * g (path n)) := by
      apply total_eq
      intro path hp
      rw [paths_start hp]
    rw [h, scale, R.endpoint x hx, step, Nat.sub_zero]
    grind
  | succ t ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [total_paths]
      have h : total (row x) (fun y => total (paths row y n)
          (fun z => f (prepend x z (t+1)) * g (prepend x z (n+1)))) =
          total (row x) (fun y => (M:Rat)^n *
            step X P t (fun v => f v * step X P (n-t) g v) y) :=
        total_eq (fun y hy => ih y (R.inside x hx y hy) n (by omega))
      rw [h, scale, R.law x hx, Nat.succ_sub_succ_eq_sub, Rat.pow_succ, Rat.mul_assoc]
      rfl
end Rows
end Routes
-- TrajectorySamples
namespace Routes.Terminals
variable {V : Type} {I : List Nat} {X : List V} {P : V → V → Rat}
    {b C : Rat} (R : Terminals I X b C)
def origin (x : Nat → V) := R.label (x 0)
def destination (T : Nat) (x : Nat → V) := (R.label (x (2*T))).getD 0
def samples (row : V → List V) (T i : Nat) : List (Nat → V) :=
  ((R.block i).flatMap fun x => paths row x (2*T)).filter
    fun z => (R.label (z (2*T))).isSome
theorem in_samples {row : V → List V} {T i : Nat} {z : Nat → V} :
    z ∈ R.samples row T i ↔
      (∃ x ∈ R.block i, z ∈ paths row x (2*T)) ∧ (R.label (z (2*T))).isSome = true := by
  rw [samples, List.mem_filter, List.mem_flatMap]
theorem starts (row : V → List V) (T : Nat) :
    ∀ i ∈ I, ∀ z ∈ R.samples row T i, R.origin z = some i := by
  intro i hi z hz
  obtain ⟨⟨x,hx,hz'⟩,_⟩ := (R.in_samples).mp hz
  rw [origin, paths_start hz', R.inside i hi x hx]
theorem finishes (row : V → List V) (T i : Nat) (z : Nat → V)
    (hz : z ∈ R.samples row T i) :
    R.label (z (2*T)) = some (R.destination T z) := by
  have h := (R.in_samples.mp hz).2
  unfold destination
  cases he : R.label (z (2*T)) <;> simp_all
end Routes.Terminals
namespace Routes.Terminals
variable {V : Type} {I : List Nat} {X : List V} {P : V → V → Rat}
    {b C ρ p : Rat} {M T : Nat} {row : V → List V}
    (R : Terminals I X b C)
theorem sample_total (row : V → List V) (T i : Nat) (f : (Nat → V) → Rat) :
    total (R.samples row T i) f =
      total (R.block i) (fun x => total (paths row x (2*T))
        (fun z => f z * R.lift (fun _ => 1) (z (2*T)))) := by
  rw [samples, ← total_flat (R.block i) (fun x => paths row x (2*T))]
  generalize (R.block i).flatMap (fun x => paths row x (2*T)) = L
  induction L with
  | nil => simp
  | cons z L ih =>
    rw [List.filter_cons, total_cons]
    cases h : R.label (z (2*T)) <;>
      simp [lift, h, ih, Rat.mul_zero, Rat.mul_one, Rat.zero_add] at *
theorem sample_size [DecidableEq V] (A : Rows X P row M) (M₀ : Walk X P ρ)
    (hp : 0 < p) (late : R.Late P T p) (i : Nat) (hi : i ∈ I) :
    ((R.samples row T i).length : Rat) = (M:Rat)^(2*T) * (R.chain M₀ hp late).z i := by
  have h := R.sample_total row T i (fun _ => 1)
  simp only [const, Rat.mul_one, Rat.one_mul] at h
  rw [h]
  change _ = _ * total I (R.weight (transition X P (2*T)) i)
  rw [R.weight_row, ← scale]
  apply total_eq
  intro x hx
  rw [A.endpoint x (R.member hi hx), M₀.transition_act _ _ x (R.member hi hx)]
theorem samples_ne [DecidableEq V] (A : Rows X P row M) (M₀ : Walk X P ρ)
    (hp : 0 < p) (late : R.Late P T p) : ∀ i ∈ I, R.samples row T i ≠ [] := by
  intro i hi
  have hpos : ∀ n : Nat, 0 < (M:Rat)^n := by
    intro n
    induction n with
    | zero => rw [Rat.pow_zero]; decide
    | succ n ih => rw [Rat.pow_succ]; exact Rat.mul_pos ih (Rat.natCast_pos.mpr A.positive)
  apply List.length_pos_iff.mp
  apply Rat.natCast_pos.mp
  rw [R.sample_size A M₀ hp late i hi]
  exact Rat.mul_pos (hpos _) ((R.chain M₀ hp late).z_pos hi)
end Routes.Terminals
-- RowLaw
namespace RowLaw
open Routes
variable {α : Type}
def weights (origin : α → Option Nat) (samples : Nat → List α)
    (i : Nat) (x : α) : Rat :=
  if origin x = some i then ((samples i).length : Rat)⁻¹ else 0
theorem weights_nn (origin : α → Option Nat) (samples : Nat → List α)
    (i : Nat) (h : samples i ≠ []) (x : α) : 0 ≤ weights origin samples i x := by
  have hpos := Rat.natCast_pos.mpr (List.length_pos_iff.mpr h)
  unfold weights
  split
  · exact Rat.le_of_lt (Rat.inv_pos.mpr hpos)
  · exact Rat.le_refl
variable {I : List Nat} {origin : α → Option Nat} {samples : Nat → List α}
theorem average (hn : I.Nodup)
    (starts : ∀ i ∈ I, ∀ x ∈ samples i, origin x = some i)
    (i : Nat) (hi : i ∈ I) (f : α → Rat) :
    total (I.flatMap samples) (fun x => weights origin samples i x * f x) =
      total (samples i) f / (samples i).length := by
  rw [total_flat]
  have eq : ∀ j ∈ I, total (samples j) (fun x => weights origin samples i x * f x) =
      if i = j then total (samples j) f / (samples j).length else 0 := by
    intro j hj
    by_cases h : i = j
    · subst j
      rw [if_pos rfl, Rat.div_def, Rat.mul_comm, ← scale]
      apply total_eq
      intro x hx
      simp [weights, starts i hi x hx]
    · rw [if_neg h]
      have e : total (samples j) (fun x => weights origin samples i x * f x) =
          total (samples j) (fun _ => 0) := by
        apply total_eq
        intro x hx
        simp [weights, starts j hj x hx, Ne.symm h, Rat.zero_mul]
      rw [e, const, Rat.mul_zero]
  rw [total_eq eq, RouteEvents.focus I hn i (fun j => total (samples j) f / (samples j).length),
    if_pos hi]
theorem norm (hn : I.Nodup)
    (starts : ∀ i ∈ I, ∀ x ∈ samples i, origin x = some i)
    (hne : ∀ i ∈ I, samples i ≠ []) (i : Nat) (hi : i ∈ I) :
    total (I.flatMap samples) (weights origin samples i) = 1 := by
  have a := average hn starts i hi (fun _ => 1)
  simp only [Rat.mul_one, const] at a
  rw [a, Rat.div_def, Rat.mul_inv_cancel _ (Rat.ne_of_gt
    (Rat.natCast_pos.mpr (List.length_pos_iff.mpr (hne i hi))))]
theorem event_prob (hn : I.Nodup)
    (starts : ∀ i ∈ I, ∀ x ∈ samples i, origin x = some i)
    (i : Nat) (hi : i ∈ I) (f : α → Prop) :
    prob (I.flatMap samples) (weights origin samples i) f =
      total (samples i) (fun x => pay 1 (f x)) / (samples i).length := by
  rw [← average hn starts i hi]
  apply total_eq
  intro x _
  unfold pay
  split <;> simp [Rat.mul_zero, Rat.mul_one]
theorem count_mass (X : List α) (f : α → Bool) :
    total X (fun x => pay 1 (f x = true)) = SourceLLL.mass f X := by
  induction X with
  | nil => rfl
  | cons x X ih =>
    rw [total_cons, SourceLLL.mass, ih]
    cases h : f x <;> simp [pay]
theorem full_mass (X : List α) :
    SourceLLL.mass (fun _ => true) X = X.length := by
  rw [← count_mass]
  simp only [pay, ↓reduceIte, const, Rat.mul_one]
theorem law (hn : I.Nodup) (hne : ∀ i ∈ I, samples i ≠ [])
    (starts : ∀ i ∈ I, ∀ x ∈ samples i, origin x = some i) :
    RouteEvents.OneLaw samples I (I.flatMap samples) (weights origin samples) := by
  intro i hi f
  rw [event_prob hn starts i hi, count_mass, full_mass,
    Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr (List.length_pos_iff.mpr (hne i hi))))]
end RowLaw
-- TrajectoryBridge
namespace Routes.Terminals
variable {V : Type} [DecidableEq V] {I : List Nat} {X : List V} {P : V → V → Rat}
    {b C ρ p : Rat} {M T : Nat} {row : V → List V}
    (R : Terminals I X b C)
def allPaths (row : V → List V) (T : Nat) := I.flatMap (R.samples row T)
def pathWeight (row : V → List V) (T : Nat) := RowLaw.weights R.origin (R.samples row T)
def reaching (P : V → V → Rat) (t : Nat) := step X P t (R.lift fun _ => 1)
omit [DecidableEq V] in
theorem reaching_bound (M₀ : Walk X P ρ) (t : Nat) (x : V) (hx : x ∈ X) :
    0 ≤ R.reaching P t x ∧ R.reaching P t x ≤ 1 := by
  refine M₀.propagated t ?_ x hx
  intro v _
  cases h : R.label v <;> simp [lift, h] <;> grind
theorem reaching_sum (M₀ : Walk X P ρ) (t : Nat) (x : V) (hx : x ∈ X) :
    R.reaching P t x = total (I.flatMap R.block) (transition X P t x) := by
  rw [reaching, ← M₀.transition_act _ _ x hx, R.indicator]
theorem path_law (A : Rows X P row M) (M₀ : Walk X P ρ)
    (hp : 0 < p) (late : R.Late P T p) (hn : I.Nodup) :
    RouteEvents.OneLaw (R.samples row T) I (R.allPaths row T) (R.pathWeight row T) :=
  RowLaw.law hn (R.samples_ne A M₀ hp late) (R.starts row T)
theorem bridge_formula (A : Rows X P row M) (M₀ : Walk X P ρ)
    (hp : 0 < p) (late : R.Late P T p) (hn : I.Nodup)
    (i : Nat) (hi : i ∈ I) (t : Nat) (ht : t ≤ 2*T) (B : V → Prop) :
    prob (R.allPaths row T) (R.pathWeight row T i) (fun z => B (z t)) *
      (R.chain M₀ hp late).z i =
      total (R.block i) (step X P t (fun v => pay 1 (B v) * R.reaching P (2*T-t) v)) := by
  let f := fun v => pay 1 (B v)
  let W := (M:Rat)^(2*T)
  let z := (R.chain M₀ hp late).z i
  let a := total (R.block i) (step X P t (fun v => f v * R.reaching P (2*T-t) v))
  have num : total (R.samples row T i) (fun x => f (x t)) = W * a := by
    rw [R.sample_total]
    unfold a
    rw [← scale]
    apply total_eq
    intro x hx
    exact A.joint x (R.member hi hx) _ t ht f _
  rw [allPaths, pathWeight, RowLaw.event_prob hn (R.starts row T) i hi]
  change total (R.samples row T i) (fun x => f (x t)) / _ * z = a
  rw [num]
  have nz : ((R.samples row T i).length : Rat) ≠ 0 :=
    Rat.ne_of_gt (Rat.natCast_pos.mpr
      (List.length_pos_iff.mpr (R.samples_ne A M₀ hp late i hi)))
  rw [R.sample_size A M₀ hp late i hi] at nz ⊢
  change W * a / (W * z) * z = a
  have e := Rat.div_mul_cancel (a:=W*a) (b:=W*z) nz
  have eq : (W*a/(W*z)*z) * (W*z) = a * (W*z) := by
    rw [Rat.mul_assoc, Rat.mul_comm z (W*z), ← Rat.mul_assoc, e]
    grind
  exact (Rat.mul_div_cancel nz).symm.trans
    ((congrArg (fun x => x/(W*z)) eq).trans (Rat.mul_div_cancel nz))
def forward (P : V → V → Rat) (t : Nat) (v : V) (i : Nat) :=
  if v ∈ X then total (R.block i) (transition X P t v) else 0
def backward (P : V → V → Rat) (T t : Nat) (v : V) :=
  if v ∈ X then R.reaching P (2*T-t) v else 0
theorem forward_sum (M₀ : Walk X P ρ) (t : Nat) (v : V) :
    total I (R.forward P t v) = if v ∈ X then R.reaching P t v else 0 := by
  unfold forward
  by_cases hv : v ∈ X
  · simp only [hv, ↓reduceIte, R.reaching_sum M₀ t v hv, total_flat]
  · simp only [hv, ↓reduceIte, const, Rat.mul_zero]
theorem factor_vertex (A : Rows X P row M) (M₀ : Walk X P ρ)
    (hp : 0 < p) (late : R.Late P T p) (hn : I.Nodup)
    (t : Nat) (ht : t ≤ 2*T) (v : V) (i : Nat) (hi : i ∈ I) :
    prob (R.allPaths row T) (R.pathWeight row T i) (fun z => z t = v) *
      (R.chain M₀ hp late).z i =
      R.forward P t v i * R.backward P T t v := by
  rw [R.bridge_formula A M₀ hp late hn i hi t ht (fun y => y = v)]
  by_cases hv : v ∈ X
  · rw [forward, backward, if_pos hv, if_pos hv, ← mul]
    apply total_eq
    intro x hx
    rw [← M₀.transition_act t _ x (R.member hi hx), act]
    rw [← eval_spike v hv M₀.simple
      (fun u => transition X P t u x * R.reaching P (2*T-t) u)]
    apply total_eq
    intro y hy
    rw [M₀.transition_symmetric t x (R.member hi hx) y hy]
    by_cases h : y = v <;> simp [h, pay, spike, Rat.mul_one, Rat.one_mul, Rat.zero_mul, Rat.mul_zero]
  · rw [forward, if_neg hv, Rat.zero_mul]
    have hz : ∀ x ∈ R.block i,
        step X P t (fun y => pay 1 (y = v) * R.reaching P (2*T-t) y) x = 0 := by
      intro x hx
      rw [← M₀.transition_act t _ x (R.member hi hx), act]
      have e : ∀ y ∈ X,
          transition X P t x y * (pay 1 (y=v) * R.reaching P (2*T-t) y) = 0 := by
        intro y hy
        have neq : y ≠ v := fun h => hv (h ▸ hy)
        simp [pay, neq, Rat.zero_mul, Rat.mul_zero]
      rw [total_eq (g:=fun _ => 0) e, const, Rat.mul_zero]
    rw [total_eq (g:=fun _ => 0) hz, const, Rat.mul_zero]
def trajectoryBridge (A : Rows X P row M) (M₀ : Walk X P ρ) (hp : 0 < p)
    (late : R.Late P T p) (hn : I.Nodup) :
    Bridge I (List.range (2*T+1)) (R.allPaths row T) (R.pathWeight row T)
      (fun _ x t => x t) b p where
  z := (R.chain M₀ hp late).z
  left := R.forward P
  right := R.backward P T
  hb := R.hb
  hp := hp
  nonnegative := fun i hi x _ => RowLaw.weights_nn _ _ i (R.samples_ne A M₀ hp late i hi) x
  normalize := RowLaw.norm hn (R.starts row T) (R.samples_ne A M₀ hp late)
  denominator := by
    intro i hi
    have h := Rat.mul_le_mul_of_nonneg_left (R.sizes i hi).1 (Rat.le_of_lt hp)
    rw [Rat.mul_comm b]
    exact Rat.le_trans h ((R.chain M₀ hp late).lower i hi)
  factor := fun t ht => R.factor_vertex A M₀ hp late hn t
    (Nat.le_of_lt_succ (List.mem_range.mp ht))
  left_nonnegative := by
    intro t _ v
    rw [R.forward_sum M₀ t]
    split
    · exact (R.reaching_bound M₀ _ _ (by assumption)).1
    · exact Rat.le_refl
  left_bound := by
    intro t _ v
    rw [R.forward_sum M₀ t]
    split
    · exact (R.reaching_bound M₀ _ _ (by assumption)).2
    · decide
  right_nonnegative := by
    intro t _ v
    rw [backward]
    split
    · exact (R.reaching_bound M₀ _ _ (by assumption)).1
    · exact Rat.le_refl
  right_bound := by
    intro t _ v
    rw [backward]
    split
    · exact (R.reaching_bound M₀ _ _ (by assumption)).2
    · decide
  late := by
    intro t _ v
    rw [R.forward_sum M₀ t, backward]
    by_cases hv : v ∈ X
    · rw [if_pos hv, if_pos hv, R.reaching_sum M₀ _ v hv, R.reaching_sum M₀ _ v hv]
      by_cases ht : T ≤ t
      · exact Or.inl (R.late_all M₀ late t ht v hv).2
      · exact Or.inr (R.late_all M₀ late _ (by omega) v hv).2
    · rw [if_neg hv]
      left
      grind
end Routes.Terminals
-- Balls
namespace Balls
open Routes
variable {V : Type} [DecidableEq V] {A : List V} {P : V → V → Rat} {ρ : Rat}
def ball (A : List V) (P : V → V → Rat) (t : Nat) (x : V) :=
  A.filter (fun y => decide (0 < transition A P t x y))
theorem mem_ball {x y : V} {t : Nat} :
    y ∈ ball A P t x ↔ y ∈ A ∧ 0 < transition A P t x y := by
  simp [ball]
private theorem pos_le {a b : Rat} (h : 0 < a) (j : a ≤ b) : 0 < b := by grind
omit [DecidableEq V] in
private theorem witness {L : List V} {f : V → Rat}
    (h : total L f ≠ 0) (hn : ∀ v ∈ L, 0 ≤ f v) : ∃ v ∈ L, 0 < f v := by
  by_cases e : ∃ v ∈ L, 0 < f v
  · exact e
  · have z : ∀ v ∈ L, f v = 0 := by
      intro v hv
      have hh : ¬0 < f v := fun h => e ⟨v,hv,h⟩
      have := hn v hv
      grind
    rw [total_eq (g:=fun _ => 0) z, const, Rat.mul_zero] at h
    contradiction
omit [DecidableEq V] in
private theorem flat_cap {S : List V} {F : V → List V} {B : Nat}
    (h : ∀ x ∈ S, (F x).length ≤ B) : (S.flatMap F).length ≤ S.length * B := by
  induction S with
  | nil => simp
  | cons x S ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add (ih (fun y hy => h y (.tail x hy))) (h x (by simp))
omit [DecidableEq V] in
theorem indexed_partition {G : V → V → Prop} {D b : Nat}
    (sym : ∀ x y, G x y → G y x)
    (deg : _root_.Blocks.DegreeBound G A D) (conn : _root_.Blocks.Connected G A)
    (hb : 0 < b) (many : b ≤ A.length) (nd : A.Nodup) :
    ∃ (I : List Nat) (U : Nat → List V), I.Nodup ∧ (I.flatMap U).Perm A ∧
      (∀ i ∈ I, _root_.Blocks.Connected G (U i)) ∧
      (∀ i ∈ I, b ≤ (U i).length ∧ (U i).length ≤ (D+1)*b) := by
  obtain ⟨L,perm,_,good⟩ := _root_.Blocks.connectedPartition sym deg conn hb many nd
  let I := List.range L.length
  let U := fun i : Nat => (L[i]?).getD []
  have idx : I.map U = L := by
    apply List.ext_getElem (by simp [I])
    intro i _hi hi
    rw [List.getElem_map]
    simp [I, U, List.getElem?_eq_getElem hi]
  have hU : ∀ i ∈ I, U i ∈ L := by
    intro i hi
    rw [← idx]
    exact List.mem_map.mpr ⟨i,hi,rfl⟩
  refine ⟨I,U,List.nodup_range,?_,fun i hi => (good _ (hU i hi)).1,?_⟩
  · rw [List.flatMap_def, idx]
    exact perm
  · intro i hi
    obtain ⟨_,lo,up⟩ := good _ (hU i hi)
    have eq := Nat.mul_succ (D+1) (b-1)
    rw [show (b-1).succ = b by omega] at eq
    exact ⟨lo, by omega⟩
variable (M : Walk A P ρ)
include M
theorem split_step {x y : V} (hx : x ∈ A) (t : Nat) :
    0 < transition A P (t+1) x y ↔
      ∃ z ∈ A, 0 < P x z ∧ 0 < transition A P t z y := by
  have eq : transition A P (t+1) x y =
      total A (fun z => P x z * transition A P t z y) := rfl
  have nn : ∀ z ∈ A, 0 ≤ P x z * transition A P t z y :=
    fun z hz => Rat.mul_nonneg (M.nonnegative x hx z hz) (M.transition_nonnegative _ _ hz _)
  rw [eq]
  constructor
  · intro h
    obtain ⟨z,hz,hp⟩ := witness (Rat.ne_of_gt h) nn
    refine ⟨z,hz,?_,?_⟩
    · have := M.nonnegative x hx z hz
      by_cases he : P x z = 0
      · rw [he, Rat.zero_mul] at hp; grind
      · grind
    · have := M.transition_nonnegative t z hz y
      by_cases he : transition A P t z y = 0
      · rw [he, Rat.mul_zero] at hp; grind
      · grind
  · rintro ⟨z,hz,h₁,h₂⟩
    exact pos_le (Rat.mul_pos h₁ h₂) (one_term hz nn)
theorem volume {C : Nat} (support : ∀ x ∈ A, A.countP (fun y => decide (0 < P x y)) ≤ C)
    (t : Nat) (x : V) (hx : x ∈ A) : (ball A P t x).length ≤ C^t := by
  have nd (t : Nat) (x : V) : (ball A P t x).Nodup := M.simple.sublist List.filter_sublist
  induction t generalizing x with
  | zero =>
    rw [Nat.pow_zero]
    apply (nd 0 x).length_le_of_subset (l₂:=[x])
    intro y hy
    have h := (mem_ball.mp hy).2
    change (0:Rat) < spike y x at h
    by_cases e : x = y
    · simp [e]
    · simp [spike, e] at h
  | succ t ih =>
    let N := A.filter (fun z => decide (0 < P x z))
    have hN : N.length ≤ C := by rw [← List.countP_eq_length_filter]; exact support x hx
    have sub : ball A P (t+1) x ⊆ N.flatMap (ball A P t) := by
      intro y hy
      obtain ⟨hy,hpos⟩ := mem_ball.mp hy
      obtain ⟨z,hz,hp,hzy⟩ := (split_step M hx t).mp hpos
      exact List.mem_flatMap.mpr ⟨z,List.mem_filter.mpr ⟨hz,decide_eq_true hp⟩,
        mem_ball.mpr ⟨hy,hzy⟩⟩
    refine Nat.le_trans ((nd _ _).length_le_of_subset sub) (Nat.le_trans
      (flat_cap (B:=C^t) (fun z hz => ih z (List.mem_filter.mp hz).1)) ?_)
    rw [Nat.pow_succ, Nat.mul_comm (C^t)]
    exact Nat.mul_le_mul_right _ hN
theorem concatenate {x z y : V} {s t : Nat} (hx : x ∈ A) (hz : z ∈ A)
    (h₁ : 0 < transition A P s x z) (h₂ : 0 < transition A P t z y) :
    0 < transition A P (s+t) x y := by
  have eq : transition A P (s+t) x y =
      total A (fun w => transition A P s x w * transition A P t w y) := by
    rw [Nat.add_comm, transition, step_add, ← M.transition_act s _ x hx]
    rfl
  rw [eq]
  exact pos_le (Rat.mul_pos h₁ h₂) (one_term hz (fun w hw =>
    Rat.mul_nonneg (M.transition_nonnegative s x hx w) (M.transition_nonnegative t w hw y)))
theorem stationary (loops : ∀ v ∈ A, 0 < P v v)
    (t : Nat) (x : V) (hx : x ∈ A) : 0 < transition A P t x x := by
  induction t with
  | zero =>
    change (0:Rat) < spike x x
    simp [spike] <;> decide
  | succ t ih => exact (split_step M hx t).mpr ⟨x,hx,loops x hx,ih⟩
omit M in
def weight (A : List V) (P : V → V → Rat) (U : Nat → List V) (T : Nat)
    (v : V) (i : Nat) := total (U i) (transition A P T v)
def touches (A : List V) (P : V → V → Rat) (U : Nat → List V) (r : Nat)
    (z : V) (i : Nat) := (U i).any (fun x => decide (0 < transition A P r z x))
def conflict (A : List V) (P : V → V → Rat) (U : Nat → List V) (r i j : Nat) :=
  decide (i=j) || A.any (fun z => touches A P U r z i && touches A P U r z j)
omit M in
theorem conflict_symm (U : Nat → List V) (r i j : Nat) :
    conflict A P U r i j = conflict A P U r j i := by
  unfold conflict
  rw [show decide (i=j) = decide (j=i) by simp [eq_comm]]
  congr 1
  exact congrArg (List.any A) (funext fun z => Bool.and_comm _ _)
omit M [DecidableEq V] in
private theorem inside {I : List Nat} {U : Nat → List V}
    (part : (I.flatMap U).Perm A) {i : Nat} (hi : i ∈ I) {x : V} (hx : x ∈ U i) :
    x ∈ A := part.mem_iff.mp (List.mem_flatMap.mpr ⟨i,hi,hx⟩)
omit M [DecidableEq V] in
private theorem block_count (I : List Nat) (U : Nat → List V) (q : Nat → Bool)
    (f : V → Bool) (hit : ∀ i ∈ I, q i = true → ∃ x ∈ U i, f x = true) :
    I.countP q ≤ (I.flatMap U).countP f := by
  induction I with
  | nil => exact Nat.le_refl _
  | cons i I ih =>
    rw [List.countP_cons, List.flatMap_cons, List.countP_append, Nat.add_comm]
    apply Nat.add_le_add _ (ih (fun j hj => hit j (.tail i hj)))
    by_cases h : q i = true
    · rw [if_pos h]
      exact List.countP_pos_iff.mpr (hit i (by simp) h)
    · simp [h]
private theorem near_blocks {I : List Nat} {U : Nat → List V}
    (part : (I.flatMap U).Perm A) (q : Nat → Bool) (L : List V)
    (hit : ∀ i ∈ I, q i = true → ∃ x ∈ U i, x ∈ L) : I.countP q ≤ L.length := by
  have h := block_count I U q (fun x => decide (x ∈ L)) (by simpa using hit)
  rw [List.Perm.countP_eq _ part, List.countP_eq_length_filter (l:=A)] at h
  exact Nat.le_trans h ((M.simple.sublist List.filter_sublist).length_le_of_subset
    (fun _ hx => of_decide_eq_true (List.mem_filter.mp hx).2))
theorem ball_union {C : Nat} (support : ∀ v ∈ A, A.countP (fun y => decide (0 < P v y)) ≤ C)
    (t : Nat) (S : List V) (hS : S ⊆ A) :
    (S.flatMap (ball A P t)).length ≤ S.length * C^t :=
  flat_cap (fun x hx => volume M support t x (hS hx))
theorem degree {I : List Nat} {U : Nat → List V} {C b : Nat} (r : Nat)
    (part : (I.flatMap U).Perm A)
    (size : ∀ i ∈ I, b ≤ (U i).length ∧ (U i).length ≤ C*b)
    (hb : 0 < b) (support : ∀ v ∈ A, A.countP (fun y => decide (0 < P v y)) ≤ C)
    (loops : ∀ v ∈ A, 0 < P v v) (i : Nat) (hi : i ∈ I) :
    I.countP (conflict A P U r i) ≤ C*b*C^(2*r) := by
  have hs := ball_union M support (2*r) (U i) (fun _ => inside part hi)
  refine Nat.le_trans (near_blocks M part _ _ ?_)
    (Nat.le_trans hs (Nat.mul_le_mul_right _ (size i hi).2))
  intro j hj hc
  rcases Bool.or_eq_true_iff.mp hc with eq|adj
  · have e := of_decide_eq_true eq
    subst j
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil (U i)
      (List.length_pos_iff.mp (Nat.lt_of_lt_of_le hb (size i hi).1))
    have ha := inside part hi hx
    exact ⟨x,hx,List.mem_flatMap.mpr ⟨x,hx,mem_ball.mpr ⟨ha,stationary M loops _ x ha⟩⟩⟩
  · obtain ⟨z,hz,hboth⟩ := List.any_eq_true.mp adj
    obtain ⟨l,r'⟩ := Bool.and_eq_true_iff.mp hboth
    obtain ⟨x,hx,hzx⟩ := List.any_eq_true.mp l
    obtain ⟨y,hy,hzy⟩ := List.any_eq_true.mp r'
    have ha := inside part hi hx
    have hy' := inside part hj hy
    have p : 0 < transition A P r x z := by
      rw [M.transition_symmetric r x ha z hz]
      exact of_decide_eq_true hzx
    refine ⟨y,hy,List.mem_flatMap.mpr ⟨x,hx,mem_ball.mpr ⟨hy',?_⟩⟩⟩
    rw [show 2*r = r+r by omega]
    exact concatenate M ha hz p (of_decide_eq_true hzy)
theorem rows {I : List Nat} {U : Nat → List V} {C : Nat} (T : Nat)
    (part : (I.flatMap U).Perm A)
    (support : ∀ v ∈ A, A.countP (fun y => decide (0 < P v y)) ≤ C)
    (v : V) (hv : v ∈ A) :
    I.countP (fun i => decide (weight A P U T v i ≠ 0)) ≤ C^T := by
  refine Nat.le_trans (near_blocks M part _ _ ?_) (volume M support T v hv)
  intro i hi hw
  obtain ⟨x,hx,hp⟩ := witness (L:=U i) (f:=transition A P T v) (of_decide_eq_true hw)
    (fun y _ => M.transition_nonnegative T v hv y)
  exact ⟨x,hx,mem_ball.mpr ⟨inside part hi hx,hp⟩⟩
theorem cols {I : List Nat} {U : Nat → List V} {C b : Nat} (T : Nat)
    (part : (I.flatMap U).Perm A)
    (size : ∀ i ∈ I, b ≤ (U i).length ∧ (U i).length ≤ C*b)
    (support : ∀ v ∈ A, A.countP (fun y => decide (0 < P v y)) ≤ C)
    (i : Nat) (hi : i ∈ I) :
    A.countP (fun v => decide (weight A P U T v i ≠ 0)) ≤ C*b*C^T := by
  have hs := ball_union M support T (U i) (fun _ => inside part hi)
  rw [List.countP_eq_length_filter]
  refine Nat.le_trans ((M.simple.sublist List.filter_sublist).length_le_of_subset ?_)
    (Nat.le_trans hs (Nat.mul_le_mul_right _ (size i hi).2))
  intro v hv
  obtain ⟨hv,hh⟩ := List.mem_filter.mp hv
  obtain ⟨x,hx,hp⟩ := witness (L:=U i) (f:=transition A P T v) (of_decide_eq_true hh)
    (fun y _ => M.transition_nonnegative T v hv y)
  rw [M.transition_symmetric T v hv x (inside part hi hx)] at hp
  exact List.mem_flatMap.mpr ⟨x,hx,mem_ball.mpr ⟨hv,hp⟩⟩
theorem normalized {I : List Nat} {U : Nat → List V} (T : Nat)
    (part : (I.flatMap U).Perm A) (v : V) (hv : v ∈ A) :
    total I (weight A P U T v) = 1 := by
  have h := M.propagated (f:=fun _ => 1) (a:=1) (b:=1) T
    (fun x _ => ⟨Rat.le_refl,Rat.le_refl⟩) v hv
  rw [← M.transition_act T _ v hv] at h
  simp only [act, Rat.mul_one] at h
  unfold weight
  rw [← total_flat, total_perm part]
  grind
theorem cap {I : List Nat} {U : Nat → List V} {C b : Nat} (T B : Nat)
    (part : (I.flatMap U).Perm A)
    (size : ∀ i ∈ I, b ≤ (U i).length ∧ (U i).length ≤ C*b)
    (large : (b:Rat)^B ≤ (A.length:Rat)) (mix : ρ^T * (b:Rat)^B ≤ 1)
    (v : V) (hv : v ∈ A) (i : Nat) (hi : i ∈ I) :
    weight A P U T v i * (b:Rat)^B ≤ 2*(C:Rat)*(b:Rat) := by
  have hN : 0 < (A.length:Rat) :=
    Rat.natCast_pos.mpr (List.length_pos_iff.mpr (by intro e; rw [e] at hv; simp at hv))
  have hq : 0 ≤ 1/(A.length:Rat) := by
    rw [Rat.div_def, Rat.one_mul]
    exact Rat.le_of_lt (Rat.inv_pos.mpr hN)
  have hs := Rat.mul_le_mul_of_nonneg_left large hq
  rw [Rat.div_mul_cancel (Rat.ne_of_gt hN)] at hs
  have h₁ := Rat.mul_le_mul_of_nonneg_right
    (M.block_probability T v hv (U i) (fun _ => inside part hi))
    (Rat.pow_nonneg (n:=B) (Rat.natCast_nonneg (a:=b)))
  have h₂ := Rat.mul_le_mul_of_nonneg_left
    (show (1/(A.length:Rat)+ρ^T)*(b:Rat)^B ≤ 2 by rw [Rat.add_mul]; grind)
    (Rat.natCast_nonneg (a:=(U i).length))
  have h₃ := Rat.natCast_le_natCast.mpr (size i hi).2
  rw [Rat.natCast_mul] at h₃
  unfold weight
  grind
theorem bounds (I : List Nat) (U : Nat → List V) (C b r T B : Nat)
    (partition : (I.flatMap U).Perm A)
    (size : ∀ i ∈ I, b ≤ (U i).length ∧ (U i).length ≤ C*b)
    (hb : 0 < b) (support : ∀ v ∈ A, A.countP (fun y => decide (0 < P v y)) ≤ C)
    (loops : ∀ v ∈ A, 0 < P v v) (large : (b:Rat)^B ≤ (A.length:Rat))
    (mix : ρ^T * (b:Rat)^B ≤ 1) :
    (∀ i, conflict A P U r i i = true) ∧
    (∀ i j, conflict A P U r i j = conflict A P U r j i) ∧
    (∀ i ∈ I, I.countP (conflict A P U r i) ≤ C*b*C^(2*r)) ∧
    (∀ v ∈ A, ∀ i ∈ I, weight A P U T v i * (b:Rat)^B ≤ 2*(C:Rat)*(b:Rat)) ∧
    (∀ v ∈ A, total I (weight A P U T v) = 1) ∧
    (∀ v ∈ A, ∀ i ∈ I, 0 ≤ weight A P U T v i) ∧
    (∀ v ∈ A, I.countP (fun i => decide (weight A P U T v i ≠ 0)) ≤ C^T) ∧
    (∀ i ∈ I, A.countP (fun v => decide (weight A P U T v i ≠ 0)) ≤ C*b*C^T) :=
  ⟨fun i => by simp [conflict], conflict_symm U r,
   degree M r partition size hb support loops, cap M T B partition size large mix,
   normalized M T partition,
   fun v hv _ _ => nonneg (fun y _ => M.transition_nonnegative T v hv y),
   rows M T partition support, cols M T partition size support⟩
end Balls
-- PathSeparation
namespace Routes.Terminals
variable {V : Type} [DecidableEq V] {I : List Nat} {X : List V} {P : V → V → Rat}
    {b C ρ : Rat} {M : Nat} {row : V → List V}
    (R : Terminals I X b C)
omit [DecidableEq V] in
theorem labeled {v : V} (hv : v ∈ X) {j : Nat} (h : R.label v = some j) :
    j ∈ I ∧ v ∈ R.block j := by
  have he := R.cover.mem_iff.mp hv
  rcases List.mem_append.mp he with hin | hout
  · obtain ⟨k,hk,hv'⟩ := List.mem_flatMap.mp hin
    have e : k = j := Option.some.inj ((R.inside k hk v hv').symm.trans h)
    subst k
    exact ⟨hk,hv'⟩
  · rw [R.off v hout] at h
    contradiction
omit [DecidableEq V] in
theorem sample_inside (A : Rows X P row M) {T i : Nat} (hi : i ∈ I)
    {z : Nat → V} (hz : z ∈ R.samples row T i) (t : Nat) : z t ∈ X := by
  obtain ⟨⟨x,hx,hp⟩,_⟩ := R.in_samples.mp hz
  exact A.valid (R.member hi hx) hp t
omit [DecidableEq V] in
theorem sample_step (A : Rows X P row M) {T i : Nat} (hi : i ∈ I)
    {z : Nat → V} (hz : z ∈ R.samples row T i) (t : Nat) (ht : t < 2*T) :
    0 < P (z t) (z (t+1)) := by
  obtain ⟨⟨x,hx,hp⟩,_⟩ := R.in_samples.mp hz
  exact A.legal_step (R.member hi hx) hp t ht
theorem segment (A : Rows X P row M) (M₀ : Walk X P ρ)
    {T i : Nat} (hi : i ∈ I) {z : Nat → V} (hz : z ∈ R.samples row T i)
    (s t : Nat) (hst : s ≤ t) (ht : t ≤ 2*T) :
    0 < transition X P (t-s) (z s) (z t) := by
  induction hst with
  | refl =>
    rw [Nat.sub_self]
    change 0 < spike (z s) (z s)
    simp [spike] <;> decide
  | @step t hst ih =>
    have hstep : 0 < transition X P 1 (z t) (z (t+1)) := by
      exact (Balls.split_step M₀ (R.sample_inside A hi hz t) 0).mpr
        ⟨z (t+1),R.sample_inside A hi hz _,R.sample_step A hi hz t ht,
          by change 0 < spike (z (t+1)) (z (t+1)); simp [spike] <;> decide⟩
    change s ≤ t at hst
    rw [show t.succ-s = t-s+1 by omega]
    exact Balls.concatenate M₀ (R.sample_inside A hi hz s) (R.sample_inside A hi hz t)
      (ih (by omega)) hstep
theorem temporal_label (A : Rows X P row M) (M₀ : Walk X P ρ)
    (loops : ∀ v ∈ X, 0 < P v v) {r : Nat}
    (separated : ∀ x ∈ X, ∃ i ∈ I, ∀ j ∈ I, j ≠ i →
      ∀ y ∈ R.block j, transition X P r x y = 0)
    (T i : Nat) (hi : i ∈ I) (z : Nat → V) (hz : z ∈ R.samples row T i)
    (s t : Nat) (hst : s ≤ t) (ht : t ≤ 2*T) (hr : t-s ≤ r) (j k : Nat)
    (hj : R.label (z s) = some j) (hk : R.label (z t) = some k) : j = k := by
  have hs := R.sample_inside A hi hz s
  have ht' := R.sample_inside A hi hz t
  obtain ⟨hj',hsj⟩ := R.labeled hs hj
  obtain ⟨hk',htk⟩ := R.labeled ht' hk
  obtain ⟨a,_,ha⟩ := separated (z s) hs
  have eq₁ : j = a := by
    by_cases h : j = a
    · exact h
    exact False.elim ((Rat.ne_of_gt (Balls.stationary M₀ loops r _ hs)) (ha j hj' h _ hsj))
  have eq₂ : k = a := by
    by_cases h : k = a
    · exact h
    have hp := Balls.concatenate M₀ hs ht' (R.segment A M₀ hi hz s t hst ht)
      (Balls.stationary M₀ loops (r-(t-s)) _ ht')
    rw [Nat.add_sub_of_le hr] at hp
    exact False.elim ((Rat.ne_of_gt hp) (ha k hk' h _ htk))
  exact eq₁.trans eq₂.symm
end Routes.Terminals
-- TrajectoryClean
namespace Routes.Terminals
variable {V : Type} [DecidableEq V] {I : List Nat} {X : List V} {P : V → V → Rat}
    {b C ρ p : Rat} {M T r : Nat} {row : V → List V}
    (R : Terminals I X b C)
omit [DecidableEq V] in
theorem hit_indicator (v : V) :
    pay 1 ((R.label v).isSome = true) = R.lift (fun _ => 1) v := by
  cases h : R.label v <;> simp [pay, lift, h]
theorem visited (A : Rows X P row M) (M₀ : Walk X P ρ)
    (hp : 0 < p) (late : R.Late P T p) (hn : I.Nodup)
    (i : Nat) (hi : i ∈ I) (t : Nat) (ht : t ≤ 2*T)
    (L U : Rat) (hu : 0 ≤ U)
    (front : ∀ v ∈ X, R.reaching P t v ≤ L)
    (back : ∀ v ∈ X, R.reaching P (2*T-t) v ≤ U) :
    prob (R.allPaths row T) (R.pathWeight row T i)
      (fun z => (R.label (z t)).isSome = true) * (R.chain M₀ hp late).z i ≤
      (R.block i).length * (L * U) := by
  rw [R.bridge_formula A M₀ hp late hn i hi t ht (fun v => (R.label v).isSome = true)]
  simp only [R.hit_indicator]
  apply bound
  intro x hx
  have hv := R.member hi hx
  rw [← M₀.transition_act t _ x hv]
  apply Rat.le_trans _ (Rat.mul_le_mul_of_nonneg_right (front x hv) hu)
  conv => rhs; rw [reaching, ← M₀.transition_act t _ x hv]
  rw [act, act, ← mul]
  apply mono
  intro v h
  have nn : 0 ≤ R.lift (fun _ => 1) v := by
    cases e : R.label v <;> simp [lift, e] <;> grind
  rw [← Rat.mul_assoc]
  exact Rat.mul_le_mul_of_nonneg_left (back v h)
    (Rat.mul_nonneg (M₀.transition_nonnegative t _ hv v) nn)
include R in
omit [DecidableEq V] in
theorem beta_nonnegative (M₀ : Walk X P ρ) (r : Nat) :
    0 ≤ C*b*(1/(X.length:Rat)+ρ^r) := by
  have hc := R.hC
  have hx : 0 < (X.length : Rat) := by
    obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ R.nonempty
    have hbi := (R.sizes i hi).1
    have hb := R.hb
    have pos : 0 < ((R.block i).length:Rat) := by grind
    obtain ⟨x,hm⟩ := List.exists_mem_of_ne_nil _
      (List.length_pos_iff.mp (Rat.natCast_pos.mp pos))
    exact Rat.natCast_pos.mpr (List.length_pos_of_mem (R.member hi hm))
  rw [Rat.div_def, Rat.one_mul]
  exact Rat.mul_nonneg (Rat.mul_nonneg (by grind) (Rat.le_of_lt R.hb))
    (Rat.add_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr hx))
      (Rat.pow_nonneg (Rat.le_of_lt M₀.positive)))
def Sparse (P : V → V → Rat) (r : Nat) :=
  ∀ x ∈ X, ∃ i ∈ I, ∀ j ∈ I, j ≠ i →
    ∀ y ∈ R.block j, transition X P r x y = 0
theorem visit_middle (A : Rows X P row M) (M₀ : Walk X P ρ)
    (hp : 0 < p) (late : R.Late P T p) (hn : I.Nodup) (sep : R.Sparse P r)
    (i : Nat) (hi : i ∈ I) (t : Nat) (ht : t ≤ 2*T)
    (h1 : r ≤ t) (h2 : r ≤ 2*T-t) :
    prob (R.allPaths row T) (R.pathWeight row T i)
      (fun z => (R.label (z t)).isSome = true) ≤ 4 * (C*b*(1/X.length+ρ^r)) := by
  let β := C*b*(1/X.length+ρ^r)
  let B := R.chain M₀ hp late
  let q := prob (R.allPaths row T) (R.pathWeight row T i)
      (fun z => (R.label (z t)).isSome = true)
  have hβ : 0 ≤ β := R.beta_nonnegative M₀ r
  have small (s : Nat) (hs : r ≤ s) : ∀ v ∈ X, R.reaching P s v ≤ β := by
    intro v hv
    rw [R.reaching_sum M₀ s v hv]
    exact R.early_all M₀ hn sep s hs v hv
  have large (s : Nat) (hs : T ≤ s) : ∀ v ∈ X, R.reaching P s v ≤ 2*p := by
    intro v hv
    rw [R.reaching_sum M₀ s v hv]
    exact (R.late_all M₀ late s hs v hv).2
  have j : q * B.z i ≤ (R.block i).length * (β * (2*p)) := by
    by_cases hh : t ≤ T
    · exact R.visited A M₀ hp late hn i hi t ht β (2*p) (by grind)
        (small t h1) (large _ (by omega))
    · rw [Rat.mul_comm β (2*p)]
      exact R.visited A M₀ hp late hn i hi t ht (2*p) β hβ (large _ (by omega)) (small _ h2)
  have lo : p * ((R.block i).length:Rat) ≤ 2 * B.z i := B.lower i hi
  have aux := Rat.mul_le_mul_of_nonneg_right lo hβ
  apply Rat.le_of_mul_le_mul_right _ (B.z_pos hi)
  change q * B.z i ≤ 4 * β * B.z i
  grind
def Mid (T r t : Nat) (z : Nat → V) : Prop :=
  r ≤ t ∧ r ≤ 2*T-t ∧ (R.label (z t)).isSome = true
theorem middle_union (A : Rows X P row M) (M₀ : Walk X P ρ)
    (hp : 0 < p) (late : R.Late P T p) (hn : I.Nodup) (sep : R.Sparse P r)
    (i : Nat) (hi : i ∈ I) (B : (Nat → V) → Prop)
    (hB : ∀ z ∈ R.allPaths row T, B z → ∃ t ∈ List.range (2*T+1), R.Mid T r t z) :
    prob (R.allPaths row T) (R.pathWeight row T i) B ≤
      ((2*T+1:Nat):Rat) * (4 * (C*b*(1/X.length+ρ^r))) := by
  have hw := (R.trajectoryBridge A M₀ hp late hn).nonnegative i hi
  have hU := union (events:=R.Mid T r) hw hB
  refine Rat.le_trans hU ?_
  conv => rhs; rw [← (show (List.range (2*T+1)).length = 2*T+1 from List.length_range)]
  apply bound
  intro t ht
  have ht' := Nat.le_of_lt_succ (List.mem_range.mp ht)
  by_cases he : r ≤ t ∧ r ≤ 2*T-t
  · have e : R.Mid T r t = (fun z => (R.label (z t)).isSome = true) := by
      funext z
      simp [Mid, he.1, he.2]
    rw [e]
    exact R.visit_middle A M₀ hp late hn sep i hi t ht' he.1 he.2
  · have e : R.Mid T r t = (fun _ => False) := by
      funext z
      exact propext ⟨fun h => he ⟨h.1,h.2.1⟩, False.elim⟩
    rw [e]
    simp only [prob, pay, ↓reduceIte, const, Rat.mul_zero]
    exact Rat.mul_nonneg (by decide) (R.beta_nonnegative M₀ r)
theorem dirty_probability (A : Rows X P row M) (M₀ : Walk X P ρ)
    (loops : ∀ v ∈ X, 0 < P v v)
    (hp : 0 < p) (late : R.Late P T p) (hn : I.Nodup) (sep : R.Sparse P r)
    (hr : r ≤ T) (i : Nat) (hi : i ∈ I) :
    prob (R.allPaths row T) (R.pathWeight row T i)
      (fun z => ¬RouteEvents.IsClean (List.range (2*T+1)) T (fun x t => x t)
        R.label (R.destination T) i z) ≤
      ((2*T+1:Nat):Rat) * (4 * (C*b*(1/X.length+ρ^r))) := by
  let fail := fun (j : Nat) (z : Nat → V) =>
    ¬RouteEvents.IsClean (List.range (2*T+1)) T (fun x t => x t)
      R.label (R.destination T) j z
  let B := fun z => fail ((R.origin z).getD 0) z
  have eq : prob (R.allPaths row T) (R.pathWeight row T i) (fail i) =
      prob (R.allPaths row T) (R.pathWeight row T i) B := by
    rw [allPaths, pathWeight, RowLaw.event_prob hn (R.starts row T) i hi,
      RowLaw.event_prob hn (R.starts row T) i hi]
    congr 1
    apply total_eq
    intro z hz
    simp only [B, R.starts row T i hi z hz]
    rfl
  change prob _ _ (fail i) ≤ _
  rw [eq]
  apply R.middle_union A M₀ hp late hn sep i hi
  intro z hz hb
  obtain ⟨j,hj,hz⟩ := List.mem_flatMap.mp hz
  have hstart := R.starts row T j hj z hz
  have hend := R.finishes row T j z hz
  unfold B at hb
  rw [hstart] at hb
  apply Classical.byContradiction
  intro no
  apply hb
  intro t ht k hk
  have ht' := Nat.le_of_lt_succ (List.mem_range.mp ht)
  have notmid : ¬(r ≤ t ∧ r ≤ 2*T-t) := fun hm =>
    no ⟨t,ht,hm.1,hm.2,by rw [hk]; rfl⟩
  constructor
  · intro h
    exact (R.temporal_label A M₀ loops sep T j hj z hz 0 t (by omega) ht'
      (by omega) j k hstart hk).symm
  · intro h
    exact R.temporal_label A M₀ loops sep T j hj z hz t (2*T) ht' (by omega)
      (by omega) k (R.destination T z) hk hend
end Routes.Terminals
-- Host
namespace Routes.Terminals
variable {V : Type} [DecidableEq V] {I : List Nat} {X : List V} {P : V → V → Rat}
    {b C ρ : Rat} {M : Nat} {row : V → List V}
    (R : Terminals I X b C)
def reachableLabels (P : V → V → Rat) (T i : Nat) : List Nat :=
  ((R.block i).flatMap (Balls.ball X P (2*T))).filterMap R.label
def hostGraph (P : V → V → Rat) (T i : Nat) : List Nat :=
  if i ∈ I then I.filter (fun j => decide (j ≠ i ∧ j ∈ R.reachableLabels P T i)) else []
theorem host_mem (T i j : Nat) :
    j ∈ R.hostGraph P T i ↔ i ∈ I ∧ j ∈ I ∧ j ≠ i ∧
      ∃ x ∈ R.block i, ∃ y ∈ R.block j, 0 < transition X P (2*T) x y := by
  unfold hostGraph
  by_cases hi : i ∈ I
  · rw [if_pos hi, List.mem_filter]
    simp only [decide_eq_true_eq, reachableLabels, List.mem_filterMap]
    constructor
    · rintro ⟨hj,hne,y,hy,hl⟩
      obtain ⟨x,hx,hb⟩ := List.mem_flatMap.mp hy
      obtain ⟨hy',hp⟩ := Balls.mem_ball.mp hb
      exact ⟨hi,hj,hne,x,hx,y,(R.labeled hy' hl).2,hp⟩
    · rintro ⟨_,hj,hne,x,hx,y,hy,hp⟩
      exact ⟨hj,hne,y,List.mem_flatMap.mpr
        ⟨x,hx,Balls.mem_ball.mpr ⟨R.member hj hy,hp⟩⟩,R.inside _ hj _ hy⟩
  · simp [hi]
theorem host_symm (M₀ : Walk X P ρ) (T : Nat) :
    ∀ i j, j ∈ R.hostGraph P T i → i ∈ R.hostGraph P T j := by
  intro i j h
  obtain ⟨hi,hj,hne,x,hx,y,hy,hp⟩ := (R.host_mem T i j).mp h
  refine (R.host_mem T j i).mpr ⟨hj,hi,Ne.symm hne,y,hy,x,hx,?_⟩
  rw [M₀.transition_symmetric _ _ (R.member hj hy) _ (R.member hi hx)]
  exact hp
theorem host_degree (M₀ : Walk X P ρ) (nd : I.Nodup) {c b₀ : Nat}
    (support : ∀ x ∈ X, X.countP (fun y => decide (0 < P x y)) ≤ c)
    (sizes : ∀ i ∈ I, (R.block i).length ≤ c*b₀)
    (T : Nat) : ∀ i, (R.hostGraph P T i).length ≤ c*b₀*c^(2*T) := by
  intro i
  unfold hostGraph
  split
  · rename_i hi
    have h := Balls.ball_union M₀ support (2*T) (R.block i) (fun _ hx => R.member hi hx)
    have hn : (I.filter (fun j => decide (j ≠ i ∧ j ∈ R.reachableLabels P T i))).Nodup :=
      nd.sublist List.filter_sublist
    have hs : I.filter (fun j => decide (j ≠ i ∧ j ∈ R.reachableLabels P T i)) ⊆
        R.reachableLabels P T i := fun _ hj => (of_decide_eq_true (List.mem_filter.mp hj).2).2
    exact Nat.le_trans (hn.length_le_of_subset hs) (Nat.le_trans (List.length_filterMap_le _ _)
      (Nat.le_trans h (Nat.mul_le_mul_right _ (sizes i hi))))
  · simp
omit [DecidableEq V] in
theorem sample_start {T i : Nat} {z : Nat → V} (hz : z ∈ R.samples row T i) :
    z 0 ∈ R.block i := by
  obtain ⟨⟨x,hx,hp⟩,_⟩ := R.in_samples.mp hz
  rw [paths_start hp]
  exact hx
omit [DecidableEq V] in
theorem sample_finish (A : Rows X P row M) {T i : Nat} (hi : i ∈ I)
    {z : Nat → V} (hz : z ∈ R.samples row T i) :
    R.destination T z ∈ I ∧ z (2*T) ∈ R.block (R.destination T z) :=
  R.labeled (R.sample_inside A hi hz _) (R.finishes row T i z hz)
theorem host (A : Rows X P row M) (M₀ : Walk X P ρ) (T : Nat) :
    ∀ i ∈ I, ∀ z ∈ R.samples row T i,
      R.destination T z = i ∨ R.destination T z ∈ R.hostGraph P T i := by
  intro i hi z hz
  by_cases he : R.destination T z = i
  · exact Or.inl he
  obtain ⟨hj,hy⟩ := R.sample_finish A hi hz
  have h := R.segment A M₀ hi hz 0 (2*T) (Nat.zero_le _) (Nat.le_refl _)
  rw [Nat.sub_zero] at h
  exact Or.inr ((R.host_mem T _ _).mpr ⟨hi,hj,he,_,R.sample_start hz,_,hy,h⟩)
theorem host_spec {D b₀ : Nat} (R₀ : Terminals I X (b₀:Rat) ((D+1:Nat):Rat))
    (A : Rows X P row M) (M₀ : Walk X P ρ) (nd : I.Nodup)
    (support : ∀ x ∈ X, X.countP (fun y => decide (0 < P x y)) ≤ D+1) (T : Nat) :
    (∀ i j, j ∈ R₀.hostGraph P T i → i ∈ R₀.hostGraph P T j) ∧
    (∀ i, (R₀.hostGraph P T i).length ≤ (D+1)*b₀*(D+1)^(2*T)) ∧
    (∀ i ∈ I, ∀ z ∈ R₀.samples row T i,
      R₀.destination T z = i ∨ R₀.destination T z ∈ R₀.hostGraph P T i) := by
  refine ⟨R₀.host_symm M₀ T, R₀.host_degree M₀ nd support ?_ T, R₀.host A M₀ T⟩
  intro i hi
  apply Rat.natCast_le_natCast.mp
  rw [Rat.natCast_mul]
  exact (R₀.sizes i hi).2
end Routes.Terminals
-- Geometry
namespace Balls
open Routes
variable {V : Type} [DecidableEq V] {A : List V} {P : V → V → Rat} {ρ : Rat}
inductive Within (A : List V) (P : V → V → Rat) : Nat → V → V → Prop where
  | stay {t x} (hx : x ∈ A) : Within A P t x x
  | edge {t x z y} (hx : x ∈ A) (hz : z ∈ A) (different : x ≠ z)
      (step : 0 < P x z) (cont : Within A P t z y) : Within A P (t+1) x y
omit [DecidableEq V] in
theorem Within.longer {t u : Nat} {x y : V} (h : Within A P t x y) (htu : t ≤ u) :
    Within A P u x y := by
  have plus (k : Nat) : Within A P (t+k) x y := by
    clear htu
    induction h with
    | stay hx => exact .stay hx
    | edge hx hz ne s _ ih =>
      rw [Nat.succ_add]
      exact .edge hx hz ne s ih
  simpa [Nat.add_sub_of_le htu] using plus (u-t)
omit [DecidableEq V] in
theorem Within.path {t : Nat} {x y : V} {G : V → V → Prop}
    (h : Within A P t x y)
    (law : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → 0 < P a b → G a b) :
    _root_.Blocks.Path G A x y := by
  induction h with
  | stay hx => exact .refl hx
  | edge hx hz ne s _ ih => exact .trans (.edge hx hz (law _ hx _ hz ne s)) ih
omit [DecidableEq V] in
private theorem some_positive {L : List V} {f : V → Rat} (h : total L f ≠ 0)
    (nn : ∀ x ∈ L, 0 ≤ f x) : ∃ x ∈ L, 0 < f x := by
  by_cases e : ∃ x ∈ L, 0 < f x
  · exact e
  have h0 : ∀ x ∈ L, f x = 0 := by
    intro x hx
    have neg : ¬0 < f x := fun hp => e ⟨x,hx,hp⟩
    have := nn x hx
    grind
  rw [total_eq (g:=fun _ => 0) h0, const, Rat.mul_zero] at h
  contradiction
variable (M : Walk A P ρ)
include M
theorem support_iff (loops : ∀ v ∈ A, 0 < P v v) (t : Nat)
    (x : V) (hx : x ∈ A) (y : V) :
    0 < transition A P t x y ↔ Within A P t x y := by
  constructor
  · induction t generalizing x with
    | zero =>
      intro pos
      change (0:Rat) < spike y x at pos
      by_cases e : x = y
      · subst y; exact .stay hx
      · simp [spike,e] at pos
    | succ t ih =>
      intro pos
      obtain ⟨z,hz,step,h⟩ := (split_step M hx t).mp pos
      by_cases e : x = z
      · subst z
        exact (ih x hx h).longer (Nat.le_succ _)
      · exact .edge hx hz e step (ih z hz h)
  · intro h
    clear hx
    induction h with
    | stay hx => exact stationary M loops _ _ hx
    | edge hx hz _ step _ ih => exact (split_step M hx _).mpr ⟨_,hz,step,ih⟩
theorem midpoint {r : Nat} {x y : V} (hx : x ∈ A)
    (h : 0 < transition A P (2*r) x y) :
    ∃ z ∈ A, 0 < transition A P r z x ∧ 0 < transition A P r z y := by
  have e : transition A P (2*r) x y =
      total A (fun z => transition A P r x z * transition A P r z y) := by
    rw [show 2*r = r+r by omega, transition, step_add, ← M.transition_act r _ x hx]
    rfl
  rw [e] at h
  obtain ⟨z,hz,hpos⟩ := some_positive (Rat.ne_of_gt h) (fun z hz =>
    Rat.mul_nonneg (M.transition_nonnegative r x hx z) (M.transition_nonnegative r z hz y))
  refine ⟨z,hz,?_,?_⟩
  · rw [M.transition_symmetric r z hz x hx]
    have := M.transition_nonnegative r x hx z
    by_cases he : transition A P r x z = 0
    · rw [he,Rat.zero_mul] at hpos; grind
    · grind
  · have := M.transition_nonnegative r z hz y
    by_cases he : transition A P r z y = 0
    · rw [he,Rat.mul_zero] at hpos; grind
    · grind
theorem separated (loops : ∀ v ∈ A, 0 < P v v)
    {U : Nat → List V} {r i j : Nat} {x y : V}
    (off : conflict A P U r i j = false) (ha : x ∈ A) (hx : x ∈ U i) (hy : y ∈ U j) :
    ¬ Within A P (2*r) x y := by
  intro close
  obtain ⟨z,hz,h₁,h₂⟩ := midpoint M ha ((support_iff M loops _ x ha y).mpr close)
  have h : conflict A P U r i j = true := Bool.or_eq_true_iff.mpr (.inr
    (List.any_eq_true.mpr ⟨z,hz,Bool.and_eq_true_iff.mpr
    ⟨List.any_eq_true.mpr ⟨x,hx,decide_eq_true h₁⟩,
     List.any_eq_true.mpr ⟨y,hy,decide_eq_true h₂⟩⟩⟩))
  rw [off] at h
  contradiction
variable {K : List Nat} {b C p : Rat} (R : Terminals K A b C)
theorem dense (loops : ∀ v ∈ A, 0 < P v v) {T : Nat}
    (late : R.Late P T p) (hp : 0 < p) (v : V) (hv : v ∈ A) :
    ∃ i ∈ K, ∃ y ∈ R.block i, Within A P T v y := by
  have lp : 0 < p/2 := by
    rw [Rat.div_def]
    exact Rat.mul_pos hp (Rat.inv_pos.mpr (by decide))
  have lo := (late v hv).1
  have pos : total (K.flatMap R.block) (transition A P T v) ≠ 0 := by grind
  obtain ⟨y,hy,pr⟩ := some_positive pos (fun y _ => M.transition_nonnegative T v hv y)
  obtain ⟨i,hi,hyi⟩ := List.mem_flatMap.mp hy
  exact ⟨i,hi,y,hyi,(support_iff M loops _ _ hv _).mp pr⟩
theorem propagate_set {s t : Nat} {lo hi : Rat}
    (base : ∀ v ∈ A, lo ≤ total (K.flatMap R.block) (transition A P s v) ∧
      total (K.flatMap R.block) (transition A P s v) ≤ hi)
    (ht : s ≤ t) (v : V) (hv : v ∈ A) :
    lo ≤ total (K.flatMap R.block) (transition A P t v) ∧
      total (K.flatMap R.block) (transition A P t v) ≤ hi := by
  let f := R.lift (fun _ => 1)
  have h : ∀ x ∈ A, lo ≤ step A P s f x ∧ step A P s f x ≤ hi := by
    intro x hx
    unfold f
    rw [← M.transition_act _ _ x hx, R.indicator]
    exact base x hx
  have := M.propagated (t-s) h v hv
  unfold f at this
  rw [← step_add, Nat.add_sub_of_le ht, ← M.transition_act _ _ v hv, R.indicator] at this
  exact this
theorem late_all {T t : Nat} (late : R.Late P T p) (ht : T ≤ t) (v : V) (hv : v ∈ A) :
    p/2 ≤ total (K.flatMap R.block) (transition A P t v) ∧
      total (K.flatMap R.block) (transition A P t v) ≤ 2*p :=
  propagate_set M R late ht v hv
theorem locality {r : Nat}
    (sep : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → conflict A P R.block r i j = false)
    (x : V) (hx : x ∈ A) :
    ∃ i ∈ K, ∀ j ∈ K, j ≠ i → ∀ y ∈ R.block j, transition A P r x y = 0 := by
  by_cases h : ∃ i ∈ K, touches A P R.block r x i = true
  · obtain ⟨i,hi,ht⟩ := h
    refine ⟨i,hi,?_⟩
    intro j hj hne y hy
    have hn := M.transition_nonnegative r x hx y
    by_cases eq : transition A P r x y = 0
    · exact eq
    have pos : 0 < transition A P r x y := by grind
    have hboth : conflict A P R.block r i j = true :=
      Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr ⟨x,hx,
        Bool.and_eq_true_iff.mpr ⟨ht,List.any_eq_true.mpr ⟨y,hy,decide_eq_true pos⟩⟩⟩))
    rw [sep i hi j hj (Ne.symm hne)] at hboth
    contradiction
  · obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ R.nonempty
    refine ⟨i,hi,?_⟩
    intro j hj _ y hy
    have hn := M.transition_nonnegative r x hx y
    have neg : ¬ 0 < transition A P r x y := fun p =>
      h ⟨j,hj,List.any_eq_true.mpr ⟨y,hy,decide_eq_true p⟩⟩
    grind
theorem early_all {r t : Nat} (nd : K.Nodup)
    (sep : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → conflict A P R.block r i j = false)
    (ht : r ≤ t) (v : V) (hv : v ∈ A) :
    total (K.flatMap R.block) (transition A P t v) ≤ C*b*(1/A.length+ρ^r) := by
  suffices base : ∀ x ∈ A, 0 ≤ total (K.flatMap R.block) (transition A P r x) ∧
      total (K.flatMap R.block) (transition A P r x) ≤ C*b*(1/A.length+ρ^r) from
    (propagate_set M R base ht v hv).2
  intro x hx
  refine ⟨nonneg (fun y _ => M.transition_nonnegative r x hx y), ?_⟩
  obtain ⟨i,hi,off⟩ := locality M R sep x hx
  let f (j : Nat) := total (R.block j) (transition A P r x)
  have e : total (K.flatMap R.block) (transition A P r x) = f i := by
    rw [total_flat]
    refine Eq.trans ?_ (eval_spike i hi nd f)
    apply total_eq
    intro j hj
    by_cases eq : j = i
    · simp [spike,eq,Rat.mul_one,f]
    · rw [total_eq (A:=R.block j) (g:=fun _ => 0) (off j hj eq), const, Rat.mul_zero]
      simp [spike,eq,Rat.mul_zero]
  rw [e]
  have hp : 0 < (A.length:Rat) := Rat.natCast_pos.mpr (List.length_pos_iff.mpr
    (by intro h; rw [h] at hx; simp at hx))
  have hq : 0 ≤ 1/(A.length:Rat) := by
    rw [Rat.div_def, Rat.one_mul]
    exact Rat.le_of_lt (Rat.inv_pos.mpr hp)
  have hρ : 0 ≤ ρ^r := Rat.pow_nonneg (Rat.le_of_lt M.positive)
  exact Rat.le_trans (M.block_probability r x hx _ (fun _ => R.member hi))
    (Rat.mul_le_mul_of_nonneg_right (R.sizes i hi).2 (by grind))
end Balls
-- ReachBridge
namespace Balls
open Routes
variable {V : Type} {A : List V} {P : V → V → Rat} {ρ : Rat} {E : V → V → Prop}
    {D T : Nat} {K : List Nat} {b C p : Rat}
theorem degree_balls (deg : _root_.Blocks.DegreeBound E A D) (nd : A.Nodup) :
    Realize.Balls A E (D+1) := by
  classical
  intro x hx
  let L := A.filter (fun y => decide (E x y))
  have h : L.length ≤ D := deg x hx L List.filter_sublist.subset
    (nd.sublist List.filter_sublist) (fun _ hy => of_decide_eq_true (List.mem_filter.mp hy).2)
  refine ⟨x::L, by simp [h], ?_⟩
  intro y hy hs
  rcases hs with rfl|he
  · exact .head _
  · exact .tail _ (List.mem_filter.mpr ⟨hy,decide_eq_true he⟩)
variable [DecidableEq V]
omit [DecidableEq V] in
theorem reach_within (M : Walk A P ρ) (law : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → 0 < P a b → E a b)
    {s : V → Prop} {x y : V} (h : Within A P T x y) (hy : s y) :
    Realize.Reach A E s T x := by
  induction h with
  | stay hx =>
    exact Realize.waitStep (n:=0) (E:=E) (X:=A) (start:=s) ⟨hx,hy⟩ (Nat.zero_le _)
  | @edge t x z y hx hz ne step _ ih =>
    have hr : 0 < P z x := by rw [M.symmetric z hz x hx]; exact step
    exact ⟨hx,z,ih hy,.inr (law z hz x hx (Ne.symm ne) hr)⟩
theorem reach (M : Walk A P ρ) (R : Terminals K A b C) (late : R.Late P T p)
    (hp : 0 < p) (loops : ∀ x ∈ A, 0 < P x x)
    (law : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → 0 < P a b → E a b) (x : V) (hx : x ∈ A) :
    Realize.Reach A E (fun v => ∃ i, R.label v = some i) T x := by
  obtain ⟨i,hi,y,hy,h⟩ := dense M R loops late hp x hx
  exact reach_within M law h ⟨i,R.inside i hi y hy⟩
end Balls
-- Anchors
namespace Anchors
variable {α : Type}
def total (I : List α) (f : α → Nat) : Nat := (I.map f).sum
private theorem total_mono {I : List α} {f g : α → Nat}
    (h : ∀ i ∈ I, f i ≤ g i) : total I f ≤ total I g := by
  induction I with
  | nil => exact Nat.le_refl 0
  | cons i I ih =>
    simp only [total, List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h i (by simp)) (ih (fun k hk => h k (by simp [hk])))
private theorem total_add (I : List α) (f g : α → Nat) :
    total I (fun k => f k + g k) = total I f + total I g := by
  induction I with
  | nil => rfl
  | cons i I ih =>
    simp only [total, List.map_cons, List.sum_cons] at *
    rw [ih]
    omega
private theorem total_mul (I : List α) (a : Nat) (f : α → Nat) :
    total I (fun k => a * f k) = a * total I f := by
  induction I with
  | nil => simp [total]
  | cons i I ih =>
    simp only [total, List.map_cons, List.sum_cons] at *
    rw [ih, Nat.mul_add]
private theorem total_swap (I J : List α) (f : α → α → Nat) :
    total I (fun i => total J (f i)) =
      total J (fun k => total I (fun i => f i k)) := by
  induction I with
  | nil =>
    change 0 = total J (fun _ => 0)
    induction J with
    | nil => rfl
    | cons j J ih => simpa [total] using ih
  | cons i I ih =>
    change total J (f i) + total I (fun x => total J (f x)) =
      total J (fun k => f i k + total I (fun x => f x k))
    rw [ih, total_add]
variable (I : List α) (C : α → α → Bool) (w : α → Nat)
def influence (i : α) : Nat :=
  total I (fun k => if C i k then w k else 0)
def Retained (m : α → Bool) (k : α) : Prop :=
  m k = true ∧ ∀ j ∈ I, C k j = true → j ≠ k → m j = false
instance [DecidableEq α] (m : α → Bool) (k : α) :
    Decidable (Retained I C m k) := by
  unfold Retained
  infer_instance
theorem separated {m : α → Bool} {i k : α} (hk : k ∈ I) (hne : k ≠ i)
    (hi : Retained I C m i) (hr : Retained I C m k) : C i k = false := by
  cases hc : C i k with
  | false => rfl
  | true =>
    have h := hi.2 k hk hc hne
    rw [hr.1] at h
    contradiction
section Marks
variable (reflC : ∀ i, C i i = true) (symC : ∀ i k, C i k = C k i)
include reflC symC
theorem retained_off_neighborhood {i k : α} {m m' : α → Bool}
    (same : ∀ j, j ≠ i → m j = m' j) (off : C i k ≠ true)
    (h : Retained I C m k) : Retained I C m' k := by
  have hki : k ≠ i := by
    intro heq
    subst k
    exact off (reflC i)
  refine ⟨(same k hki).symm.trans h.1, ?_⟩
  intro j hj hc hne
  have hji : j ≠ i := by
    intro heq
    subst j
    exact off ((symC i k).trans hc)
  exact (same j hji).symm.trans (h.2 j hj hc hne)
variable [DecidableEq α]
def mass (m : α → Bool) : Nat :=
  total I (fun k => if Retained I C m k then w k else 0)
private theorem change_le {i : α} {m m' : α → Bool}
    (same : ∀ j, j ≠ i → m j = m' j) :
    mass I C w m ≤ mass I C w m' + influence I C w i := by
  unfold mass influence
  rw [← total_add]
  apply total_mono
  intro k _
  by_cases hr : Retained I C m k
  · rw [if_pos hr]
    by_cases h : C i k = true
    · rw [if_pos h]
      exact Nat.le_add_left _ _
    · have hr' := retained_off_neighborhood I C reflC symC same h hr
      rw [if_pos hr']
      exact Nat.le_add_right _ _
  · rw [if_neg hr]
    exact Nat.zero_le _
theorem one_mark {i : α} {m m' : α → Bool}
    (same : ∀ j, j ≠ i → m j = m' j) :
    mass I C w m ≤ mass I C w m' + influence I C w i ∧
    mass I C w m' ≤ mass I C w m + influence I C w i :=
  ⟨change_le I C w reflC symC same,
   change_le I C w reflC symC (fun j hj => (same j hj).symm)⟩
end Marks
private theorem total_const_if (p : α → Bool) (a : Nat) :
    total I (fun i => if p i then a else 0) = I.countP p * a := by
  induction I with
  | nil => simp [total]
  | cons i I ih =>
    simp only [total, List.map_cons, List.sum_cons, List.countP_cons] at *
    rw [ih, Nat.add_mul, Nat.add_comm]
    cases p i <;> simp
theorem influence_le {M W : Nat} {i : α} (degree : I.countP (C i) ≤ M)
    (cap : ∀ k ∈ I, w k ≤ W) : influence I C w i ≤ M * W := by
  calc
    _ ≤ total I (fun k => if C i k then W else 0) := by
      apply total_mono
      intro k hk
      cases C i k <;> simp [cap k hk]
    _ = I.countP (C i) * W := total_const_if I (C i) W
    _ ≤ _ := Nat.mul_le_mul_right W degree
theorem total_influence_le {M : Nat} (symC : ∀ i k, C i k = C k i)
    (degree : ∀ i ∈ I, I.countP (C i) ≤ M) :
    total I (influence I C w) ≤ M * total I w := by
  unfold influence
  rw [total_swap I I (fun i k => if C i k then w k else 0), ← total_mul]
  apply total_mono
  intro k hk
  have hs : (fun i => if C i k then w k else 0) =
      (fun i => if C k i then w k else 0) := by
    funext i
    rw [symC i k]
  rw [hs, total_const_if I (C k) (w k)]
  exact Nat.mul_le_mul_right _ (degree k hk)
theorem sum_squares {M W S : Nat} (symC : ∀ i k, C i k = C k i)
    (degree : ∀ i ∈ I, I.countP (C i) ≤ M)
    (cap : ∀ i ∈ I, w i ≤ W) (norm : total I w = S) :
    total I (fun i => influence I C w i ^ 2) ≤ M ^ 2 * W * S := by
  calc
    _ ≤ total I (fun i => M * W * influence I C w i) := by
      apply total_mono
      intro i hi
      rw [Nat.pow_two]
      exact Nat.mul_le_mul_right _ (influence_le I C w (degree i hi) cap)
    _ = M * W * total I (influence I C w) := total_mul I _ _
    _ ≤ M * W * (M * total I w) :=
      Nat.mul_le_mul_left _ (total_influence_le I C w symC degree)
    _ = _ := by rw [norm, Nat.pow_two, ← Nat.mul_assoc, Nat.mul_right_comm M W M]
theorem bounded_differences [DecidableEq α] {M W S : Nat}
    (reflC : ∀ i, C i i = true) (symC : ∀ i k, C i k = C k i)
    (degree : ∀ i ∈ I, I.countP (C i) ≤ M)
    (cap : ∀ i ∈ I, w i ≤ W) (norm : total I w = S) :
    (∀ (i : α) (m m' : α → Bool), (∀ j, j ≠ i → m j = m' j) →
      mass I C w m ≤ mass I C w m' + influence I C w i ∧
      mass I C w m' ≤ mass I C w m + influence I C w i) ∧
    total I (fun i => influence I C w i ^ 2) ≤ M ^ 2 * W * S :=
  ⟨fun _ _ _ same => one_mark I C w reflC symC same,
   sum_squares I C w symC degree cap norm⟩
end Anchors
-- Retention
namespace Marking
open SourceLLL
abbrev Mark := Assignment Bool
abbrev draws (coins : List Bool) (I : List Nat) : List Mark :=
  productSpace (fun _ => false) (fun _ => coins) I
def coinLaw (coins : List Bool) (p : Rat) : Prop :=
  coins ≠ [] ∧ mass id coins = p * mass (fun _ => true) coins
theorem coinLaw.uniform (n : Nat) : coinLaw (true :: List.replicate n false)
    (1 / ((n : Rat) + 1)) := by
  have h : mass id (List.replicate n false) = 0 := by
    induction n <;> simp_all [List.replicate_succ, mass, Rat.zero_add]
  have h' : mass (fun _ => true) (List.replicate n false) = (n : Rat) := by
    clear h
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ, mass, ih]; simp; grind
  refine ⟨by simp, ?_⟩
  have hp : (n : Rat) + 1 ≠ 0 := by have := Rat.natCast_nonneg (a:=n); grind
  simp only [mass, h, h', Rat.add_zero, if_true, id_eq]
  rw [Rat.add_comm (1:Rat), Rat.div_mul_cancel hp]
variable {coins : List Bool} {p : Rat}
private theorem extend_constant (i : Nat) (W : List Mark) (L : List Bool)
    (f : Mark → Bool) (h : ∀ x w, f (setCoord i x w) = f w) :
    mass f (extend i L W) = mass (fun _ => true) L * mass f W := by
  induction L with
  | nil => simp [extend, mass, Rat.zero_mul]
  | cons x L ih =>
    change mass f (W.map (setCoord i x) ++ extend i L W) = _
    rw [mass_append, mass_map, ih, mass, Rat.add_mul]
    simp [h, Rat.one_mul]
private theorem extend_current (i : Nat) (W : List Mark) (L : List Bool) :
    mass (fun w => w i) (extend i L W) = mass id L * total W := by
  induction L with
  | nil => simp [extend, mass, Rat.zero_mul]
  | cons x L ih =>
    change mass (fun w => w i) (W.map (setCoord i x) ++ extend i L W) = _
    rw [mass_append, mass_map, ih, mass, Rat.add_mul]
    simp only [setCoord, ↓reduceIte, id_eq]
    cases x with
    | true => simp [total, Rat.one_mul]
    | false =>
      have hz : mass (fun _ => false) W = 0 := by
        clear ih
        induction W <;> simp_all [mass, Rat.zero_add]
      simp [hz, Rat.zero_mul]
theorem marked (law : coinLaw coins p) (I : List Nat) (i : Nat) (hi : i ∈ I) :
    mass (fun w => w i) (draws coins I) = p * total (draws coins I) := by
  induction I with
  | nil => contradiction
  | cons j I ih =>
    let W := draws coins I
    have ht : total (extend j coins W) = mass (fun _ => true) coins * total W :=
      extend_constant j W coins _ (by intros; rfl)
    change mass (fun w => w i) (extend j coins W) = p * total (extend j coins W)
    rw [ht]
    by_cases he : i = j
    · subst j
      rw [extend_current, law.2, Rat.mul_assoc]
    · have hind := ih ((List.mem_cons.mp hi).resolve_left he)
      rw [extend_constant j W coins _ (by intros; simp [setCoord,he])]
      change mass (fun w => w i) W = p * total W at hind
      rw [hind]
      grind
theorem pair (law : coinLaw coins p) (I : List Nat) (i j : Nat)
    (hi : i ∈ I) (hj : j ∈ I) (hne : i ≠ j) :
    mass (fun w => w i && w j) (draws coins I) =
      p * p * total (draws coins I) := by
  have hn : ∀ k ∈ I, (fun _ : Nat => coins) k ≠ [] := fun _ _ => law.1
  have hfac : Factorizes (draws coins I) :=
    independent_sources _ _ I hn
  have h := hfac (fun w => w i) (fun w => w j) [i] [j]
    (fun _ _ hw => hw i (by simp)) (fun _ _ hw => hw j (by simp)) (by simp [hne])
  rw [marked law I i hi, marked law I j hj] at h
  have hpos := positive_total (draws coins I) (nonempty_product _ _ I hn)
  have hne' : total (draws coins I) ≠ 0 := by grind
  rw [← Rat.mul_div_cancel (a := mass _ _) hne', h]
  have he : p * total (draws coins I) * (p * total (draws coins I)) =
      p * p * total (draws coins I) * total (draws coins I) := by grind
  rw [he, Rat.mul_div_cancel hne']
def clash (i : Nat) (J : List Nat) (m : Mark) : Bool :=
  m i && J.any fun j => decide (i ≠ j) && m j
private theorem clashes (law : coinLaw coins p) (I : List Nat) (i : Nat) (hi : i ∈ I)
    (J : List Nat) (hJ : ∀ j ∈ J, j ∈ I) :
    mass (clash i J) (draws coins I) ≤ (J.length : Rat) * (p*p*total (draws coins I)) := by
  induction J with
  | nil =>
    have hz : ∀ W : List Mark, mass (clash i []) W = 0 := by
      intro W
      induction W <;> simp_all [clash, mass, Rat.zero_add]
    rw [hz]
    simp [Rat.zero_mul]
  | cons j J ih =>
    have h := ih (fun k hk => hJ k (.tail _ hk))
    have hj := hJ j (.head _)
    have nn : 0 ≤ p*p*total (draws coins I) := by
      have hpos := positive_total (draws coins I) (nonempty_product _ _ I (fun _ _ => law.1))
      by_cases hp : 0 ≤ p
      · exact Rat.mul_nonneg (Rat.mul_nonneg hp hp) (Rat.le_of_lt hpos)
      · have hn : 0 ≤ -p := by grind
        have := Rat.mul_nonneg (Rat.mul_nonneg hn hn) (Rat.le_of_lt hpos)
        grind
    simp only [List.length_cons]
    by_cases he : i = j
    · have heq : clash i (j :: J) = clash i J := by funext w; simp [clash,he]
      rw [heq]
      grind
    · have hu := unionBound (draws coins I) (clash i (j :: J)) (clash i J)
        (fun m => m i && m j) (by
          intro m hm
          simp only [clash, List.any_cons, Bool.and_eq_true, Bool.or_eq_true] at hm ⊢
          grind)
      rw [pair law I i j hi hj he] at hu
      grind
def kept (I : List Nat) (C : Nat → Nat → Bool) (i : Nat) (m : Mark) : Bool :=
  decide (Anchors.Retained I C m i)
theorem retention (law : coinLaw coins p) (I : List Nat) (C : Nat → Nat → Bool)
    (M i : Nat) (hi : i ∈ I) (deg : I.countP (C i) ≤ M) :
    p * (1 - (M : Rat) * p) * total (draws coins I) ≤ mass (kept I C i) (draws coins I) ∧
    mass (kept I C i) (draws coins I) ≤ p * total (draws coins I) := by
  have hi' := marked law I i hi
  have hu := unionBound (draws coins I) (fun m => m i) (kept I C i)
    (clash i (I.filter (C i))) (by
      intro m hm
      simp only [kept, Anchors.Retained, decide_eq_true_eq, clash, Bool.and_eq_true,
        List.any_eq_true, List.mem_filter]
      by_cases h : ∀ j ∈ I, C i j = true → j ≠ i → m j = false
      · exact .inl (decide_eq_true ⟨hm,h⟩)
      · apply Or.inr
        refine ⟨hm, ?_⟩
        apply Classical.byContradiction; intro hn
        apply h
        intro j hj hc hne
        cases hb : m j with
        | false => rfl
        | true => exact False.elim (hn ⟨j,⟨hj,hc⟩,Ne.symm hne,hb⟩))
  have hc := clashes law I i hi (I.filter (C i)) (fun _ hj => (List.mem_filter.mp hj).1)
  have hd : ((I.filter (C i)).length : Rat) ≤ (M : Rat) :=
    Rat.natCast_le_natCast.mpr (by rwa [← List.countP_eq_length_filter])
  have hp : 0 ≤ p := by
    apply Rat.le_of_mul_le_mul_right _ (positive_total (draws coins I)
      (nonempty_product _ _ I (fun _ _ => law.1)))
    rw [Rat.zero_mul, ← hi']
    exact nonneg _ _
  have hh := Rat.mul_le_mul_of_nonneg_right hd
    (Rat.mul_nonneg (Rat.mul_nonneg hp hp) (nonneg (fun _ => true) (draws coins I)))
  change ((I.filter (C i)).length : Rat) * (p*p*total (draws coins I)) ≤ (M : Rat) * (p*p*total (draws coins I)) at hh
  have hm := mono (draws coins I) (kept I C i) (fun m => m i) (by
    intro m h
    exact (of_decide_eq_true h).1)
  constructor <;> grind
end Marking
-- SymmetricLLL
namespace SourceLLL
variable {Ω E : Type}
section
variable (bad : E → Ω → Bool) (ws : List Ω)
theorem bundle (U V : List E) (t : Rat)
    (bound : ∀ f ∈ V, mass (hit bad f U) ws ≤ t) :
    mass (good bad U) ws ≤
      mass (fun w => good bad U w && good bad V w) ws + (V.length : Rat) * t := by
  induction V with
  | nil => simp [good, Rat.zero_mul, Rat.add_zero]; exact Rat.le_refl
  | cons f V ih =>
    have h := ih fun g hg => bound g (.tail _ hg)
    have hb := bound f (.head _)
    have hu := unionBound ws (fun w => good bad U w && good bad V w)
        (fun w => good bad U w && good bad (f :: V) w) (hit bad f U) (by
          intro w hw
          simp only [hit, good, List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at *
          cases ha : bad f w <;> simp [hw])
    simp only [List.length_cons]
    grind
end
def adjacent [DecidableEq E] (coords : E → List Nat) (e f : E) : Bool :=
  decide (e ≠ f) && (coords e).any fun i => decide (i ∈ coords f)
section
variable [DecidableEq E] (bad : E → Ω → Bool) (coords : E → List Nat)
    (ws : List Ω) (q : Rat) (D : Nat) (S : List E)
theorem symmetric_bound
    (hq : 0 ≤ q) (budget : 4 * (D : Rat) * q ≤ 1)
    (hdeg : ∀ e ∈ S, (S.filter (adjacent coords e)).length ≤ D)
    (hl : ∀ e ∈ S, ∀ T : List E, T.Sublist S →
      (∀ f ∈ T, ∀ i ∈ coords e, i ∉ coords f) →
      mass (hit bad e T) ws ≤ q * mass (good bad T) ws) :
    ∀ T : List E, T.Sublist S → ∀ e ∈ S,
      mass (hit bad e T) ws ≤ 2 * q * mass (good bad T) ws := by
  suffices aux : ∀ n T, List.length T ≤ n → T.Sublist S → ∀ e ∈ S,
      mass (hit bad e T) ws ≤ 2 * q * mass (good bad T) ws from
    fun T => aux T.length T (by omega)
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro T hT sub e he
    by_cases heT : e ∈ T
    · have hz : (hit bad e T) = fun _ => false := by
        funext w
        simp only [hit, good, Bool.and_eq_false_imp]
        intro hb
        simp [List.all_eq_false]
        exact ⟨e, heT, hb⟩
      have hz' : mass (hit bad e T) ws = 0 := by
        rw [hz]
        generalize ws = L
        induction L <;> simp_all [mass, Rat.zero_add]
      rw [hz']
      exact Rat.mul_nonneg (Rat.mul_nonneg (by decide) hq) (nonneg _ _)
    let U := T.filter fun f => !(adjacent coords e f)
    let V := T.filter (adjacent coords e)
    have us : U.Sublist T := List.filter_sublist
    have hdis : ∀ f ∈ U, ∀ i ∈ coords e, i ∉ coords f := by
      intro f hf i hi hi'
      have hmem := List.mem_filter.mp hf
      have hne : e ≠ f := fun h => heT (h ▸ hmem.1)
      have hadj : adjacent coords e f = true :=
        Bool.and_eq_true_iff.mpr ⟨decide_eq_true hne, List.any_eq_true.mpr
          ⟨i, hi, decide_eq_true hi'⟩⟩
      simp [hadj] at hmem
    have hbu := bundle bad ws U V (2 * q * mass (good bad U) ws) (by
      intro f hf
      obtain ⟨hf',ha⟩ := List.mem_filter.mp hf
      have lt : U.length < T.length :=
        List.length_filter_lt_length_iff_exists.mpr ⟨f, hf', by simp [ha]⟩
      exact ih U.length (by omega) U (by omega) (us.trans sub) f (sub.subset hf'))
    have hmono := mono ws (fun w => good bad U w && good bad V w) (good bad T) (by
      intro w hw
      simp only [good, Bool.and_eq_true, List.all_eq_true] at hw ⊢
      intro f hf
      cases h : adjacent coords e f with
      | false => exact hw.1 f (List.mem_filter.mpr ⟨hf, by simp [h]⟩)
      | true => exact hw.2 f (List.mem_filter.mpr ⟨hf,h⟩))
    have hv : (V.length : Rat) ≤ (D : Rat) :=
      Rat.natCast_le_natCast.mpr (Nat.le_trans (sub.filter _).length_le (hdeg e he))
    have hmul := Rat.mul_le_mul_of_nonneg_right hv hq
    have hh : 4 * (V.length : Rat) * q ≤ 1 := by grind
    have hmul' := Rat.mul_le_mul_of_nonneg_right hh (nonneg (good bad U) ws)
    have half : mass (good bad U) ws ≤ 2 * mass (good bad T) ws := by grind
    have hmono' := mono ws (hit bad e T) (hit bad e U) (by
      intro w hw
      simp only [hit, good, Bool.and_eq_true, List.all_eq_true] at hw ⊢
      exact ⟨hw.1, fun f hf => hw.2 f (us.subset hf)⟩)
    have h := hl e he U (us.trans sub) hdis
    have hm := Rat.mul_le_mul_of_nonneg_left half hq
    grind
end
section
variable {α : Type} [DecidableEq E] (bad : E → Assignment α → Bool) (coords : E → List Nat)
theorem symmetric_product_avoid (w₀ : Assignment α) (choices : Nat → List α)
    (K : List Nat) (hne : ∀ i ∈ K, choices i ≠ []) (D : Nat) (S : List E)
    (hdep : ∀ e ∈ S, Supported (bad e) (coords e))
    (hdeg : ∀ e ∈ S, (S.filter (adjacent coords e)).length ≤ D)
    (hm : ∀ e ∈ S, mass (bad e) (productSpace w₀ choices K) ≤
      (1 / (4 * ((D : Rat) + 1))) * total (productSpace w₀ choices K)) :
    ∃ w ∈ productSpace w₀ choices K, ∀ e ∈ S, bad e w = false := by
  let W := productSpace w₀ choices K
  let q : Rat := 1 / (4 * ((D : Rat) + 1))
  have pos := positive_total W (nonempty_product w₀ choices K hne)
  have den : 0 < 4 * ((D : Rat) + 1) := by
    have nn : 0 ≤ (D : Rat) := Rat.natCast_nonneg
    grind
  have hqden : q * (4 * ((D : Rat) + 1)) = 1 := Rat.div_mul_cancel (by grind)
  have hq : 0 ≤ q := by
    apply Rat.le_of_mul_le_mul_right _ den
    rw [Rat.zero_mul, hqden]
    decide
  have hDq : 0 ≤ (D : Rat) * q := Rat.mul_nonneg Rat.natCast_nonneg hq
  have budget : 4 * (D : Rat) * q ≤ 1 := by grind
  have small : 4 * q ≤ 1 := by grind
  have hl : ∀ e ∈ S, ∀ T : List E, T.Sublist S →
      (∀ f ∈ T, ∀ i ∈ coords e, i ∉ coords f) →
      mass (hit bad e T) W ≤ q * mass (good bad T) W := by
    intro e he T sub hd
    have hsup : Supported (good bad T) (T.flatMap coords) := by
      intro w v h
      simp only [good]
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true]
      have heq : ∀ f ∈ T, bad f w = bad f v := fun f hf =>
        hdep f (sub.subset hf) w v (fun i hi => h i (List.mem_flatMap.mpr ⟨f,hf,hi⟩))
      exact ⟨fun hg f hf => (heq f hf) ▸ hg f hf, fun hg f hf => (heq f hf).symm ▸ hg f hf⟩
    have hc := independent_sources w₀ choices K hne (bad e) (good bad T) _ _
      (hdep e he) hsup (by
        intro i hi hj
        obtain ⟨f,hf,hfi⟩ := List.mem_flatMap.mp hj
        exact hd f hf i hi hfi)
    change mass (hit bad e T) W * total W = mass (bad e) W * mass (good bad T) W at hc
    apply Rat.le_of_mul_le_mul_right _ pos
    rw [hc, Rat.mul_assoc, Rat.mul_comm (mass (good bad T) _) (total _),
      ← Rat.mul_assoc]
    exact Rat.mul_le_mul_of_nonneg_right (hm e he) (nonneg _ _)
  have hb := symmetric_bound bad coords W q D S hq budget hdeg hl
  have hp : ∀ T : List E, T.Sublist S → 0 < mass (good bad T) W := by
    intro T
    induction T with
    | nil =>
      intro _
      exact pos
    | cons e T ih =>
      intro sub
      have st := (List.Sublist.cons e (.refl T)).trans sub
      have prior := ih st
      have hc := hb T st e (sub.subset (.head _))
      have hu := unionBound W (good bad T) (good bad (e :: T)) (hit bad e T) (by
        intro w hw
        simp only [good, hit, List.all_cons] at hw ⊢
        cases h : bad e w <;> simp [hw])
      have hsm := Rat.mul_le_mul_of_nonneg_right small (Rat.le_of_lt prior)
      grind
  suffices aux : ∀ L : List (Assignment α), 0 < mass (good bad S) L →
      ∃ w ∈ L, good bad S w = true by
    obtain ⟨w, hmem, hgood⟩ := aux W (hp S (.refl S))
    exact ⟨w, hmem, by simpa [good, List.all_eq_true] using hgood⟩
  intro L
  induction L with
  | nil => intro h; rw [mass] at h; grind
  | cons w L ih =>
    intro h
    by_cases hg : good bad S w = true
    · exact ⟨w, by simp, hg⟩
    · rw [mass, if_neg hg, Rat.zero_add] at h
      obtain ⟨u, hu, hv⟩ := ih h
      exact ⟨u, by simp [hu], hv⟩
end
end SourceLLL
-- MarkSupport
namespace Marking
open SourceLLL
private theorem count_or {α : Type} (P Q : α → Bool) (S : List α) :
    S.countP P ≤ S.countP Q + S.countP (fun x => P x && !(Q x)) := by
  induction S with
  | nil => simp
  | cons f S ih =>
    simp only [List.countP_cons]
    cases P f <;> cases Q f <;> simp <;> omega
private theorem cover {α β : Type} (I : List α) (S : List β) (P : β → Bool)
    (rel : α → β → Bool) (A : Nat)
    (h : ∀ x ∈ S, P x = true → ∃ i ∈ I, rel i x = true)
    (ha : ∀ i ∈ I, S.countP (rel i) ≤ A) :
    S.countP P ≤ I.length * A := by
  induction I generalizing P with
  | nil =>
    have hz : S.countP P = 0 := List.countP_eq_zero.mpr (fun x hx hp => by
      obtain ⟨i,hi,_⟩ := h x hx hp
      contradiction)
    simp [hz]
  | cons i I ih =>
    have hq := ih (fun x => P x && !(rel i x)) (by
      intro x hx hpx
      obtain ⟨hp,hn⟩ := Bool.and_eq_true_iff.mp hpx
      obtain ⟨j,hj,hr⟩ := h x hx hp
      cases List.mem_cons.mp hj with
      | inl he => subst j; simp [hr] at hn
      | inr hmem => exact ⟨j,hmem,hr⟩)
      (fun j hj => ha j (.tail _ hj))
    have hi := ha i (.head _)
    have hu := count_or P (rel i) S
    rw [List.length_cons,Nat.succ_mul]
    omega
variable (I : List Nat) (C : Nat → Nat → Bool)
def coords (w : Nat → Nat) : List Nat :=
  I.filter fun i => I.any fun j => decide (w j ≠ 0) && C i j
theorem mem_coords (w : Nat → Nat) (i : Nat) :
    i ∈ coords I C w ↔ i ∈ I ∧ ∃ j ∈ I, w j ≠ 0 ∧ C i j = true := by
  simp [coords,List.any_eq_true]
theorem supported_mass (w : Nat → Nat) (reflC : ∀ i, C i i = true)
    (symC : ∀ i j, C i j = C j i) (m m' : Mark)
    (agree : ∀ i ∈ coords I C w, m i = m' i) :
    Anchors.mass I C w m = Anchors.mass I C w m' := by
  unfold Anchors.mass Anchors.total
  apply congrArg List.sum
  apply List.map_congr_left
  intro j hj
  by_cases hz : w j = 0
  · simp [hz]
  have he : ∀ i ∈ I, C j i = true → m i = m' i := fun i hi hc =>
    agree i ((mem_coords I C w i).mpr ⟨hi, j, hj, hz, (symC i j).trans hc⟩)
  have hret : Anchors.Retained I C m j ↔ Anchors.Retained I C m' j := by
    constructor
    · intro h
      exact ⟨(he j hj (reflC j)).symm.trans h.1,
        fun i hi hc hn => (he i hi hc).symm.trans (h.2 i hi hc hn)⟩
    · intro h
      exact ⟨(he j hj (reflC j)).trans h.1,
        fun i hi hc hn => (he i hi hc).trans (h.2 i hi hc hn)⟩
  simp only [hret]
variable {E : Type} (V : List E) (w : E → Nat → Nat)
theorem dependency_degree [DecidableEq E] {R M H : Nat}
    (symC : ∀ i j, C i j = C j i)
    (degree : ∀ i ∈ I, I.countP (C i) ≤ M)
    (rows : ∀ v ∈ V, I.countP (fun i => decide (w v i ≠ 0)) ≤ R)
    (cols : ∀ i ∈ I, V.countP (fun v => decide (w v i ≠ 0)) ≤ H)
    (v : E) (hv : v ∈ V) :
    (V.filter (adjacent (fun u => coords I C (w u)) v)).length ≤ (R*M)*(M*H) := by
  have hc : (coords I C (w v)).length ≤ R*M := by
    let J := I.filter fun j => decide (w v j ≠ 0)
    have hJ : J.length ≤ R := by rw [← List.countP_eq_length_filter]; exact rows v hv
    unfold coords
    rw [← List.countP_eq_length_filter]
    apply Nat.le_trans _ (Nat.mul_le_mul_right M hJ)
    apply cover J I _ C M
    · intro i hi hh
      obtain ⟨j,hj,h⟩ := List.any_eq_true.mp hh
      obtain ⟨hn,he⟩ := Bool.and_eq_true_iff.mp h
      exact ⟨j,List.mem_filter.mpr ⟨hj,hn⟩,(symC j i).trans he⟩
    · exact fun j hj => degree j ((List.mem_filter.mp hj).1)
  rw [← List.countP_eq_length_filter]
  apply Nat.le_trans _ (Nat.mul_le_mul_right (M*H) hc)
  apply cover _ V _ (fun i u => decide (i ∈ coords I C (w u))) (M*H)
  · intro u hu ha
    exact List.any_eq_true.mp (Bool.and_eq_true_iff.mp ha).2
  · intro i hi
    have hi' := ((mem_coords I C _ _).mp hi).1
    have hJ : (I.filter (C i)).length ≤ M := by
      rw [← List.countP_eq_length_filter]
      exact degree i hi'
    apply Nat.le_trans _ (Nat.mul_le_mul_right H hJ)
    apply cover _ V _ (fun j u => decide (w u j ≠ 0)) H
    · intro u hu ha
      obtain ⟨_,j,hj,hn,hc'⟩ := (mem_coords I C (w u) i).mp (of_decide_eq_true ha)
      exact ⟨j,List.mem_filter.mpr ⟨hj,hc'⟩,decide_eq_true hn⟩
    · exact fun j hj => cols j ((List.mem_filter.mp hj).1)
end Marking
-- Concentration
namespace Concentration
open SourceLLL
theorem sqnn (x : Rat) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  · have a : 0 ≤ -x := by grind
    have := Rat.mul_nonneg a a
    grind
def constant : Nat → Rat
  | 0 => 1
  | k+1 => 1 + 5*(k:Rat) + 3 * constant k
theorem constant_ge (k : Nat) : 1 ≤ constant k := by
  induction k with
  | zero => exact Rat.le_refl
  | succ k ih =>
    have := Rat.natCast_nonneg (a:=k)
    rw [constant]
    grind
def test (k : Nat) (x : Rat) := (1+x*x)^k
theorem test_nn (k : Nat) (x : Rat) : 0 ≤ test k x :=
  Rat.pow_nonneg (by have := sqnn x; grind)
theorem square_le {x c : Rat} (h : x ≤ c) (l : -c ≤ x) : x*x ≤ c*c := by
  have := Rat.mul_nonneg (show 0 ≤ c-x by grind) (show 0 ≤ c+x by grind)
  grind
private theorem add3 (D : Rat) {a b p q e f : Rat}
    (h : a ≤ b) (j : p ≤ q) (k : e ≤ f) : D+a+p+e ≤ D+b+q+f := by grind
private theorem step_algebra (x h n C A : Rat)
    (hn : 0 ≤ n) (hC : 0 ≤ C) (hA : 0 ≤ A) (hh : h*h ≤ 1) :
    (1+(x+h)*(x+h)) *
      ((1+x*x)*A + n*(2*x)*h*A + C*(h*h)*(1+x*x)*A) ≤
    (1+x*x)*(A*(1+x*x)) +
      (n+1)*(2*x)*h*(A*(1+x*x)) +
      (1+5*n+3*C)*(h*h)*(1+x*x)*(A*(1+x*x)) := by
  have h1 := sqnn (x-h)
  have hx := sqnn x
  have h2 := sqnn h
  have u := Rat.mul_le_mul_of_nonneg_right
    (show 1 ≤ 1+x*x by grind) (Rat.mul_nonneg h2 (Rat.mul_nonneg (show 0 ≤ 1+x*x by grind) hA))
  have v := Rat.mul_le_mul_of_nonneg_right
    (show 4*x*x+2*x*h ≤ 5*(1+x*x)*(1+x*x) by have := sqnn (x*x); grind) (Rat.mul_nonneg hn (Rat.mul_nonneg h2 hA))
  have w := Rat.mul_le_mul_of_nonneg_right
    (show 1+(x+h)*(x+h) ≤ 3*(1+x*x) by grind)
    (Rat.mul_nonneg hC (Rat.mul_nonneg h2 (Rat.mul_nonneg (show 0 ≤ 1+x*x by grind) hA)))
  let D := (1+x*x)*(A*(1+x*x)) + (n+1)*(2*x)*h*(A*(1+x*x))
  calc
    _ = D + 1 * (h*h*((1+x*x)*A)) + (4*x*x+2*x*h)*(n*(h*h*A)) +
        (1+(x+h)*(x+h))*(C*(h*h*((1+x*x)*A))) := by unfold D; grind only
    _ ≤ D + (1+x*x)*(h*h*((1+x*x)*A)) + 5*(1+x*x)*(1+x*x)*(n*(h*h*A)) +
        3*(1+x*x)*(C*(h*h*((1+x*x)*A))) := by
      exact add3 D u v w
    _ = _ := by unfold D; grind only
theorem quadratic (k : Nat) (x h : Rat) (hh : h*h ≤ 1) :
    (1+x*x)*test k (x+h) ≤
      (1+x*x)*test k x + (k:Rat)*(2*x)*h*test k x +
        constant k*(h*h)*(1+x*x)*test k x := by
  induction k with
  | zero =>
    have := Rat.mul_nonneg (sqnn h) (show 0 ≤ 1+x*x by have := sqnn x; grind)
    simp only [constant, test, Rat.pow_zero]
    grind
  | succ k ih =>
    have hp : 0 ≤ 1+(x+h)*(x+h) := by have := sqnn (x+h); grind
    have hu := Rat.mul_le_mul_of_nonneg_left ih hp
    have step := step_algebra x h (k:Rat) (constant k) (test k x)
      Rat.natCast_nonneg (by have := constant_ge k; grind) (test_nn k x) hh
    simp only [test, Rat.pow_succ, constant, Rat.natCast_add] at step hu ⊢
    grind
variable {α : Type}
def integral (W : List α) (f : α → Rat) := (W.map f).sum
def count (W : List α) := integral W (fun _ => 1)
def avg (W : List α) (f : α → Rat) := integral W f / count W
theorem count_pos {W : List α} (hW : W ≠ []) : 0 < count W := by
  induction W with
  | nil => contradiction
  | cons x W ih =>
    have h : 0 ≤ count W := by
      by_cases e : W = []
      · subst W; exact Rat.le_refl
      · exact Rat.le_of_lt (ih e)
    change 0 < 1 + count W
    grind
theorem recover {W : List α} (hW : W ≠ []) (f : α → Rat) :
    avg W f * count W = integral W f :=
  Rat.div_mul_cancel (by have := count_pos hW; grind)
theorem integral_linear (W : List α) (f : α → Rat) (a b : Rat) :
    integral W (fun x => a*f x + b) = a*integral W f + b*count W := by
  induction W with
  | nil => simp [integral, count, Rat.mul_zero, Rat.add_zero]
  | cons x W ih =>
    simp only [count, integral, List.map_cons, List.sum_cons] at *
    grind
theorem avg_linear {W : List α} (hW : W ≠ []) (f : α → Rat) (a b : Rat) :
    avg W (fun x => a*f x + b) = a*avg W f + b := by
  have hp := count_pos hW
  have h : avg W (fun x => a*f x + b) * count W = (a*avg W f + b)*count W := by
    rw [recover hW, integral_linear, Rat.add_mul, Rat.mul_assoc, recover hW]
  exact (Rat.mul_div_cancel (by grind : count W ≠ 0)).symm.trans
    ((congrArg (fun r => r / count W) h).trans (Rat.mul_div_cancel (by grind)))
theorem avg_const {W : List α} (hW : W ≠ []) (c : Rat) :
    avg W (fun _ => c) = c := by
  simpa [Rat.zero_mul, Rat.zero_add] using avg_linear hW (fun _ => 1) 0 c
theorem avg_scale {W : List α} (hW : W ≠ []) (f : α → Rat) (a : Rat) :
    avg W (fun x => a*f x) = a*avg W f := by
  simpa [Rat.add_zero] using avg_linear hW f a 0
theorem avg_mono {W : List α} (hW : W ≠ []) {f g : α → Rat} (h : ∀ x, f x ≤ g x) :
    avg W f ≤ avg W g := by
  apply Rat.le_of_mul_le_mul_right _ (count_pos hW)
  rw [recover hW, recover hW]
  clear hW
  induction W with
  | nil => exact Rat.le_refl
  | cons x W ih =>
    change f x + integral W f ≤ g x + integral W g
    have := h x
    grind
private theorem int_extend (W : List (Assignment α)) (i : Nat)
    (xs : List α) (f : Assignment α → Rat) :
    integral (extend i xs W) f =
      integral xs (fun x => integral W (fun w => f (setCoord i x w))) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [integral, extend, List.flatMap_cons, List.map_append, List.sum_append,
      List.map_map, List.map_cons, List.sum_cons] at *
    rw [ih]
    rfl
theorem avg_extend {W : List (Assignment α)} (hW : W ≠ []) (i : Nat)
    {xs : List α} (hx : xs ≠ []) (f : Assignment α → Rat) :
    avg (extend i xs W) f =
      avg xs (fun x => avg W (fun w => f (setCoord i x w))) := by
  have hc : count (extend i xs W) = count W * count xs := by
    unfold count
    rw [int_extend]
    have h := recover hx (fun _ => count W)
    rw [avg_const hx] at h
    exact h.symm
  have he : extend i xs W ≠ [] := by
    have hp := Rat.mul_pos (count_pos hW) (count_pos hx)
    rw [← hc] at hp
    intro h
    rw [h] at hp
    exact (by decide : ¬ (0:Rat) < 0) hp
  let g (x : α) := avg W (fun w => f (setCoord i x w))
  have hm : avg (extend i xs W) f * count (extend i xs W) =
      avg xs g * count (extend i xs W) := by
    rw [recover he, int_extend, hc]
    have hv : (fun x => integral W (fun w => f (setCoord i x w))) =
        (fun x => count W * g x) := by
      funext x
      unfold g
      rw [Rat.mul_comm, recover hW]
    rw [hv, ← recover hx, avg_scale hx]
    grind
  have hn : count (extend i xs W) ≠ 0 := by have := count_pos he; grind
  exact (Rat.mul_div_cancel hn).symm.trans
    ((congrArg (fun r => r / count (extend i xs W)) hm).trans (Rat.mul_div_cancel hn))
theorem avg_shift {W : List α} (hW : W ≠ []) (f : α → Rat) (b : Rat) :
    avg W (fun x => f x + b) = avg W f + b := by
  simpa [Rat.one_mul] using avg_linear hW f 1 b
theorem increment {xs : List α} (hx : xs ≠ []) (g : α → Rat) (c : Rat)
    (range_bound : ∀ x y, g x ≤ g y + c) (hc : c*c ≤ 1) (k : Nat) (z : Rat) :
    avg xs (fun x => test k (z + (g x - avg xs g))) ≤
      (1 + constant k * (c*c)) * test k z := by
  let L := 1+z*z
  let A := (k:Rat)*(2*z)*test k z
  let B := (1+constant k*(c*c))*test k z
  have hl : 0 < L := by unfold L; have := sqnn z; grind
  have point : ∀ x, L*test k (z+(g x-avg xs g)) ≤
      A*g x + (L*B-A*avg xs g) := by
    intro x
    have hu := avg_mono hx (f:=fun _ => g x) (g:=fun y => g y + c) (range_bound x)
    have hv := avg_mono hx (f:=g) (g:=fun _ => g x + c) (fun y => range_bound y x)
    rw [avg_const hx, avg_shift hx] at hu
    rw [avg_const hx] at hv
    have sq : (g x-avg xs g)*(g x-avg xs g) ≤ c*c :=
      square_le (by grind) (by grind)
    have q := quadratic k z (g x-avg xs g) (Rat.le_trans sq hc)
    have hh := Rat.mul_le_mul_of_nonneg_left sq
      (Rat.mul_nonneg (show 0 ≤ constant k by have := constant_ge k; grind)
       (Rat.mul_nonneg (Rat.le_of_lt hl) (test_nn k z)))
    unfold A B L at *
    grind
  have h := avg_mono hx point
  rw [avg_scale hx, avg_linear hx] at h
  apply Rat.le_of_mul_le_mul_right _ hl
  change _ ≤ B * L
  grind
def energy (I : List Nat) (c : Nat → Rat) := integral I (fun i => c i * c i)
theorem energy_nn (I : List Nat) (c : Nat → Rat) : 0 ≤ energy I c := by
  induction I with
  | nil => exact Rat.le_refl
  | cons i I ih =>
    change 0 ≤ c i*c i + energy I c
    have := sqnn (c i)
    grind
private theorem absorb {a b x y : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hy : 0 ≤ y) (hs : a+b ≤ 1)
    (h : (1-b)*x ≤ (1+a)*y) : (1-(a+b))*x ≤ y := by
  have u := Rat.mul_le_mul_of_nonneg_left h (show 0 ≤ 1-(a+b) by grind)
  have v := Rat.mul_nonneg (Rat.mul_nonneg ha (show 0 ≤ a+b by grind)) hy
  by_cases pos : 0 < 1-b
  · apply Rat.le_of_mul_le_mul_right _ pos
    grind
  · have e : 1-(a+b) = 0 := by grind
    rw [e, Rat.zero_mul]
    exact hy
private theorem singleton (x : α) (f : α → Rat) : avg [x] f = f x := by
  have h := recover (by simp : [x] ≠ []) f
  change avg [x] f * ((1:Rat)+0) = f x + 0 at h
  grind
theorem moment (w₀ : Assignment α) (choices : Nat → List α) (I : List Nat)
    (hne : ∀ i ∈ I, choices i ≠ []) (f : Assignment α → Rat) (c : Nat → Rat)
    (lip : ∀ i ∈ I, ∀ w v, (∀ j, j ≠ i → w j = v j) → f w ≤ f v + c i)
    (k : Nat) (small : constant k * energy I c ≤ 1) (z : Rat) :
    (1-constant k * energy I c) * avg (productSpace w₀ choices I)
      (fun w => test k (z + (f w - avg (productSpace w₀ choices I) f))) ≤ test k z := by
  induction I generalizing f z with
  | nil =>
    rw [productSpace, singleton, singleton]
    have e : energy [] c = 0 := rfl
    simp only [e, Rat.mul_zero, Rat.sub_self, Rat.add_zero]
    grind
  | cons i I ih =>
    let W := productSpace w₀ choices I
    let xs := choices i
    have hn : ∀ j ∈ I, choices j ≠ [] := fun j hj => hne j (.tail i hj)
    have hw : W ≠ [] := nonempty_product w₀ choices I hn
    have hx : xs ≠ [] := hne i (by simp)
    let F (x : α) (w : Assignment α) := f (setCoord i x w)
    let g (x : α) := avg W (F x)
    have hg : ∀ x y, g x ≤ g y + c i := by
      intro x y
      unfold g
      rw [← avg_shift hw]
      apply avg_mono hw
      intro w
      exact lip i (by simp) _ _ (fun j hj => by simp [setCoord, hj])
    have ha : 0 ≤ constant k * (c i*c i) :=
      Rat.mul_nonneg (by have := constant_ge k; grind) (sqnn _)
    have hb : 0 ≤ constant k * energy I c :=
      Rat.mul_nonneg (by have := constant_ge k; grind) (energy_nn _ _)
    have en : energy (i::I) c = c i*c i + energy I c := rfl
    rw [en, Rat.mul_add] at small ⊢
    have hc : c i*c i ≤ 1 := by
      have h := Rat.mul_le_mul_of_nonneg_right (constant_ge k) (sqnn (c i))
      grind
    have small' : constant k * energy I c ≤ 1 := by grind
    have cond : ∀ x, (1-constant k*energy I c) *
        avg W (fun w => test k (z + (F x w - avg xs g))) ≤
        test k (z + (g x - avg xs g)) := by
      intro x
      have lip' : ∀ j ∈ I, ∀ w v, (∀ l, l ≠ j → w l = v l) → F x w ≤ F x v + c j := by
        intro j hj w v eq
        apply lip j (.tail i hj)
        intro l hl
        simp [setCoord, eq l hl]
      have bound := ih hn (F x) lip' small' (z + (g x - avg xs g))
      have simplify : (fun w => test k (z+(g x-avg xs g)+(F x w - avg W (F x)))) =
          (fun w => test k (z+(F x w-avg xs g))) := by
        funext w
        change test k (z+(g x-avg xs g)+(F x w-g x)) = _
        congr 1
        grind
      change (1-constant k*energy I c) *
        avg W (fun w => test k (z+(g x-avg xs g)+(F x w - avg W (F x)))) ≤ _ at bound
      rw [simplify] at bound
      exact bound
    have hcnd := avg_mono hx cond
    rw [avg_scale hx] at hcnd
    have hu := Rat.le_trans hcnd (increment hx g (c i) hg hc k z)
    rw [productSpace, avg_extend hw i hx f, avg_extend hw i hx]
    exact absorb ha hb (test_nn k z) small hu
theorem indicator (W : List α) (bad : α → Bool) :
    integral W (fun w => if bad w then 1 else 0) = mass bad W := by
  induction W with
  | nil => rfl
  | cons w W ih =>
    change (if bad w then 1 else 0) + integral W (fun w => if bad w then 1 else 0) = _
    rw [ih]
    rfl
theorem total_count (W : List (Assignment α)) : count W = total W :=
  indicator W (fun _ => true)
private theorem test_zero (k : Nat) : test k 0 = 1 := by
  induction k with
  | zero => exact Rat.pow_zero _
  | succ k ih =>
    unfold test at *
    rw [Rat.pow_succ, ih]
    grind
theorem concentration (w₀ : Assignment α) (choices : Nat → List α) (I : List Nat)
    (hne : ∀ i ∈ I, choices i ≠ []) (f : Assignment α → Rat) (c : Nat → Rat)
    (lip : ∀ i ∈ I, ∀ w v, (∀ j, j ≠ i → w j = v j) → f w ≤ f v + c i)
    (k : Nat) (small : 2 * constant k * energy I c ≤ 1) (bad : Assignment α → Bool)
    (q : Rat) (hq : 0 ≤ q)
    (tail : ∀ w, bad w = true → 2 ≤ q * test k (f w - avg (productSpace w₀ choices I) f)) :
    mass bad (productSpace w₀ choices I) ≤ q * total (productSpace w₀ choices I) := by
  let W := productSpace w₀ choices I
  let D (w : Assignment α) := test k (f w - avg W f)
  have hW : W ≠ [] := nonempty_product w₀ choices I hne
  have hD : 0 ≤ avg W D := by
    rw [← avg_const hW 0]
    exact avg_mono hW (fun _ => test_nn _ _)
  have m := moment w₀ choices I hne f c lip k (by grind) 0
  simp only [Rat.zero_add, test_zero] at m
  change (1-constant k * energy I c) * avg W D ≤ 1 at m
  have upper : avg W D ≤ 2 := by
    have h := Rat.mul_le_mul_of_nonneg_right small hD
    grind
  let J (w : Assignment α) : Rat := if bad w then 1 else 0
  have point : ∀ w, 2 * J w ≤ q * D w := by
    intro w
    unfold J
    split
    next h => rw [Rat.mul_one]; exact tail w h
    next => rw [Rat.mul_zero]; exact Rat.mul_nonneg hq (test_nn _ _)
  have h := avg_mono hW point
  rw [avg_scale hW, avg_scale hW] at h
  have h1 := Rat.le_trans h (Rat.mul_le_mul_of_nonneg_left upper hq)
  have h2 : avg W J ≤ q := by grind
  have h3 := Rat.mul_le_mul_of_nonneg_right h2 (Rat.le_of_lt (count_pos hW))
  rw [recover hW, total_count] at h3
  rw [← indicator]
  exact h3
end Concentration
-- Mean
namespace Marking
open SourceLLL Concentration
private theorem integral_add (W : List Mark) (f g : Mark → Rat) :
    integral W (fun m => f m + g m) = integral W f + integral W g := by
  induction W with
  | nil => simp [integral, Rat.add_zero]
  | cons w W ih =>
    simp only [integral, List.map_cons, List.sum_cons] at *
    grind
variable (I : List Nat) (C : Nat → Nat → Bool) (w : Nat → Nat)
private def part (J : List Nat) (m : Mark) : Rat :=
  (Anchors.total J (fun i => if Anchors.Retained I C m i then w i else 0) : Rat)
private theorem sum_cons (W : List Mark) (i : Nat) (J : List Nat) :
    integral W (part I C w (i :: J)) =
      (w i : Rat) * mass (kept I C i) W + integral W (part I C w J) := by
  let f (m : Mark) : Rat := if kept I C i m then 1 else 0
  have heq : part I C w (i::J) = fun m => (w i : Rat) * f m + part I C w J m := by
    funext m
    simp only [part, Anchors.total, List.map_cons, List.sum_cons, Rat.natCast_add]
    by_cases hi : Anchors.Retained I C m i
    · have hk : kept I C i m = true := decide_eq_true hi
      simp [f,hi,hk,Rat.mul_one]
    · have hk : kept I C i m = false := decide_eq_false hi
      simp [f,hi,hk,Rat.mul_zero]
  have hlin := integral_linear W f (w i : Rat) 0
  simp only [Rat.zero_mul, Rat.add_zero] at hlin
  rw [heq, integral_add, hlin, ← indicator]
variable {coins : List Bool} {p : Rat}
theorem expected_mass (law : coinLaw coins p) (M S : Nat)
    (deg : ∀ i ∈ I, I.countP (C i) ≤ M) (norm : Anchors.total I w = S) :
    p * (1 - (M : Rat) * p) * (S : Rat) ≤
      avg (draws coins I) (fun m => (Anchors.mass I C w m : Rat)) ∧
    avg (draws coins I) (fun m => (Anchors.mass I C w m : Rat)) ≤ p * (S : Rat) := by
  let W := draws coins I
  have hw : W ≠ [] := nonempty_product _ _ I (fun _ _ => law.1)
  have aux : ∀ J : List Nat, J.Sublist I →
      p * (1 - (M : Rat) * p) * (Anchors.total J w : Rat) * total W ≤
        integral W (part I C w J) ∧
      integral W (part I C w J) ≤ p * (Anchors.total J w : Rat) * total W := by
    intro J
    induction J with
    | nil =>
      intro _
      have hz : integral W (part I C w []) = 0 := by
        have h := recover hw (fun _ => 0)
        rw [avg_const hw, Rat.zero_mul] at h
        exact h.symm
      rw [hz]
      simp [Anchors.total, Rat.mul_zero, Rat.zero_mul]
    | cons i J ih =>
      intro sub
      have hi : i ∈ I := sub.subset (.head _)
      have hs := ih ((List.Sublist.cons i (.refl J)).trans sub)
      obtain ⟨h₁,h₂⟩ := retention law I C M i hi (deg i hi)
      have low := Rat.mul_le_mul_of_nonneg_left h₁ (Rat.natCast_nonneg (a := w i))
      have high := Rat.mul_le_mul_of_nonneg_left h₂ (Rat.natCast_nonneg (a := w i))
      have he : Anchors.total (i::J) w = w i + Anchors.total J w := rfl
      rw [sum_cons, he, Rat.natCast_add]
      unfold W at *
      constructor <;> grind
  obtain ⟨lo,hi⟩ := aux I (.refl _)
  rw [norm] at lo hi
  constructor <;> apply Rat.le_of_mul_le_mul_right _ (count_pos hw) <;>
    rw [recover hw, total_count]
  · exact lo
  · exact hi
end Marking
-- AnchorScale
namespace Concentration
theorem scaled_energy (I : List Nat) (u : Nat → Nat) (t : Rat) :
    energy I (fun i => t * (u i : Rat)) =
    (t*t) * (Anchors.total I (fun i => u i ^ 2) : Rat) := by
  induction I with
  | nil =>
    change (0:Rat) = t*t*((0:Nat):Rat)
    grind
  | cons i I ih =>
    change t * (u i:Rat) * (t * (u i:Rat)) + energy I (fun j => t * (u j : Rat)) =
      t*t*((u i ^ 2 + Anchors.total I (fun j => u j ^ 2) : Nat):Rat)
    rw [ih, Rat.natCast_add, Nat.pow_two, Rat.natCast_mul]
    grind
theorem anchor_scale (I : List Nat) (C : Nat → Nat → Bool) (w : Nat → Nat)
    {M W S : Nat} (reflC : ∀ i, C i i = true) (symC : ∀ i k, C i k = C k i)
    (degree : ∀ i ∈ I, I.countP (C i) ≤ M) (cap : ∀ i ∈ I, w i ≤ W)
    (norm : Anchors.total I w = S) (t : Rat) (ht : 0 ≤ t) :
    (∀ i ∈ I, ∀ u v : Nat → Bool, (∀ j, j ≠ i → u j = v j) →
      t * (Anchors.mass I C w u : Rat) ≤
      t * (Anchors.mass I C w v : Rat) + t * (Anchors.influence I C w i : Rat)) ∧
    energy I (fun i => t * (Anchors.influence I C w i : Rat)) ≤
      (t*t) * ((M:Rat)^2 * (W:Rat) * (S:Rat)) := by
  obtain ⟨lip, cost⟩ := Anchors.bounded_differences I C w reflC symC degree cap norm
  constructor
  · intro i _ u v same
    have h := Rat.natCast_le_natCast.mpr (lip i u v same).1
    rw [Rat.natCast_add] at h
    rw [← Rat.mul_add]
    exact Rat.mul_le_mul_of_nonneg_left h ht
  · rw [scaled_energy]
    have h := Rat.natCast_le_natCast.mpr cost
    rw [Rat.natCast_mul, Rat.natCast_mul, Rat.natCast_pow] at h
    exact Rat.mul_le_mul_of_nonneg_left h (sqnn _)
end Concentration
-- AnchorTail
namespace Concentration
theorem pow_mono {x y : Rat} (k : Nat) (hx : 0 ≤ x) (h : x ≤ y) :
    x^k ≤ y^k := by
  induction k with
  | zero => rw [Rat.pow_zero, Rat.pow_zero] <;> exact Rat.le_refl
  | succ k ih =>
    rw [Rat.pow_succ, Rat.pow_succ]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ih hx)
      (Rat.mul_le_mul_of_nonneg_left h (Rat.pow_nonneg (Rat.le_trans hx h)))
theorem anchor_tail {x y z p t b : Rat} {M D k : Nat}
    (ht : 0 ≤ t) (hb : 0 ≤ b) (hr : t * p * z = 4 * b)
    (hp : 4 * (M:Rat) * p ≤ 1)
    (low : p * (1 - (M:Rat) * p) * z ≤ y) (high : y ≤ p * z)
    (bad : ¬ (p * z ≤ 2 * x ∧ x ≤ 2 * p * z))
    (decay : 8 * ((D:Rat)+1) ≤ (1 + b*b)^k) :
    2 ≤ (1 / (4 * ((D:Rat)+1))) * test k (t*x - t*y) := by
  have low' : 3*b ≤ t*y := by
    have lo := Rat.mul_le_mul_of_nonneg_left low ht
    have e : t * (p * (1 - (M:Rat) * p) * z) =
        t * p * z * (1 - (M:Rat) * p) := by grind
    rw [e, hr] at lo
    have h := Rat.mul_le_mul_of_nonneg_right hp hb
    grind
  have high' : t*y ≤ 4*b := by
    have := Rat.mul_le_mul_of_nonneg_left high ht
    grind
  have bound : b*b ≤ (t*x - t*y)*(t*x - t*y) := by
    by_cases l : p * z ≤ 2 * x
    · have hu : 2*p*z ≤ x := by grind
      have hu' := Rat.mul_le_mul_of_nonneg_left hu ht
      exact square_le (by grind) (by grind)
    · have hl : 2*x ≤ p*z := by grind
      have hl' := Rat.mul_le_mul_of_nonneg_left hl ht
      have hh : b*b ≤ (t*y-t*x)*(t*y-t*x) := square_le (by grind) (by grind)
      grind
  have h := Rat.le_trans decay (pow_mono k (by have := sqnn b; grind)
    (show 1+b*b ≤ 1+(t*x-t*y)*(t*x-t*y) by grind))
  have pos : 0 < 4*((D:Rat)+1) := by have := Rat.natCast_nonneg (a:=D); grind
  have div : (1 / (4 * ((D:Rat)+1))) * (4 * ((D:Rat)+1)) = 1 :=
    Rat.div_mul_cancel (by grind)
  apply Rat.le_of_mul_le_mul_right _ pos
  unfold test
  rw [Rat.mul_comm (1/(4*((D:Rat)+1))), Rat.mul_assoc, div, Rat.mul_one]
  grind
end Concentration
-- Simultaneous
namespace Marking
open SourceLLL Concentration
variable {coins : List Bool} {p b t : Rat} {M W S R H D k : Nat}
def bad (I : List Nat) (C : Nat → Nat → Bool) (p : Rat) (S : Nat)
    (w : Nat → Nat) (m : Mark) : Bool :=
  let z : Rat := Anchors.mass I C w m
  decide (¬ (p * (S : Rat) ≤ 2 * z ∧ z ≤ 2 * p * (S : Rat)))
theorem single_row (I : List Nat) (C : Nat → Nat → Bool) (w : Nat → Nat)
    (law : coinLaw coins p)
    (reflC : ∀ i, C i i = true) (symC : ∀ i j, C i j = C j i)
    (degree : ∀ i ∈ I, I.countP (C i) ≤ M)
    (cap : ∀ i ∈ I, w i ≤ W) (norm : Anchors.total I w = S)
    (ht : 0 ≤ t) (hb : 0 ≤ b) (hr : t * p * (S : Rat) = 4 * b)
    (hp : 4 * (M : Rat) * p ≤ 1)
    (small : 2 * constant k * (t*t*((M:Rat)^2 * (W:Rat) * (S:Rat))) ≤ 1)
    (decay : 8 * ((D : Rat) + 1) ≤ (1 + b*b)^k) :
    mass (bad I C p S w) (draws coins I) ≤
      (1 / (4 * ((D : Rat) + 1))) * total (draws coins I) := by
  obtain ⟨lip,en⟩ := anchor_scale I C w reflC symC degree cap norm t ht
  have hsmall := Rat.le_trans
    (Rat.mul_le_mul_of_nonneg_left en (show 0 ≤ 2 * constant k by
      have := constant_ge k
      grind)) small
  have hq : 0 ≤ (1:Rat) / (4 * ((D : Rat) + 1)) := by
    have den : 0 < 4 * ((D : Rat) + 1) := by
      have nn : 0 ≤ (D : Rat) := Rat.natCast_nonneg
      grind
    apply Rat.le_of_mul_le_mul_right _ den
    rw [Rat.zero_mul, Rat.div_mul_cancel (by grind)]
    decide
  let f (m : Mark) := (Anchors.mass I C w m : Rat)
  let c (i : Nat) := t * (Anchors.influence I C w i : Rat)
  apply concentration (fun _ => false) (fun _ => coins) I (fun _ _ => law.1)
    (fun m => t * f m) c lip k hsmall _ _ hq
  intro m hm
  have hW : draws coins I ≠ [] := nonempty_product _ _ I (fun _ _ => law.1)
  rw [avg_scale hW]
  obtain ⟨lo,hi⟩ := expected_mass I C w law M S degree norm
  exact anchor_tail ht hb hr hp lo hi (of_decide_eq_true hm) decay
theorem simultaneous {E : Type} [DecidableEq E]
    (I : List Nat) (C : Nat → Nat → Bool) (V : List E) (w : E → Nat → Nat)
    (law : coinLaw coins p)
    (reflC : ∀ i, C i i = true) (symC : ∀ i j, C i j = C j i)
    (degree : ∀ i ∈ I, I.countP (C i) ≤ M)
    (cap : ∀ v ∈ V, ∀ i ∈ I, w v i ≤ W)
    (norm : ∀ v ∈ V, Anchors.total I (w v) = S)
    (rows : ∀ v ∈ V, I.countP (fun i => decide (w v i ≠ 0)) ≤ R)
    (cols : ∀ i ∈ I, V.countP (fun v => decide (w v i ≠ 0)) ≤ H)
    (ht : 0 ≤ t) (hb : 0 ≤ b) (hr : t * p * (S : Rat) = 4 * b)
    (hp : 4 * (M : Rat) * p ≤ 1)
    (small : 2 * constant k * (t*t*((M:Rat)^2 * (W:Rat) * (S:Rat))) ≤ 1)
    (decay : 8 * ((((R*M)*(M*H) : Nat) : Rat) + 1) ≤ (1 + b*b)^k) :
    ∃ m ∈ draws coins I,
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j →
        Anchors.Retained I C m i → Anchors.Retained I C m j → C i j = false) ∧
      (∀ v ∈ V, p * (S : Rat) ≤ 2 * (Anchors.mass I C (w v) m : Rat) ∧
        (Anchors.mass I C (w v) m : Rat) ≤ 2 * p * (S : Rat)) := by
  let event (v : E) := bad I C p S (w v)
  have hs : ∀ v ∈ V, Supported (event v) (coords I C (w v)) := by
    intro v hv m m' h
    have he := supported_mass I C (w v) reflC symC m m' h
    simp only [event,bad,he]
  have hd := dependency_degree I C V w symC degree rows cols
  obtain ⟨m,hmem,hgood⟩ := symmetric_product_avoid event (fun v => coords I C (w v))
    (fun _ => false) (fun _ => coins) I (fun _ _ => law.1) _ V hs hd
    (fun v hv => single_row I C (w v) law reflC symC degree
      (cap v hv) (norm v hv) ht hb hr hp small decay)
  refine ⟨m,hmem,?_,?_⟩
  · exact fun _ _ _ hj hne hi' hj' => Anchors.separated I C hj (Ne.symm hne) hi' hj'
  · intro v hv
    simpa [event,bad] using hgood v hv
end Marking
-- Parameters
namespace Concentration
private theorem pow_add (b : Rat) (i j : Nat) : b^(i+j) = b^i * b^j := by
  induction j with
  | zero => rw [Nat.add_zero, Rat.pow_zero, Rat.mul_one]
  | succ j ih =>
    rw [Nat.add_succ, Rat.pow_succ, ih, Rat.pow_succ b j, Rat.mul_assoc]
private theorem pow_exp {b : Rat} (hb : 1 ≤ b) {i j : Nat} (h : i ≤ j) :
    b^i ≤ b^j := by
  induction h with
  | refl => exact Rat.le_refl
  | step h ih =>
    rename_i m
    rw [Rat.pow_succ]
    apply Rat.le_trans ih
    have h := Rat.mul_le_mul_of_nonneg_left hb
      (Rat.pow_nonneg (n:=m) (show 0 ≤ b by grind))
    rw [Rat.mul_one] at h
    exact h
private theorem pmul {a b c d : Rat} (hac : a ≤ c) (hbd : b ≤ d)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : a*b ≤ c*d :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hac hb)
    (Rat.mul_le_mul_of_nonneg_left hbd (Rat.le_trans ha hac))
theorem dependency_decay {b : Rat} {D L k : Nat}
    (hb : 4 ≤ b) (hd : (D:Rat) ≤ b^L) (hk : L+1 ≤ k) :
    8 * ((D:Rat)+1) ≤ (1+b*b)^k := by
  have hb1 : 1 ≤ b := by grind
  have h := pow_exp hb1 (Nat.zero_le L)
  rw [Rat.pow_zero] at h
  have h4 : 16 ≤ b*b := by
    have := pmul hb hb (by decide) (by decide)
    grind
  calc
    _ ≤ b^L * (b*b) := by
      have := Rat.mul_le_mul_of_nonneg_left h4 (show 0 ≤ b^L by grind)
      grind
    _ = b^(L+2) := by rw [pow_add, Rat.pow_succ b 1, Rat.pow_succ b 0, Rat.pow_zero, Rat.one_mul]
    _ ≤ b^(k+k) := pow_exp hb1 (by omega)
    _ = (b*b)^k := by
      rw [pow_add]
      clear hk
      induction k with
      | zero => rw [Rat.pow_zero, Rat.pow_zero, Rat.one_mul]
      | succ k ih =>
        rw [Rat.pow_succ, Rat.pow_succ (b*b), ← ih]
        grind
    _ ≤ _ := pow_mono k (sqnn _) (by grind)
theorem sparse_mark {b p : Rat} {M j K : Nat}
    (hb : 4 ≤ b) (hp : 0 ≤ p) (hprob : p*b^K = 1)
    (hm : (M:Rat) ≤ b^j) (hK : j+1 ≤ K) :
    4*(M:Rat)*p ≤ 1 := by
  have h : 4*(M:Rat) ≤ b^K := by
    apply Rat.le_trans _ (pow_exp (b:=b) (by grind) hK)
    rw [Rat.pow_succ, Rat.mul_comm (b^j)]
    exact pmul hb hm (by decide) Rat.natCast_nonneg
  have := Rat.mul_le_mul_of_nonneg_right h hp
  grind
private theorem positive_pow {b : Rat} (hb : 4 ≤ b) (B : Nat) : 0 < b^B := by
  have h := pow_exp (show 1 ≤ b by grind) (Nat.zero_le B)
  rw [Rat.pow_zero] at h
  grind
theorem energy_budget {b p t C : Rat} {M W S j K B k : Nat}
    (hb : 4 ≤ b) (hC : 0 ≤ C) (hbig : 64*C*constant k ≤ b)
    (hm : (M:Rat) ≤ b^j) (hw : (W:Rat)*b^B ≤ 2*C*b*(S:Rat))
    (hprob : p*b^K = 1) (ht : t*p*(S:Rat) = 4*b)
    (hB : 2*K+2*j+4 ≤ B) :
    2 * constant k * ((t*t) * ((M:Rat)^2 * (W:Rat) * (S:Rat))) ≤ 1 := by
  have hn : 0 ≤ b := by grind
  have hk : 0 ≤ constant k := by have := constant_ge k; grind
  have scale : t*(S:Rat) = 4*b^(K+1) := by
    calc
      _ = t*(S:Rat)*(p*b^K) := by rw [hprob, Rat.mul_one]
      _ = (t*p*(S:Rat))*b^K := by grind
      _ = _ := by rw [ht, Rat.pow_succ]; grind
  have h0 : 0 ≤ 2*constant k*(t*t)*(M:Rat)^2*(S:Rat) :=
    Rat.mul_nonneg (Rat.mul_nonneg
      (Rat.mul_nonneg (Rat.mul_nonneg (by decide) hk) (sqnn _))
      (Rat.pow_nonneg Rat.natCast_nonneg)) Rat.natCast_nonneg
  have ha := pmul hbig (pow_mono 2 Rat.natCast_nonneg hm)
    (Rat.mul_nonneg (Rat.mul_nonneg (by decide) hC) hk)
    (Rat.pow_nonneg Rat.natCast_nonneg)
  have hz : 0 ≤ b * (b^(K+1) * b^(K+1)) := Rat.mul_nonneg hn (sqnn _)
  apply Rat.le_of_mul_le_mul_right _ (positive_pow hb B)
  rw [Rat.one_mul]
  calc
    _ = (2*constant k*(t*t)*(M:Rat)^2*(S:Rat))*((W:Rat)*b^B) := by grind only
    _ ≤ (2*constant k*(t*t)*(M:Rat)^2*(S:Rat))*(2*C*b*(S:Rat)) :=
      Rat.mul_le_mul_of_nonneg_left hw h0
    _ = 4*C*constant k*(M:Rat)^2*(b*((t*(S:Rat))*(t*(S:Rat)))) := by grind only
    _ = (64*C*constant k*(M:Rat)^2)*(b*(b^(K+1)*b^(K+1))) := by rw [scale]; grind only
    _ ≤ (b*(b^j)^2)*(b*(b^(K+1)*b^(K+1))) := Rat.mul_le_mul_of_nonneg_right ha hz
    _ = b^((j+j+1)+((K+1)+(K+1)+1)) := by
      rw [pow_add b (j+j+1), Rat.pow_succ b (j+j), Rat.pow_succ b ((K+1)+(K+1)),
        pow_add b j, pow_add b (K+1), Rat.pow_succ (b^j) 1, Rat.pow_succ (b^j) 0,
        Rat.pow_zero, Rat.one_mul]
      grind
    _ ≤ b^B := pow_exp (by grind) (by omega)
end Concentration
-- RationalWeights
namespace Marking
private theorem num_eq (x : Rat) (hx : 0 ≤ x) :
    x * (x.den : Rat) = (x.num.toNat : Rat) := by
  have h := Rat.num_divInt_den x
  rw [Rat.divInt_eq_div, Rat.intCast_natCast] at h
  have hd : 0 < (x.den : Rat) := Rat.natCast_pos.mpr x.den_pos
  calc
    _ = (x.num : Rat) / (x.den : Rat) * (x.den : Rat) := congrArg (· * (x.den : Rat)) h.symm
    _ = (x.num : Rat) := Rat.div_mul_cancel (Rat.ne_of_gt hd)
    _ = _ := by rw [← Rat.intCast_natCast, Int.toNat_of_nonneg (Rat.num_nonneg.mpr hx)]
private theorem common_denominator (L : List Rat) :
    ∃ S : Nat, 0 < S ∧ ∀ x ∈ L, 0 ≤ x → ∃ n : Nat, x * (S : Rat) = (n : Rat) := by
  induction L with
  | nil => exact ⟨1,by decide,by simp⟩
  | cons x L ih =>
    obtain ⟨S,hS,h⟩ := ih
    refine ⟨x.den*S,Nat.mul_pos x.den_pos hS,?_⟩
    intro y hy hn
    rw [Rat.natCast_mul]
    cases List.mem_cons.mp hy with
    | inl he =>
      subst y
      exact ⟨x.num.toNat * S, by rw [← Rat.mul_assoc, num_eq x hn, Rat.natCast_mul]⟩
    | inr hj =>
      obtain ⟨n,hk⟩ := h y hj hn
      exact ⟨n * x.den,by rw [Rat.mul_comm (x.den : Rat), ← Rat.mul_assoc, hk, Rat.natCast_mul]⟩
private theorem clear_denominators {E : Type} (I : List Nat) (V : List E) (w : E → Nat → Rat)
    (nn : ∀ v ∈ V, ∀ i ∈ I, 0 ≤ w v i) :
    ∃ (S : Nat) (u : E → Nat → Nat), 0 < (S : Rat) ∧
      ∀ v ∈ V, ∀ i ∈ I, (u v i : Rat) = w v i * (S : Rat) := by
  obtain ⟨S,hS,h⟩ := common_denominator (V.flatMap fun v => I.map (w v))
  refine ⟨S, fun v i => (w v i * (S : Rat)).num.toNat, Rat.natCast_pos.mpr hS, ?_⟩
  intro v hv i hi
  obtain ⟨n,hn⟩ := h (w v i) (List.mem_flatMap.mpr ⟨v,hv,List.mem_map.mpr ⟨i,hi,rfl⟩⟩)
    (nn v hv i hi)
  dsimp only
  rw [hn,Rat.num_natCast,Int.toNat_natCast]
private theorem total_scaled (I : List Nat) (u : Nat → Nat) (w : Nat → Rat) (S : Nat)
    (h : ∀ i ∈ I, (u i : Rat) = w i * (S : Rat)) :
    (Anchors.total I u : Rat) = Routes.total I w * (S : Rat) := by
  induction I with
  | nil => simp [Anchors.total,Rat.zero_mul]
  | cons i I ih =>
    have hh := ih (fun j hj => h j (.tail _ hj))
    change ((u i + Anchors.total I u : Nat) : Rat) = (w i + Routes.total I w) * (S : Rat)
    rw [Rat.natCast_add,h i (.head _),hh,Rat.add_mul]
def retainedWeight (I : List Nat) (C : Nat → Nat → Bool) (w : Nat → Rat) (m : Mark) : Rat :=
  Routes.total I (fun i => if Anchors.Retained I C m i then w i else 0)
private theorem mass_scaled (I : List Nat) (C : Nat → Nat → Bool) (m : Mark)
    (u : Nat → Nat) (w : Nat → Rat) (S : Nat)
    (h : ∀ i ∈ I, (u i : Rat) = w i * (S : Rat)) :
    (Anchors.mass I C u m : Rat) = retainedWeight I C w m * (S : Rat) := by
  apply total_scaled
  intro i hi
  by_cases hr : Anchors.Retained I C m i
  · simp [hr,h i hi]
  · simp [hr,Rat.zero_mul]
private theorem max_weight {E : Type} (I : List Nat) (V : List E) (u : E → Nat → Nat)
    (a d : Rat) (hd : 0 ≤ d)
    (h : ∀ v ∈ V, ∀ i ∈ I, (u v i : Rat) * a ≤ d) :
    ∃ W : Nat, (W : Rat) * a ≤ d ∧ ∀ v ∈ V, ∀ i ∈ I, u v i ≤ W := by
  let L := 0 :: V.flatMap (fun v => I.map (u v))
  cases hmax : L.max? with
  | none => have := List.max?_eq_none_iff.mp hmax; simp [L] at this
  | some W =>
    obtain ⟨hw,le⟩ := List.max?_eq_some_iff.mp hmax
    refine ⟨W,?_,?_⟩
    · cases List.mem_cons.mp hw with
      | inl hz => subst W; simpa [Rat.zero_mul] using hd
      | inr ht =>
        obtain ⟨v,hv,hm⟩ := List.mem_flatMap.mp ht
        obtain ⟨i,hi,he⟩ := List.mem_map.mp hm
        rw [← he]
        exact h v hv i hi
    · intro v hv i hi
      exact le _ (.tail _ (List.mem_flatMap.mpr ⟨v,hv,List.mem_map.mpr ⟨i,hi,rfl⟩⟩))
private theorem nonzero_scaled {u : Nat} {w x : Rat} (hx : 0 < x) (h : (u:Rat) = w*x) :
    decide (u ≠ 0) = true ↔ decide (w ≠ 0) = true := by
  simp only [decide_eq_true_eq]
  have he : (u : Rat) = 0 ↔ u = 0 := Rat.natCast_inj
  constructor
  · intro hu hw
    rw [hw,Rat.zero_mul] at h
    exact hu (he.mp h)
  · intro hw hu
    have hm : w*x = 0 := h.symm.trans (he.mpr hu)
    have hz : w = 0 := by
      rw [← Rat.mul_div_cancel (a := w) (Rat.ne_of_gt hx), hm, Rat.div_def, Rat.zero_mul]
    exact hw hz
def coinsPow (b K : Nat) := true :: List.replicate (b^K-1) false
def markProb (b K : Nat) : Rat := 1 / ((b : Rat)^K)
theorem power_law {b K : Nat} (hb : 0 < b) :
    coinLaw (coinsPow b K) (markProb b K) ∧ 0 ≤ markProb b K ∧
    markProb b K * (b : Rat)^K = 1 := by
  have hpow : 0 < b^K := Nat.pow_pos hb
  have pos : 0 < (b : Rat)^K := by rw [← Rat.natCast_pow]; exact Rat.natCast_pos.mpr hpow
  have hq : markProb b K * (b : Rat)^K = 1 := Rat.div_mul_cancel (Rat.ne_of_gt pos)
  refine ⟨?_,?_,hq⟩
  · have hh : ((b^K - 1 : Nat) : Rat) + 1 = (b : Rat)^K := by
      change ((b^K - 1 : Nat) : Rat) + ((1 : Nat) : Rat) = _
      rw [← Rat.natCast_add,Nat.sub_add_cancel hpow,Rat.natCast_pow]
    have law := coinLaw.uniform (b^K - 1)
    rw [hh] at law
    exact law
  · apply Rat.le_of_mul_le_mul_right _ pos
    rw [Rat.zero_mul,hq]
    decide
open Concentration
theorem rational_marking {E : Type} [DecidableEq E]
    (I : List Nat) (F : Nat → Nat → Bool) (V : List E) (w : E → Nat → Rat)
    (b C M R H j K B L : Nat)
    (reflC : ∀ i, F i i = true) (symC : ∀ i j, F i j = F j i)
    (degree : ∀ i ∈ I, I.countP (F i) ≤ M)
    (cap : ∀ v ∈ V, ∀ i ∈ I, w v i * (b : Rat)^B ≤ 2 * (C : Rat) * (b : Rat))
    (norm : ∀ v ∈ V, Routes.total I (w v) = 1)
    (nn : ∀ v ∈ V, ∀ i ∈ I, 0 ≤ w v i)
    (rows : ∀ v ∈ V, I.countP (fun i => decide (w v i ≠ 0)) ≤ R)
    (cols : ∀ i ∈ I, V.countP (fun v => decide (w v i ≠ 0)) ≤ H)
    (hb : 4 ≤ b) (hbig : 64 * (C : Rat) * constant (L+1) ≤ (b : Rat))
    (hm : M ≤ b^j) (hd : (R*M)*(M*H) ≤ b^L)
    (hK : j+1 ≤ K) (hB : 2*K + 2*j + 4 ≤ B) :
    ∃ m ∈ draws (coinsPow b K) I,
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j →
        Anchors.Retained I F m i → Anchors.Retained I F m j → F i j = false) ∧
      (∀ v ∈ V, markProb b K ≤ 2 * retainedWeight I F (w v) m ∧
        retainedWeight I F (w v) m ≤ 2 * markProb b K) := by
  obtain ⟨S,u,hS,hu⟩ := clear_denominators I V w nn
  have hcap : ∀ v ∈ V, ∀ i ∈ I,
      (u v i : Rat) * (b : Rat)^B ≤ 2 * (C : Rat) * (b : Rat) * (S : Rat) := by
    intro v hv i hi
    rw [hu v hv i hi, Rat.mul_assoc, Rat.mul_comm (S:Rat), ← Rat.mul_assoc]
    exact Rat.mul_le_mul_of_nonneg_right (cap v hv i hi) (Rat.le_of_lt hS)
  obtain ⟨W,hW,bound⟩ := max_weight I V u _ _ (by
    exact Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by decide)
      Rat.natCast_nonneg) Rat.natCast_nonneg) Rat.natCast_nonneg) hcap
  have hnorm : ∀ v ∈ V, Anchors.total I (u v) = S := by
    intro v hv
    apply Rat.natCast_inj.mp
    rw [total_scaled I (u v) (w v) S (hu v hv),norm v hv,Rat.one_mul]
  have hrows : ∀ v ∈ V, I.countP (fun i => decide (u v i ≠ 0)) ≤ R := by
    intro v hv
    rw [List.countP_congr (q := fun i => decide (w v i ≠ 0))
      (fun i hi => nonzero_scaled hS (hu v hv i hi))]
    exact rows v hv
  have hcols : ∀ i ∈ I, V.countP (fun v => decide (u v i ≠ 0)) ≤ H := by
    intro i hi
    rw [List.countP_congr (q := fun v => decide (w v i ≠ 0))
      (fun v hv => nonzero_scaled hS (hu v hv i hi))]
    exact cols i hi
  have hb' : 4 ≤ (b : Rat) := Rat.natCast_le_natCast.mpr hb
  have hm' : (M : Rat) ≤ (b : Rat)^j := by
    rw [← Rat.natCast_pow]
    exact Rat.natCast_le_natCast.mpr hm
  have hd' : (((R*M)*(M*H) : Nat) : Rat) ≤ (b : Rat)^L := by
    rw [← Rat.natCast_pow]
    exact Rat.natCast_le_natCast.mpr hd
  obtain ⟨law,hp,hp'⟩ := power_law (K:=K) (b:=b) (by omega)
  let t : Rat := 4 * (b : Rat) * (b : Rat)^K / (S : Rat)
  have htS : t * (S : Rat) = 4 * (b : Rat) * (b : Rat)^K :=
    Rat.div_mul_cancel (Rat.ne_of_gt hS)
  have ht : 0 ≤ t := by
    apply Rat.le_of_mul_le_mul_right _ hS
    rw [Rat.zero_mul,htS]
    exact Rat.mul_nonneg (Rat.mul_nonneg (by decide) Rat.natCast_nonneg)
      (Rat.pow_nonneg Rat.natCast_nonneg)
  have hts : t * markProb b K * (S : Rat) = 4 * (b : Rat) := by
    rw [Rat.mul_assoc, Rat.mul_comm (markProb b K), ← Rat.mul_assoc, htS,
      Rat.mul_assoc, Rat.mul_comm ((b:Rat)^K), hp', Rat.mul_one]
  have sparse := sparse_mark hb' hp hp' hm' hK
  have small := energy_budget hb' Rat.natCast_nonneg hbig hm' hW hp' hts hB
  have decay := dependency_decay hb' hd' (Nat.le_refl (L+1))
  obtain ⟨m,hmem,hsep,good⟩ := simultaneous I F V u law reflC symC degree bound hnorm
    hrows hcols ht Rat.natCast_nonneg hts sparse small decay
  refine ⟨m,hmem,hsep,?_⟩
  intro v hv
  obtain ⟨lo,hi⟩ := good v hv
  rw [mass_scaled I F m _ _ _ (hu v hv)] at lo hi
  constructor
  · apply Rat.le_of_mul_le_mul_right _ hS
    rw [Rat.mul_assoc (2 : Rat)]
    exact lo
  · exact Rat.le_of_mul_le_mul_right hi hS
end Marking
-- TerminalExtraction
namespace Marking
open Routes
variable {V : Type}
private theorem unique_index {J : List Nat} {U : Nat → List V}
    (nd : (J.flatMap U).Nodup) {i j : Nat} (hi : i ∈ J) (hj : j ∈ J)
    {x : V} (hxi : x ∈ U i) (hxj : x ∈ U j) : i = j := by
  induction J with
  | nil => contradiction
  | cons a J ih =>
    rw [List.flatMap_cons, List.nodup_append] at nd
    rcases List.mem_cons.mp hi with h|hi <;> rcases List.mem_cons.mp hj with h'|hj
    · exact h.trans h'.symm
    · subst i
      exact False.elim (nd.2.2 x hxi x (List.mem_flatMap.mpr ⟨j,hj,hxj⟩) rfl)
    · subst j
      exact False.elim (nd.2.2 x hxj x (List.mem_flatMap.mpr ⟨i,hi,hxi⟩) rfl)
    · exact ih nd.2.1 hi hj
private theorem filtered_total (I : List Nat) (q : Nat → Bool) (w : Nat → Rat) :
    total (I.filter q) w = total I (fun i => if q i then w i else 0) := by
  induction I with
  | nil => rfl
  | cons i I ih =>
    cases h : q i <;> simp [h,ih,Rat.zero_add]
def selected (I : List Nat) (F : Nat → Nat → Bool) (m : Mark) :=
  I.filter fun i => kept I F i m
theorem mem_selected {I : List Nat} {F : Nat → Nat → Bool} {m : Mark} {i : Nat} :
    i ∈ selected I F m ↔ i ∈ I ∧ Anchors.Retained I F m i := by
  rw [selected,List.mem_filter]
  exact and_congr_right fun _ => ⟨of_decide_eq_true,decide_eq_true⟩
theorem selected_total (I : List Nat) (F : Nat → Nat → Bool) (m : Mark) (w : Nat → Rat) :
    total (selected I F m) w = retainedWeight I F w m := by
  rw [selected,filtered_total,retainedWeight]
  apply total_eq
  intro i hi
  by_cases hr : Anchors.Retained I F m i
  · rw [if_pos (show kept I F i m = true from decide_eq_true hr),if_pos hr]
  · rw [if_neg (show kept I F i m ≠ true from fun h => hr (of_decide_eq_true h)),if_neg hr]
variable {A : List V} {P : V → V → Rat} {ρ : Rat} {b C T : Nat} {p : Rat}
theorem extract [DecidableEq V] (I : List Nat) (F : Nat → Nat → Bool) (U : Nat → List V)
    (m : Mark) (simple : A.Nodup) (part : (I.flatMap U).Perm A)
    (nonempty : A ≠ []) (hb : 0 < b) (hC : 1 ≤ C) (hp : 0 < p)
    (size : ∀ i ∈ I, b ≤ (U i).length ∧ (U i).length ≤ C*b)
    (good : ∀ x ∈ A, p ≤ 2 * retainedWeight I F (fun i => total (U i) (transition A P T x)) m ∧
      retainedWeight I F (fun i => total (U i) (transition A P T x)) m ≤ 2*p) :
    ∃ R : Terminals (selected I F m) A (b:Rat) (C:Rat),
      (∀ i ∈ selected I F m, R.block i = U i) ∧
      (∀ i, i ∉ selected I F m → R.block i = []) ∧ R.Late P T p := by
  classical
  let J := selected I F m
  let O := (I.filter fun i => !(kept I F i m)).flatMap U
  have cov : A.Perm (J.flatMap U ++ O) := by
    have h := (List.filter_append_perm (fun i => kept I F i m) I).flatMap_right U
    rw [List.flatMap_append] at h
    exact part.symm.trans h.symm
  have hd := List.nodup_append.mp (cov.nodup simple)
  let label (x : V) := if h : ∃ i ∈ J, x ∈ U i then some (Classical.choose h) else none
  have inner : ∀ i ∈ J, ∀ x ∈ U i, label x = some i := by
    intro i hi x hx
    have he : ∃ j ∈ J, x ∈ U j := ⟨i,hi,hx⟩
    rw [show label x = _ from dif_pos he]
    obtain ⟨hj,hxj⟩ := Classical.choose_spec he
    exact congrArg some (unique_index hd.1 hj hi hxj hx)
  have outer : ∀ x ∈ O, label x = none := by
    intro x hx
    have hn : ¬∃ i ∈ J, x ∈ U i := by
      intro he
      exact hd.2.2 x (List.mem_flatMap.mpr he) x hx rfl
    exact dif_neg hn
  have g : ∀ x ∈ A, p/2 ≤ total (J.flatMap U) (transition A P T x) ∧
      total (J.flatMap U) (transition A P T x) ≤ 2*p := by
    intro x hx
    rw [total_flat,selected_total]
    obtain ⟨lo,hi⟩ := good x hx
    refine ⟨?_,hi⟩
    apply Rat.le_of_mul_le_mul_right _ (show (0:Rat) < 2 by decide)
    rw [Rat.div_mul_cancel (by decide : (2:Rat) ≠ 0),Rat.mul_comm]
    exact lo
  have hJ : J ≠ [] := by
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ nonempty
    have h := (g x hx).1
    intro hnull
    rw [hnull,List.flatMap_nil,total_nil] at h
    have hh := Rat.mul_le_mul_of_nonneg_right h (show (0:Rat) ≤ 2 by decide)
    rw [Rat.div_mul_cancel (by decide : (2:Rat) ≠ 0),Rat.zero_mul] at hh
    grind
  have sizes : ∀ i ∈ J, (b:Rat) ≤ (U i).length ∧ ((U i).length:Rat) ≤ (C:Rat)*(b:Rat) := by
    intro i hi
    obtain ⟨hl,hu⟩ := size i (mem_selected.mp hi).1
    rw [← Rat.natCast_mul]
    exact ⟨Rat.natCast_le_natCast.mpr hl, Rat.natCast_le_natCast.mpr hu⟩
  let B (i : Nat) := if i ∈ J then U i else []
  have eq : ∀ i ∈ J, B i = U i := fun i hi => if_pos hi
  have off : ∀ i, i ∉ J → B i = [] := fun i hi => if_neg hi
  have same : J.flatMap B = J.flatMap U := by
    rw [List.flatMap_def, List.flatMap_def, List.map_congr_left eq]
  have cover : A.Perm (J.flatMap B ++ O) := by rw [same]; exact cov
  have ins : ∀ i ∈ J, ∀ x ∈ B i, label x = some i := by
    intro i hi
    rw [eq i hi]
    exact inner i hi
  have sz : ∀ i ∈ J, (b:Rat) ≤ (B i).length ∧ ((B i).length:Rat) ≤ (C:Rat)*(b:Rat) := by
    intro i hi
    rw [eq i hi]
    exact sizes i hi
  rw [← same] at g
  exact ⟨⟨hJ,B,O,label,cover,ins,outer,Rat.natCast_pos.mpr hb,
    Rat.natCast_le_natCast.mpr hC,sz⟩,eq,off,g⟩
end Marking
-- WalkMarking
namespace Marking
open Routes
variable {V : Type} [DecidableEq V] {A : List V} {P : V → V → Rat} {ρ : Rat}
    {J : List Nat} {b C p : Rat} {r T : Nat}
theorem late_size (M : Walk A P ρ) (R : Terminals J A b C) (h : R.Late P T p) :
    p * (A.length:Rat) ≤ 2 * C * b * (J.length:Rat) := by
  have hj : total A (fun _ => p/2) ≤ total A (step A P T (R.lift (fun _ => 1))) := by
    apply mono
    intro x hx
    rw [← M.transition_act T _ x hx, R.indicator]
    exact (h x hx).1
  rw [const, M.step_invariant, R.mass] at hj
  have hb : ∀ i ∈ J, R.size i * 1 ≤ C*b := by
    intro i hi
    rw [Rat.mul_one]
    exact (R.sizes i hi).2
  have hu := Rat.le_trans hj (bound hb)
  have hd := Rat.mul_le_mul_of_nonneg_right hu (show (0:Rat) ≤ 2 by decide)
  rw [Rat.mul_assoc, Rat.div_mul_cancel (by decide : (2:Rat) ≠ 0)] at hd
  grind
theorem late_cover (M : Walk A P ρ) (R : Terminals J A b C)
    (hp : 0 < p) (h : R.Late P T p) :
    ∀ x ∈ A, ∃ i ∈ J, ∃ y ∈ R.block i, 0 < transition A P T x y := by
  intro x hx
  apply Classical.byContradiction
  intro hn
  have hz : total (J.flatMap R.block) (transition A P T x) =
      total (J.flatMap R.block) (fun _ => 0) := by
    apply total_eq
    intro y hy
    obtain ⟨i,hi,hy'⟩ := List.mem_flatMap.mp hy
    have hneg : ¬ 0 < transition A P T x y := fun he => hn ⟨i,hi,y,hy',he⟩
    have := M.transition_nonnegative T x hx y
    grind
  have hl := (h x hx).1
  rw [hz,const,Rat.mul_zero] at hl
  have hh := Rat.mul_le_mul_of_nonneg_right hl (show (0:Rat) ≤ 2 by decide)
  rw [Rat.div_mul_cancel (by decide : (2:Rat) ≠ 0),Rat.zero_mul] at hh
  grind
theorem separated (M : Walk A P ρ) (R : Terminals J A b C)
    (h : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Balls.conflict A P R.block r i j = false) :
    ∀ x ∈ A, ∃ i ∈ J, ∀ j ∈ J, j ≠ i → ∀ y ∈ R.block j, transition A P r x y = 0 := by
  intro x hx
  by_cases he : ∃ i ∈ J, Balls.touches A P R.block r x i = true
  · obtain ⟨i,hi,hx'⟩ := he
    refine ⟨i,hi,?_⟩
    intro j hj hn y hy
    have hz : ¬ 0 < transition A P r x y := by
      intro hp
      have ht : Balls.touches A P R.block r x j = true :=
        List.any_eq_true.mpr ⟨y,hy,decide_eq_true hp⟩
      have hf : Balls.conflict A P R.block r i j = true :=
        Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr
          ⟨x,hx,Bool.and_eq_true_iff.mpr ⟨hx',ht⟩⟩))
      rw [h i hi j hj (Ne.symm hn)] at hf
      contradiction
    have := M.transition_nonnegative r x hx y
    grind
  · obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ R.nonempty
    refine ⟨i,hi,?_⟩
    intro j hj hn y hy
    have hz : ¬ 0 < transition A P r x y :=
      fun hp => he ⟨j,hj,List.any_eq_true.mpr ⟨y,hy,decide_eq_true hp⟩⟩
    have := M.transition_nonnegative r x hx y
    grind
def conflicts (C b r : Nat) := C * b * C^(2*r)
def dependencies (C b r T : Nat) :=
  (C^T * conflicts C b r) * (conflicts C b r * (C*b*C^T))
structure TerminalBounds (G : V → V → Prop) (P : V → V → Rat) (ρ p : Rat)
    (r T : Nat) (R : Terminals J A b C) : Prop where
  positive : 0 < p
  distinct : J.Nodup
  empty : ∀ i, i ∉ J → R.block i = []
  connected : ∀ i ∈ J, _root_.Blocks.Connected G (R.block i)
  apart : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Balls.conflict A P R.block r i j = false
  early : ∀ t, r ≤ t → ∀ x ∈ A,
    total (J.flatMap R.block) (transition A P t x) ≤ C*b*(1/A.length+ρ^r)
  late : ∀ t, T ≤ t → R.Late P t p
  many : p * (A.length:Rat) ≤ 2 * C * b * (J.length:Rat)
  covers : ∀ x ∈ A, ∃ i ∈ J, ∃ y ∈ R.block i, 0 < transition A P T x y
theorem walk_terminals (M : Walk A P ρ) (G : V → V → Prop)
    (D b r T j K B L : Nat)
    (sym : ∀ x y, G x y → G y x)
    (deg : _root_.Blocks.DegreeBound G A D) (conn : _root_.Blocks.Connected G A)
    (support : ∀ v ∈ A, A.countP (fun y => decide (0 < P v y)) ≤ D+1)
    (loops : ∀ v ∈ A, 0 < P v v)
    (hb : 4 ≤ b)
    (hbig : 64 * ((D+1:Nat) : Rat) * Concentration.constant (L+1) ≤ (b : Rat))
    (hm : conflicts (D+1) b r ≤ b^j) (hd : dependencies (D+1) b r T ≤ b^L)
    (hK : j+1 ≤ K) (hB : 2*K + 2*j + 4 ≤ B)
    (large : (b:Rat)^B ≤ (A.length:Rat)) (mix : ρ^T * (b:Rat)^B ≤ 1) :
    ∃ (J : List Nat) (R : Terminals J A (b:Rat) ((D+1:Nat):Rat)),
      TerminalBounds G P ρ (markProb b K) r T R := by
  have hb' : 0 < b := by omega
  have many : b ≤ A.length := by
    have h := Nat.pow_le_pow_right hb' (show 1 ≤ B by omega)
    rw [Nat.pow_one] at h
    rw [← Rat.natCast_pow] at large
    exact Nat.le_trans h (Rat.natCast_le_natCast.mp large)
  have hA := List.length_pos_iff.mp (Nat.lt_of_lt_of_le hb' many)
  obtain ⟨I,U,hI,part,hconn,size⟩ := Balls.indexed_partition sym deg conn hb' many M.simple
  obtain ⟨reflC,symC,degree,cap,norm,nn,rows,cols⟩ :=
    Balls.bounds M I U (D+1) b r T B part size hb' support loops large mix
  let F := Balls.conflict A P U r
  obtain ⟨m,_,hsep,hgood⟩ := rational_marking I F A (Balls.weight A P U T)
    b (D+1) (conflicts (D+1) b r) ((D+1)^T) ((D+1)*b*(D+1)^T) j K B L
    reflC symC degree cap norm nn rows cols hb hbig hm hd hK hB
  have hp : 0 < markProb b K := by
    have hq := (power_law (K:=K) hb').2
    by_cases hz : markProb b K = 0
    · rw [hz,Rat.zero_mul] at hq
      grind
    · grind
  obtain ⟨R,hU,hoff,late⟩ := extract (P:=P) (T:=T) I F U m M.simple part hA hb'
    (C:=D+1) (by omega) hp size hgood
  let J := selected I F m
  have nd : J.Nodup := hI.sublist List.filter_sublist
  have apart : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Balls.conflict A P R.block r i j = false := by
    intro i hi j hj hn
    have eq : Balls.conflict A P R.block r i j = Balls.conflict A P U r i j := by
      simp only [Balls.conflict,Balls.touches,hU i hi,hU j hj]
    rw [eq]
    obtain ⟨hi,hi'⟩ := mem_selected.mp hi
    obtain ⟨hj,hj'⟩ := mem_selected.mp hj
    exact hsep i hi j hj hn hi' hj'
  have connected : ∀ i ∈ J, _root_.Blocks.Connected G (R.block i) := by
    intro i hi
    rw [hU i hi]
    exact hconn i (mem_selected.mp hi).1
  exact ⟨J,R,hp,nd,hoff,connected,apart,R.early_all M nd (separated M R apart),
    R.late_all M late,late_size M R late,late_cover M R hp late⟩
end Marking
-- CycleBudget
namespace CycleEvents
open SourceLLL
open CycleBound (Trace weight power trace_length scaledSum)
def kernel (W : Nat → Nat → Nat) (m : Nat) (i j : Nat) : Rat :=
  (W i j : Rat) / m
theorem prob_scaled (W : Nat → Nat → Nat) (m : Nat) (hm : 0 < m) (p : Code) :
    prob (kernel W m) p * (m:Rat)^p.length = (weight W p:Rat) := by
  induction p with
  | nil => simp [prob, weight, Rat.pow_zero, Rat.mul_one]
  | cons e p ih =>
    have hcast : (m:Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr hm)
    rw [prob, List.length_cons, Rat.pow_succ]
    have hw : weight W (e::p) = W e.src e.dst * weight W p := by simp [weight]
    rw [hw, Rat.natCast_mul, ← ih]
    have hQ : kernel W m e.src e.dst * (m:Rat) = ↑(W e.src e.dst) := Rat.div_mul_cancel hcast
    rw [← hQ]
    grind
theorem cost_scaled (W : Nat → Nat → Nat) (m : Nat) (hm : 0 < m) {p q : Code}
    (h : p.Perm q) : cost src (prob (kernel W m)) p * (m:Rat)^p.length ≤
      (CycleBound.charge W src q : Rat) := by
  rw [cost, (src_perm h).length_eq, prob_perm _ h, h.length_eq]
  rw [Rat.mul_comm _ ((2:Rat)^_), Rat.mul_assoc, prob_scaled _ _ hm]
  rw [CycleBound.charge, Rat.natCast_mul, Rat.natCast_pow]
  apply Rat.mul_le_mul_of_nonneg_right _ Rat.natCast_nonneg
  have hx : (↑(2^((src q).length) : Nat) : Rat) ≤ ↑(3^((src q).length) : Nat) :=
    Rat.natCast_le_natCast.mpr (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _)
  rw [Rat.natCast_pow, Rat.natCast_pow] at hx
  exact hx
noncomputable def rooted (I : List Nat) (d i : Nat) (p : Code) : Code := by
  classical
  exact if h : ∃ q, p.Perm q ∧ Trace I d p.length i i q then h.choose else p
theorem rooted_perm (I : List Nat) (d i : Nat) (p : Code) : p.Perm (rooted I d i p) := by
  unfold rooted
  split
  · rename_i h; exact h.choose_spec.1
  · exact List.Perm.refl _
theorem rooted_trace {I : List Nat} {d i : Nat} {p : Code}
    (ht : closed I d p.length p) (hi : i ∈ src p) :
    Trace I d p.length i i (rooted I d i p) := by
  have h := reroot ht hi
  unfold rooted
  rw [dif_pos h]
  exact h.choose_spec.2
def layer (i k : Nat) (S : List Code) :=
  S.filter (fun p => decide (i ∈ src p ∧ p.length = k))
noncomputable def family (I : List Nat) (d i : Nat) (S : List Code) (k : Nat) :=
  (layer i k S).map (rooted I d i)
def Unique (S : List Code) := S.Pairwise (fun p q => ¬ p.Perm q)
theorem family_nodup (I : List Nat) (d i k : Nat) (S : List Code) (h : Unique S) :
    (family I d i S k).Nodup := by
  unfold family layer
  apply List.Pairwise.map _ _ (List.Pairwise.filter _ h)
  intro p q hp he
  have h₁ := rooted_perm I d i p
  have h₂ := rooted_perm I d i q
  rw [he] at h₁
  exact hp (h₁.trans h₂.symm)
theorem family_trace (I : List Nat) (d i k : Nat) (S : List Code)
    (h : ∀ p ∈ S, closed I d p.length p) :
    ∀ q ∈ family I d i S k, Trace I d k i i q := by
  intro q hq
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
  obtain ⟨hpS,hr⟩ := List.mem_filter.mp hp
  obtain ⟨hi,hk⟩ := of_decide_eq_true hr
  rw [← hk]
  exact rooted_trace (h p hpS) hi
theorem layer_bound (I : List Nat) (d i k : Nat) (S : List Code)
    (W : Nat → Nat → Nat) (m : Nat) (hm : 0 < m) :
    load src (prob (kernel W m)) i (layer i k S) * (m:Rat)^k ≤
      ↑(CycleBound.total (family I d i S k) (CycleBound.charge W src)) := by
  unfold family
  suffices aux : ∀ T : List Code, (∀ p ∈ T, i ∈ src p ∧ p.length = k) →
      load src (prob (kernel W m)) i T * (m:Rat)^k ≤
        ↑(CycleBound.total (T.map (rooted I d i)) (CycleBound.charge W src)) from
    aux _ (fun p hp => of_decide_eq_true (List.mem_filter.mp hp).2)
  intro T
  induction T with
  | nil =>
    intro
    rw [load, Rat.zero_mul] <;> exact Rat.le_refl
  | cons p T ih =>
    intro ht
    have h₁ := ih (fun a ha => ht a (.tail _ ha))
    obtain ⟨hi,hk⟩ := ht p (by simp)
    have h₂ := cost_scaled W m hm (rooted_perm I d i p)
    rw [hk] at h₂
    rw [load, if_pos hi, Rat.add_mul, List.map_cons, CycleBound.total_cons, Rat.natCast_add]
    grind
def upto (g : Nat) (S : List Code) := S.filter fun p => decide (p.length ≤ g)
theorem load_split (Q : Nat → Nat → Rat) (i g : Nat) (S : List Code) :
    load src (prob Q) i (upto (g+1) S) =
      load src (prob Q) i (upto g S) + load src (prob Q) i (layer i (g+1) S) := by
  induction S with
  | nil => simp [upto, layer, load, Rat.zero_add]
  | cons p S ih =>
    unfold upto layer at *
    simp only [List.filter_cons, decide_eq_true_eq]
    by_cases hi : i ∈ src p
    · by_cases hg : p.length ≤ g
      · have hg' : p.length ≤ g+1 := by omega
        have hn : p.length ≠ g+1 := by omega
        simp only [hg, hg', hi, hn, ↓reduceIte, load, and_false, ih, Rat.add_assoc]
      · by_cases he : p.length = g+1
        · have hg' : p.length ≤ g+1 := by omega
          rw [if_pos hg', if_neg hg, if_pos (And.intro hi he), load, if_pos hi, ih, load, if_pos hi]
          grind
        · have hg' : ¬p.length ≤ g+1 := by omega
          simp only [hg, hg', hi, he, ↓reduceIte, and_false, ih]
    · simp only [hi, false_and, ↓reduceIte]
      split <;> split <;> simp only [load, hi, ↓reduceIte, Rat.zero_add, ih]
theorem load_scaled (I : List Nat) (d i g : Nat) (S : List Code)
    (W : Nat → Nat → Nat) (m : Nat) (hm : 0 < m) (hpos : ∀ p ∈ S, p ≠ []) :
    load src (prob (kernel W m)) i (upto g S) * (m:Rat)^g ≤
      ↑(scaledSum m (fun k =>
          CycleBound.total (family I d i S k) (CycleBound.charge W src)) g) := by
  induction g with
  | zero =>
    have hnil : upto 0 S = [] := List.filter_eq_nil_iff.mpr (by
      intro p hp
      have hp' := hpos p hp
      simp [hp'])
    rw [hnil, load, Rat.zero_mul, scaledSum] <;> exact Rat.le_refl
  | succ g ih =>
    have h₁ := Rat.mul_le_mul_of_nonneg_left ih (Rat.natCast_nonneg (a:=m))
    have h₂ := layer_bound I d i (g+1) S W m hm
    rw [scaledSum, Rat.natCast_add, Rat.natCast_mul, load_split, Rat.add_mul]
    rw [Rat.pow_succ] at h₂ ⊢
    grind
theorem cycle_load (I : List Nat) (W : Nat → Nat → Nat) (z : Nat → Nat)
    (R d g N m a B i : Nat) (hz : ∀ x, 0 < z x) (hr : ∀ x y, z x ≤ R * z y)
    (hb : ∀ x y, z x * W x y = z y * W y x) (hBdef : B = 3 * (2 * R * d))
    (hB : 2 ≤ B) (hN : 0 < N) (hm : 0 < m) (hcut : 64 * R * B^g ≤ N)
    (ha : 64 * (B * a) ≤ m)
    (hdiag : ∀ k, 1 ≤ k → k ≤ g → N * power I W k i i ≤ R * m^k + N * a^k)
    (S : List Code) (hu : Unique S) (hn : ∀ p ∈ S, p ≠ [])
    (hcl : ∀ p ∈ S, closed I d p.length p) (hg : ∀ p ∈ S, p.length ≤ g) :
    load src (prob (kernel W m)) i S ≤ 1/16 := by
  have h := load_scaled I d i g S W m hm hn
  have hS : upto g S = S := List.filter_eq_self.mpr fun p hp => decide_eq_true (hg p hp)
  rw [hS] at h
  have htot := CycleBound.short_cycle_budget I W z R d g N m a B i hz hr hb hBdef hB hN hm
    hcut ha hdiag (family I d i S) src (fun k _ _ => ⟨family_nodup I d i k S hu,
      family_trace I d i k S hcl, fun p _ => src_spec p⟩)
  have ht := Rat.natCast_le_natCast.mpr htot
  rw [Rat.natCast_mul, Rat.natCast_pow m g] at ht
  have hp : 0 < (m:Rat)^g := Rat.pow_pos (Rat.natCast_pos.mpr hm)
  apply Rat.le_of_mul_le_mul_right _ hp
  change (16:Rat) * _ ≤ _ at ht
  grind
end CycleEvents
-- CycleFamily
namespace CycleEvents
open CycleBound (Trace power trace_length trace_mem walks)
open SourceLLL
open FourEvents (Fits Avoids Event)
def Short (I : List Nat) (d g : Nat) (p : Code) :=
  valid I d p ∧ p ≠ [] ∧ p.length ≤ g ∧ closed I d p.length p
noncomputable def candidates (I : List Nat) (d g : Nat) : List Code := by
  classical
  exact (((List.range (g+1)).flatMap fun k =>
     I.flatMap fun i => walks I d k i i)).filter fun p => decide (Short I d g p)
theorem candidates_iff (I : List Nat) (d g : Nat) (p : Code) :
    p ∈ candidates I d g ↔ Short I d g p := by
  classical
  unfold candidates
  rw [List.mem_filter, decide_eq_true_eq]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  obtain ⟨_,_,hg,i,hi,ht⟩ := h
  exact List.mem_flatMap.mpr ⟨p.length, List.mem_range.mpr (by omega),
    List.mem_flatMap.mpr ⟨i,hi,trace_mem ht⟩⟩
noncomputable def reps : List Code → List Code
  | [] => []
  | p :: S => by
    classical
    exact if ∃ q ∈ reps S, p.Perm q then reps S else p :: reps S
theorem reps_subset (S : List Code) : reps S ⊆ S := by
  induction S with
  | nil => simp [reps]
  | cons p S ih =>
    rw [reps]
    split
    · exact fun _ h => List.mem_cons_of_mem p (ih h)
    · exact fun _ h => List.mem_cons.mpr ((List.mem_cons.mp h).imp_right (fun h => ih h))
theorem reps_unique (S : List Code) : Unique (reps S) := by
  induction S with
  | nil => simp [reps, Unique]
  | cons p S ih =>
    rw [reps]
    split
    · exact ih
    · rename_i h
      exact List.pairwise_cons.mpr ⟨fun q hq hperm => h ⟨q,hq,hperm⟩,ih⟩
theorem reps_cover (S : List Code) (p : Code) (hp : p ∈ S) :
    ∃ q ∈ reps S, p.Perm q := by
  induction S with
  | nil => simp at hp
  | cons a S ih =>
    rw [reps]
    rcases List.mem_cons.mp hp with h | h
    · subst a
      split
      · assumption
      · exact ⟨p,by simp,List.Perm.refl _⟩
    · obtain ⟨q,hq,hpq⟩ := ih h
      split
      · exact ⟨q,hq,hpq⟩
      · exact ⟨q,.tail _ hq,hpq⟩
noncomputable def allCodes (I : List Nat) (d g : Nat) :=
  reps (candidates I d g)
theorem codes_short (I : List Nat) (d g : Nat) (p : Code) (hp : p ∈ allCodes I d g) :
    Short I d g p :=
  (candidates_iff I d g p).mp (reps_subset _ hp)
structure Parameters (I : List Nat) (d g : Nat) where
  W : Nat → Nat → Nat
  z : Nat → Nat
  R : Nat
  m : Nat
  a : Nat
  B : Nat
  hz : ∀ x, 0 < z x
  hr : ∀ x y, z x ≤ R * z y
  balance : ∀ x y, z x * W x y = z y * W y x
  base : B = 3 * (2 * R * d)
  large : 2 ≤ B
  positive : 0 < I.length
  denominator : 0 < m
  cutoff : 64 * R * B^g ≤ I.length
  small : 64 * (B * a) ≤ m
  diagonal : ∀ i ∈ I, ∀ k, 1 ≤ k → k ≤ g →
    I.length * power I W k i i ≤ R * m^k + I.length * a^k
variable {I : List Nat} {d g : Nat}
theorem codes_budget (P : Parameters I d g) (i : Nat) :
    load src (prob (kernel P.W P.m)) i (allCodes I d g) ≤ 1/16 := by
  by_cases hi : i ∈ I
  · exact cycle_load I P.W P.z P.R d g I.length P.m P.a P.B i P.hz P.hr P.balance
      P.base P.large P.positive P.denominator P.cutoff P.small (P.diagonal i hi)
      _ (reps_unique _) (fun p hp => (codes_short I d g p hp).2.1)
      (fun p hp => (codes_short I d g p hp).2.2.2)
      (fun p hp => (codes_short I d g p hp).2.2.1)
  · have none : ∀ p ∈ allCodes I d g, i ∉ src p := by
      intro p hp h
      obtain ⟨e,he,heq⟩ := List.mem_map.mp ((src_spec p).2 h)
      exact hi (heq ▸ ((codes_short I d g p hp).1.2 e he).1)
    suffices aux : ∀ S : List Code, (∀ p ∈ S, i ∉ src p) →
        load src (prob (kernel P.W P.m)) i S = 0 by
      rw [aux _ none]
      grind
    intro S
    induction S with
    | nil => intro; rfl
    | cons p S ih =>
      intro h
      rw [load, if_neg (h p (by simp)), Rat.zero_add, ih (fun q hq => h q (.tail _ hq))]
variable {α : Type}
variable (terminal : α → Nat) (samples : Nat → List α) (x₀ : α)
variable (P : Parameters I d g) (hQ : Marginals terminal samples (kernel P.W P.m))
def wrap (p : {p : Code // Short I d g p}) :
    Event (space x₀ samples d I) where
  bad := event terminal p.val
  src := src p.val
  p := prob (kernel P.W P.m) p.val
  nonempty := by
    obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil _ p.property.2.1
    exact List.ne_nil_of_mem (src_of_mem _ _ he)
  nodup := (src_spec p.val).1
  dep := event_supported terminal p.val
  bound := by
    rw [event_mass terminal samples _ hQ x₀ I d p.val p.property.1] <;> exact Rat.le_refl
noncomputable def cycles : List (Event (space x₀ samples d I)) :=
  ((allCodes I d g).attachWith (Short I d g) (codes_short I d g)).map
    (wrap terminal samples x₀ P hQ)
theorem fits_cycles : Fits (cycles terminal samples x₀ P hQ) := by
  apply FourEvents.fits_map
  intro i
  have aux (T : List {p : Code // Short I d g p}) :
      load (fun e => (wrap terminal samples x₀ P hQ e).src)
        (fun e => (wrap terminal samples x₀ P hQ e).p) i T =
      load src (prob (kernel P.W P.m)) i (T.map Subtype.val) := by
    induction T with
    | nil => rfl
    | cons e T ih =>
      rw [List.map_cons, load, load, ih]
      rfl
  rw [aux, List.attachWith_map_subtype_val]
  exact codes_budget P i
theorem avoids_iff (w : Draw α) :
    Avoids (cycles terminal samples x₀ P hQ) w ↔
      ∀ k, 1 ≤ k → k ≤ g → ¬hasTrail I d k terminal w := by
  rw [cycles, FourEvents.avoids_map]
  constructor
  · intro h k hk hg htr
    obtain ⟨p,hv,hcl,he⟩ := (trail_iff _ _ _ _ _).mp htr
    have hl : p.length = k := by
      obtain ⟨_,_,ht⟩ := hcl
      exact trace_length ht
    have hs : Short I d g p := ⟨hv,by intro h; subst p; simp at hl; omega,
      by omega,by rw [hl]; exact hcl⟩
    obtain ⟨q,hq,hpq⟩ := reps_cover _ p ((candidates_iff _ _ _ _).mpr hs)
    have hm : q ∈ (((allCodes I d g).attachWith (Short I d g) (codes_short I d g)).map
        Subtype.val) := by
      rw [List.attachWith_map_subtype_val]
      exact hq
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hm
    have he' := h u hu
    change event terminal u.val w = false at he'
    rw [event_perm terminal hpq, he'] at he
    contradiction
  · intro h u hu
    change event terminal u.val w = false
    cases he : event terminal u.val w with
    | false => rfl
    | true =>
      obtain ⟨hv,hn,hg,hcl⟩ := u.property
      have hk : 1 ≤ u.val.length := List.length_pos_iff.mpr hn
      exact (h _ hk hg ((trail_iff _ _ _ _ _).mpr ⟨_,hv,hcl,he⟩)).elim
end CycleEvents
-- CycleKernel
namespace CycleEvents
theorem common_denominator (s : List Rat) :
    ∃ m : Nat, 0 < m ∧ ∀ q ∈ s, 0 ≤ q → ∃ n : Nat, q * (m:Rat) = (n:Rat) := by
  induction s with
  | nil => exact ⟨1, by decide, by simp⟩
  | cons a s ih =>
    obtain ⟨m,hm,h⟩ := ih
    refine ⟨a.den*m, Nat.mul_pos a.den_pos hm, ?_⟩
    intro q hq hpos
    rcases List.mem_cons.mp hq with he | hs
    · subst q
      have he := Rat.num_divInt_den a
      rw [Rat.divInt_eq_div, Rat.intCast_natCast] at he
      have hc := congrArg (fun q : Rat => q * (a.den : Rat)) he
      simp only [Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr a.den_pos))] at hc
      refine ⟨a.num.toNat*m,?_⟩
      rw [Rat.natCast_mul, Rat.natCast_mul, ← Rat.mul_assoc, ← hc,
          ← Rat.intCast_natCast a.num.toNat, Int.toNat_of_nonneg (Rat.num_nonneg.mpr hpos)]
    · obtain ⟨n,hn⟩ := h q hs hpos
      refine ⟨n*a.den,?_⟩
      rw [Nat.mul_comm a.den, Rat.natCast_mul, Rat.natCast_mul, ← Rat.mul_assoc, hn]
noncomputable def integer (m : Nat) (q : Rat) : Nat := by
  classical
  exact if h : ∃ n : Nat, q * (m:Rat) = (n:Rat) then h.choose else 0
theorem integer_spec (m : Nat) (q : Rat) (h : ∃ n : Nat, q * (m:Rat) = (n:Rat)) :
    (integer m q : Rat) = q * (m:Rat) := by
  unfold integer
  rw [dif_pos h]
  exact h.choose_spec.symm
theorem integral_family (s : List Rat) :
    ∃ m : Nat, 0 < m ∧ ∀ q ∈ s, 0 ≤ q → (integer m q : Rat) = q * (m:Rat) := by
  obtain ⟨m,hm,h⟩ := common_denominator s
  exact ⟨m,hm,fun q hq hp => integer_spec m q (h q hq hp)⟩
theorem total_cast (I : List Nat) (f : Nat → Nat) :
    (CycleBound.total I f : Rat) = Routes.total I (fun i => (f i : Rat)) := by
  induction I with
  | nil => rfl
  | cons i I ih => rw [CycleBound.total_cons, Routes.total_cons, Rat.natCast_add, ih]
theorem rat_mul_pow (u v : Rat) (k : Nat) : (u*v)^k = u^k*v^k := by
  induction k with
  | zero => simp [Rat.pow_zero]
  | succ k ih => rw [Rat.pow_succ, ih, Rat.pow_succ, Rat.pow_succ]; grind
variable {I : List Nat} {b p C τ δ : Rat}
theorem power_iter (B : Routes.Blocks I b p C) (m : Nat) (W : Nat → Nat → Nat)
    (hW : ∀ i ∈ I, ∀ j ∈ I, (W i j : Rat) = B.Q i j * (m:Rat))
    (k i j : Nat) (hi : i ∈ I) :
    (CycleBound.power I W k i j : Rat) = B.iter k (Routes.spike j) i * (m:Rat)^k := by
  induction k generalizing i with
  | zero =>
    by_cases he : i = j
    · simp [CycleBound.power, Routes.Blocks.iter, Routes.spike, he, Rat.pow_zero]
    · simp [CycleBound.power, Routes.Blocks.iter, Routes.spike, he, Rat.pow_zero]
  | succ k ih =>
    rw [CycleBound.power, total_cast, Routes.Blocks.iter, Routes.act, ← Routes.mul]
    apply Routes.total_eq
    intro u hu
    rw [Rat.natCast_mul, hW i hi u hu, ih u hu, Rat.pow_succ]
    grind
theorem integer_diagonal (B : Routes.Blocks I b p C) (M : B.Mixing τ δ)
    (Iuniq : I.Nodup) (m R a : Nat) (W : Nat → Nat → Nat)
    (hW : ∀ i ∈ I, ∀ j ∈ I, (W i j : Rat) = B.Q i j * (m:Rat))
    (hR : 4*C ≤ (R:Rat)) (ha : (a:Rat) = δ * (m:Rat))
    (i : Nat) (hi : i ∈ I) (k : Nat) :
    I.length * CycleBound.power I W k i i ≤ R * m^k + I.length * a^k := by
  have hN : 0 < (I.length:Rat) := Rat.natCast_pos.mpr
    (List.length_pos_iff.mpr (List.ne_nil_of_mem hi))
  have h := M.diagonal Iuniq i hi k
  have h₁ := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hN)
  rw [Rat.add_mul, Rat.div_mul_cancel (Rat.ne_of_gt hN)] at h₁
  have h₂ := Rat.mul_le_mul_of_nonneg_right h₁
    (Rat.pow_nonneg (n:=k) (Rat.natCast_nonneg (a:=m)))
  have h₃ := Rat.mul_le_mul_of_nonneg_right hR
    (Rat.pow_nonneg (n:=k) (Rat.natCast_nonneg (a:=m)))
  apply Rat.natCast_le_natCast.mp
  rw [Rat.natCast_mul, power_iter B m W hW k i i hi, Rat.natCast_add,
    Rat.natCast_mul, Rat.natCast_mul, Rat.natCast_pow, Rat.natCast_pow, ha, rat_mul_pow]
  grind
def finiteQ (B : Routes.Blocks I b p C) (i j : Nat) : Rat :=
  if i ∈ I ∧ j ∈ I then B.Q i j else 0
theorem integral_kernel (B : Routes.Blocks I b p C) (hδ : 0 ≤ δ) :
    ∃ m : Nat, 0 < m ∧ (integer m δ : Rat) = δ * (m:Rat) ∧
      (∀ i ∈ I, (integer m (B.π i) : Rat) = B.π i * (m:Rat)) ∧
      ∀ i j, (integer m (finiteQ B i j) : Rat) = finiteQ B i j * (m:Rat) := by
  let s := δ :: (I.map B.π ++ I.flatMap (fun i => I.map (B.Q i)))
  obtain ⟨m,hm,h⟩ := integral_family s
  refine ⟨m,hm,h δ (by simp [s]) hδ, ?_, ?_⟩
  · intro i hi
    exact h (B.π i) (.tail _ (List.mem_append_left _ (List.mem_map.mpr ⟨i,hi,rfl⟩)))
      (Rat.le_of_lt (B.π_pos hi))
  · intro i j
    by_cases hij : i ∈ I ∧ j ∈ I
    · rw [finiteQ, if_pos hij]
      exact h _ (.tail _ (List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨i,hij.1,List.mem_map.mpr ⟨j,hij.2,rfl⟩⟩))) (B.Q_nonnegative hij.1 hij.2)
    · rw [finiteQ, if_neg hij]
      exact integer_spec m 0 ⟨0, by rw [Rat.zero_mul]; rfl⟩
theorem scaled_stationary (B : Routes.Blocks I b p C) (hI : I ≠ [])
    (m R : Nat) (hm : 0 < m) (hR : 4*C ≤ (R:Rat))
    (hπ : ∀ i ∈ I, (integer m (B.π i) : Rat) = B.π i * (m:Rat))
    (W : Nat → Nat → Nat) (hW : ∀ i j, (W i j : Rat) = finiteQ B i j * (m:Rat)) :
    ∃ z : Nat → Nat, (∀ i, 0 < z i) ∧ (∀ i j, z i ≤ R * z j) ∧
      ∀ i j, z i * W i j = z j * W j i := by
  obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil _ hI
  let index := fun i : Nat => if i ∈ I then i else u
  have hi (i : Nat) : index i ∈ I := by
    unfold index; split <;> assumption
  let z := fun i => integer m (B.π (index i))
  have hz (i : Nat) : (z i : Rat) = B.π (index i) * (m:Rat) := hπ _ (hi i)
  refine ⟨z, ?_, ?_, ?_⟩
  · intro i
    apply Rat.natCast_pos.mp
    rw [hz]
    exact Rat.mul_pos (B.π_pos (hi i)) (Rat.natCast_pos.mpr hm)
  · intro i j
    apply Rat.natCast_le_natCast.mp
    rw [Rat.natCast_mul, hz, hz, ← Rat.mul_assoc]
    exact Rat.mul_le_mul_of_nonneg_right
        (Rat.le_trans (B.ratio (hi i) (hi j))
          (Rat.mul_le_mul_of_nonneg_right hR (Rat.le_of_lt (B.π_pos (hi j)))))
        Rat.natCast_nonneg
  · intro i j
    apply Rat.natCast_inj.mp
    rw [Rat.natCast_mul, Rat.natCast_mul, hz, hz, hW, hW]
    by_cases hx : i ∈ I ∧ j ∈ I
    · have hrev : j ∈ I ∧ i ∈ I := hx.symm
      have hbal := B.detailed_balance hx.1 hx.2
      rw [finiteQ, finiteQ, if_pos hx, if_pos hrev]
      simp only [index, if_pos hx.1, if_pos hx.2]
      grind
    · have hrev : ¬(j ∈ I ∧ i ∈ I) := fun h => hx h.symm
      rw [finiteQ, finiteQ, if_neg hx, if_neg hrev]
      simp [Rat.zero_mul, Rat.mul_zero]
theorem parameters_of_mixing (B : Routes.Blocks I b p C) (M : B.Mixing τ δ)
    (hI : I ≠ []) (hu : I.Nodup) (R d g L : Nat) (hR : 4*C ≤ (R:Rat))
    (hL : L = 3 * (2 * R * d)) (hbig : 2 ≤ L) (hcut : 64 * R * L^g ≤ I.length)
    (hsmall : 64 * ((L:Rat) * δ) ≤ 1) :
    ∃ P : Parameters I d g, kernel P.W P.m = finiteQ B := by
  obtain ⟨m,hm,ha,hπ,hw⟩ := integral_kernel B (Rat.le_of_lt M.positive)
  let W := fun i j => integer m (finiteQ B i j)
  have hW (i j : Nat) : (W i j : Rat) = finiteQ B i j * (m:Rat) := hw i j
  have hW' (i : Nat) (hi : i ∈ I) (j : Nat) (hj : j ∈ I) :
      (W i j : Rat) = B.Q i j * (m:Rat) := by
    rw [hW, finiteQ, if_pos ⟨hi,hj⟩]
  obtain ⟨z,hz,hr,hbal⟩ := scaled_stationary B hI m R hm hR hπ W hW
  have hs : 64 * (L * integer m δ) ≤ m := by
    have h := Rat.mul_le_mul_of_nonneg_right hsmall (Rat.natCast_nonneg (a:=m))
    apply Rat.natCast_le_natCast.mp
    rw [Rat.natCast_mul, Rat.natCast_mul, ha]
    change 64 * ((L:Rat) * (δ * (m:Rat))) ≤ _
    grind
  let P : Parameters I d g := {
    W, z, R, m, a := integer m δ, B := L, hz, hr, balance := hbal, base := hL,
    large := hbig, positive := List.length_pos_iff.mpr hI, denominator := hm,
    cutoff := hcut, small := hs,
    diagonal := fun i hi k _ _ => integer_diagonal B M hu m R _ W hW' hR ha i hi k }
  refine ⟨P, ?_⟩
  funext i j
  change (W i j : Rat) / m = finiteQ B i j
  rw [hW, Rat.mul_div_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr hm))]
end CycleEvents
-- CycleMixing
namespace CycleEvents
open CycleBound (Trace trace_length)
open FourEvents (Fits Avoids Event)
open SourceLLL
variable {I : List Nat} {d g : Nat} {α : Type} {b p C τ δ : Rat}
theorem trace_inside {k x y : Nat} {c : Code} (ht : Trace I d k x y c)
    (hx : x ∈ I) : ∀ e ∈ c, e.src ∈ I ∧ e.dst ∈ I := by
  induction ht with
  | nil => simp
  | cons hu _ he _ ih =>
    intro e hem
    rcases List.mem_cons.mp hem with eq | hm
    · subst e
      rcases he with ⟨hs,hd⟩ | ⟨hs,hd⟩ <;> rw [hs,hd] <;> exact ⟨by assumption,by assumption⟩
    · exact ih hu _ hm
theorem prob_on {Q Q' : Nat → Nat → Rat} (h : ∀ i ∈ I, ∀ j ∈ I, Q i j = Q' i j)
    {c : Code} (hc : ∀ e ∈ c, e.src ∈ I ∧ e.dst ∈ I) : prob Q c = prob Q' c := by
  induction c with
  | nil => rfl
  | cons e c ih =>
    obtain ⟨hs,hd⟩ := hc e (by simp)
    rw [prob, prob, h _ hs _ hd, ih (fun a ha => hc a (.tail e ha))]
def wrapOn (terminal : α → Nat) (samples : Nat → List α) (x₀ : α)
    (P : Parameters I d g) (Q : Nat → Nat → Rat)
    (hQ : Marginals terminal samples Q)
    (h : ∀ i ∈ I, ∀ j ∈ I, Q i j = kernel P.W P.m i j)
    (e : {p : Code // Short I d g p}) : Event (space x₀ samples d I) where
  bad := event terminal e.val
  src := src e.val
  p := prob (kernel P.W P.m) e.val
  nonempty := by
    obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ e.property.2.1
    exact List.ne_nil_of_mem (src_of_mem _ _ ha)
  nodup := (src_spec e.val).1
  dep := event_supported terminal e.val
  bound := by
    obtain ⟨_,hi,ht⟩ := e.property.2.2.2
    rw [event_mass terminal samples _ hQ x₀ I d e.val e.property.1,
        prob_on h (trace_inside ht hi)] <;> exact Rat.le_refl
theorem cycles_of_parameters (terminal : α → Nat) (samples : Nat → List α) (x₀ : α)
    (P : Parameters I d g) (Q : Nat → Nat → Rat)
    (hQ : Marginals terminal samples Q)
    (h : ∀ i ∈ I, ∀ j ∈ I, Q i j = kernel P.W P.m i j) :
    ∃ F : List (Event (space x₀ samples d I)),
      Fits F ∧ ∀ w, Avoids F w ↔ ∀ k, 1 ≤ k → k ≤ g → ¬hasTrail I d k terminal w := by
  let S := (allCodes I d g).attachWith (Short I d g) (codes_short I d g)
  let packE := wrapOn terminal samples x₀ P Q hQ h
  have heq : S.map Subtype.val = allCodes I d g := List.attachWith_map_subtype_val _
  refine ⟨S.map packE,?_,?_⟩
  · apply FourEvents.fits_map
    intro i
    have aux (T : List {p : Code // Short I d g p}) :
        load (fun e => (packE e).src) (fun e => (packE e).p) i T =
        load src (prob (kernel P.W P.m)) i (T.map Subtype.val) := by
      induction T with
      | nil => rfl
      | cons e T ih =>
        rw [List.map_cons, load, load, ih]
        rfl
    rw [aux, heq]
    exact codes_budget P i
  · intro w
    rw [FourEvents.avoids_map]
    constructor
    · intro hv k hk hg htr
      obtain ⟨q,hv',hcl,he⟩ := (trail_iff _ _ _ _ _).mp htr
      have hl : q.length = k := by
        obtain ⟨_,_,ht⟩ := hcl
        exact trace_length ht
      have hs : Short I d g q := ⟨hv',by intro h; subst q; simp at hl; omega,
        by omega,by rw [hl]; exact hcl⟩
      obtain ⟨u,hu,hqu⟩ := reps_cover _ q ((candidates_iff _ _ _ _).mpr hs)
      have hm : u ∈ S.map Subtype.val := by rw [heq]; exact hu
      obtain ⟨e,he',rfl⟩ := List.mem_map.mp hm
      have hno : event terminal e.val w = false := hv _ he'
      rw [event_perm terminal hqu, hno] at he
      contradiction
    · intro hh u _
      change event terminal u.val w = false
      cases he : event terminal u.val w with
      | false => rfl
      | true =>
        obtain ⟨hv,hn,hg,hcl⟩ := u.property
        have hk : 1 ≤ u.val.length := List.length_pos_iff.mpr hn
        exact (hh _ hk hg ((trail_iff _ _ _ _ _).mpr ⟨_,hv,hcl,he⟩)).elim
theorem cycles_of_mixing (terminal : α → Nat) (samples : Nat → List α) (x₀ : α)
    (B : Routes.Blocks I b p C) (M : B.Mixing τ δ)
    (hI : I ≠ []) (hu : I.Nodup) (R d g L : Nat) (hR : 4*C ≤ (R:Rat))
    (hL : L = 3 * (2 * R * d)) (hbig : 2 ≤ L) (hcut : 64 * R * L^g ≤ I.length)
    (hsmall : 64 * ((L:Rat) * δ) ≤ 1) (hQ : Marginals terminal samples B.Q) :
    ∃ F : List (Event (space x₀ samples d I)),
      Fits F ∧ ∀ w, Avoids F w ↔ ∀ k, 1 ≤ k → k ≤ g → ¬hasTrail I d k terminal w := by
  obtain ⟨P,h⟩ := parameters_of_mixing B M hI hu R d g L hR hL hbig hcut hsmall
  apply cycles_of_parameters terminal samples x₀ P B.Q hQ
  intro i hi j hj
  rw [h, finiteQ, if_pos ⟨hi,hj⟩]
end CycleEvents
-- UniformRows
namespace Routes
variable {V : Type} {X : List V} {P : V → V → Rat} {ρ : Rat}
def denominator (qs : List Rat) := (qs.map Rat.den).prod
theorem denominator_pos (qs : List Rat) : 0 < denominator qs := by
  induction qs with
  | nil => exact Nat.zero_lt_one
  | cons q qs ih => exact Nat.mul_pos q.den_pos ih
theorem denominator_dvd {q : Rat} {qs : List Rat} (h : q ∈ qs) :
    q.den ∣ denominator qs := by
  induction qs with
  | nil => simp at h
  | cons a qs ih =>
    change q.den ∣ a.den * denominator qs
    rcases List.mem_cons.mp h with e | h
    · subst a; exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_mul_left_of_dvd (ih h) _
def multiplicity (q : Rat) (m : Nat) := q.num.toNat * (m / q.den)
theorem multiplicity_eq {q : Rat} {m : Nat} (hq : 0 ≤ q) (hm : q.den ∣ m) :
    (multiplicity q m : Rat) = m * q := by
  have h := Rat.num_divInt_den q
  rw [Rat.divInt_eq_div, Rat.intCast_natCast] at h
  have x : (q.num.toNat : Rat) = q * (q.den : Rat) := by
    rw [← Rat.intCast_natCast, Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq)]
    have h' := Rat.div_mul_cancel (a := (q.num : Rat)) (Rat.ne_of_gt (Rat.natCast_pos.mpr q.den_pos))
    rw [h] at h'
    exact h'.symm
  unfold multiplicity
  rw [Rat.natCast_mul, x, Rat.mul_assoc, ← Rat.natCast_mul, Nat.mul_div_cancel' hm,
    Rat.mul_comm]
def rowSize (X : List V) (P : V → V → Rat) :=
  denominator (X.flatMap fun x => X.map (P x))
def samplesOf (X : List V) (P : V → V → Rat) (x : V) :=
  X.flatMap (fun y => List.replicate (multiplicity (P x y) (rowSize X P)) y)
theorem replicate_total (m : Nat) (x : V) (f : V → Rat) :
    total (List.replicate m x) f = (m:Rat) * f x := by
  induction m with
  | zero => change (0 : Rat) = 0 * f x; rw [Rat.zero_mul]
  | succ m ih =>
    rw [List.replicate_succ, total_cons, ih, Rat.natCast_add]
    change _ = ((m:Rat) + 1) * f x
    grind
theorem scaled_entry (M : Walk X P ρ) (x : V) (hx : x ∈ X) (y : V) (hy : y ∈ X) :
    (multiplicity (P x y) (rowSize X P) : Rat) = rowSize X P * P x y := by
  apply multiplicity_eq (M.nonnegative x hx y hy)
  exact denominator_dvd (List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨y,hy,rfl⟩⟩)
theorem Walk.rows (M : Walk X P ρ) :
    Rows X P (samplesOf X P) (rowSize X P) := by
  refine ⟨denominator_pos _, ?_, ?_, ?_⟩
  · intro x hx f
    unfold samplesOf act
    rw [total_flat, ← scale]
    apply total_eq
    intro y hy
    rw [replicate_total, scaled_entry M x hx y hy, Rat.mul_assoc]
  · intro x _ y hy
    obtain ⟨z,hz,h⟩ := List.mem_flatMap.mp hy
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp h
    exact hz
  · intro x hx y hy
    obtain ⟨z,hz,h⟩ := List.mem_flatMap.mp hy
    obtain ⟨hn,rfl⟩ := List.mem_replicate.mp h
    have hpos := Rat.natCast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [scaled_entry M x hx y hz] at hpos
    have hnn := M.nonnegative x hx y hz
    by_cases he : P x y = 0
    · rw [he, Rat.mul_zero] at hpos
      exact False.elim (Rat.lt_irrefl hpos)
    grind
theorem Rows.length {row : V → List V} {m : Nat} (R : Rows X P row m)
    (M : Walk X P ρ) (x : V) (hx : x ∈ X) : (row x).length = m := by
  have h := R.law x hx (fun _ => 1)
  simp only [act, Rat.mul_one, const, M.stochastic x hx] at h
  exact Rat.natCast_inj.mp h
end Routes
-- Marginals
namespace Routes
variable {V : Type}
theorem mass_as_total (f : V → Bool) (xs : List V) :
    SourceLLL.mass f xs = total xs (fun x => if f x then 1 else 0) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [SourceLLL.mass, total_cons, ih]
namespace Terminals
variable [DecidableEq V] {I : List Nat} {X : List V} {P : V → V → Rat}
    {b C ρ p : Rat} {M T : Nat} {row : V → List V} (R : Terminals I X b C)
theorem sample_eval (A : Rows X P row M) (M₀ : Walk X P ρ)
    (T i : Nat) (hi : i ∈ I) (f : Nat → Rat) :
    total (R.samples row T i) (fun z => f (R.destination T z)) =
    (M:Rat)^(2*T) * total I (fun j => R.weight (transition X P (2*T)) i j * f j) := by
  rw [R.sample_total]
  have he (z : Nat → V) :
      f (R.destination T z) * R.lift (fun _ => 1) (z (2*T)) = R.lift f (z (2*T)) := by
    unfold destination lift
    cases h : R.label (z (2*T)) <;> simp [Rat.mul_zero, Rat.mul_one]
  simp only [he]
  unfold weight
  simp only [← mul (R.block i)]
  rw [swap I (R.block i) (fun j x => total (R.block j) (transition X P (2*T) x) * f j)]
  rw [← scale]
  apply total_eq
  intro x hx
  rw [A.endpoint x (R.member hi hx), ← M₀.transition_act _ _ x (R.member hi hx), R.action]
theorem sample_entry (A : Rows X P row M) (M₀ : Walk X P ρ)
    (nd : I.Nodup) (off : ∀ j, j ∉ I → R.block j = [])
    (T i j : Nat) (hi : i ∈ I) :
    SourceLLL.mass (fun z => R.destination T z == j) (R.samples row T i) =
    (M:Rat)^(2*T) * R.weight (transition X P (2*T)) i j := by
  have h := R.sample_eval A M₀ T i hi (spike j)
  rw [mass_as_total]
  simp only [beq_iff_eq]
  change total _ (fun z => spike j (R.destination T z)) = _
  rw [h]
  by_cases hj : j ∈ I
  · rw [eval_spike j hj nd]
  · have he : total I (fun k => R.weight (transition X P (2*T)) i k * spike j k) =
        total I (fun _ => 0) := by
      apply total_eq
      intro k hk
      have hkj : k ≠ j := by intro e; subst k; exact hj hk
      simp [spike, hkj, Rat.mul_zero]
    rw [he, const, Rat.mul_zero] <;> simp [weight, off j hj, const, Rat.mul_zero]
theorem sample_marginals (A : Rows X P row M) (M₀ : Walk X P ρ)
    (hp : 0 < p) (late : R.Late P T p) (nd : I.Nodup)
    (off : ∀ i, i ∉ I → R.block i = []) :
    CycleEvents.Marginals (R.destination T) (R.samples row T) (R.chain M₀ hp late).Q := by
  intro i j
  by_cases hi : i ∈ I
  · rw [R.sample_entry A M₀ nd off T i j hi, mass_as_total]
    simp only [if_true, const, Rat.mul_one]
    rw [R.sample_size A M₀ hp late i hi]
    have h := (R.chain M₀ hp late).zQ hi j
    change _ = R.weight (transition X P (2*T)) i j at h
    rw [← h]
    grind
  · simp [samples, off i hi, SourceLLL.mass, Rat.mul_zero]
end Terminals
end Routes
-- Link
namespace UniformGirth
open CycleEvents CutTail Realize RouteEvents Routes
variable {V : Type} [DecidableEq V] {X : List V} {I : List Nat} {P : V → V → Rat}
    {E : V → V → Prop} {b D r T d u g : Nat} {ρ p : Rat}
def maxFibre (D b T : Nat) := (D+1)*b*(D+1)^(2*T+T)
def bound (D b T u : Nat) := maxFibre D b T * (1+D*maxFibre D b T + u)
def Result (X : List V) (E : V → V → Prop) (g u c : Nat) :=
  ∃ F : List (V × V), F.Nodup ∧
    (∀ e ∈ F, e.1 ∈ X ∧ e.2 ∈ X ∧ E e.1 e.2) ∧
    (∀ e ∈ F, (e.2,e.1) ∉ F) ∧
    Lifting.GirthAtLeast Prod.fst Prod.snd F (g+1) ∧
    ∀ side : V → Bool, u * min (X.countP side) (X.countP (fun v => !(side v))) ≤
      c * (F.filter (Lifting.boundary Prod.fst Prod.snd side)).length
theorem sample_mem {α : Type} {v : SourceLLL.Assignment α} {choices : Nat → List α}
    {w : SourceLLL.Assignment α} (hw : w ∈ SourceLLL.productSpace v choices I)
    {i : Nat} (hi : i ∈ I) : w i ∈ choices i := by
  induction I generalizing w with
  | nil => simp at hi
  | cons j K ih =>
    rw [SourceLLL.productSpace,SourceLLL.extend] at hw
    obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp hw
    obtain ⟨w',hw',rfl⟩ := List.mem_map.mp h
    by_cases he : i = j
    · subst i; simpa [SourceLLL.setCoord] using hx
    · simpa [SourceLLL.setCoord,he] using ih hw' ((List.mem_cons.mp hi).resolve_left he)
theorem realization (R : Terminals I X (b:Rat) ((D+1:Nat):Rat))
    (M : Walk X P ρ) (Z : Marking.TerminalBounds E P ρ p r T R)
    (all : ∀ x, x ∈ X) (sym : ∀ x y, E x y → E y x)
    (deg : _root_.Blocks.DegreeBound E X D)
    (loops : ∀ v ∈ X, 0 < P v v)
    (law : ∀ a ∈ X, ∀ c ∈ X, a ≠ c → 0 < P a c → E a c)
    (hg : 2 ≤ g) (w : Draw (Nat → V))
    (valid : ∀ i ∈ I, ∀ j < d, w i j ∈ R.samples (samplesOf X P) T i)
    (clean : ∀ i ∈ I, ∀ a < d, IsClean (List.range (2*T+1)) T id R.label
      (R.destination T) i (w i a))
    (sep : DisjointOutside I d (List.range (2*T+1)) id R.label w)
    (hcy : ∀ k, 1 ≤ k → k ≤ g → ¬hasTrail I d k (R.destination T) w)
    (hflow : ∀ S, Small I S → u*S.length ≤ flow I (ends (R.destination T) w) d S) :
    Result X E g u (bound D b T u) := by
  have ns : Named X I R.label := fun _ hx _ h => (R.labeled hx h).1
  have inc : ∀ i ∈ I, R.block i ⊆ part X R.label i :=
    fun i hi x hx => mem_part.mpr ⟨all x,R.inside i hi x hx⟩
  have back : ∀ i, part X R.label i ⊆ R.block i := by
    intro i x hx
    obtain ⟨hv,he⟩ := mem_part.mp hx
    exact (R.labeled hv he).2
  have sc : ∀ i ∈ I, (part X R.label i).length ≤ (D+1)*b := by
    intro i hi
    apply Nat.le_trans ((M.simple.sublist List.filter_sublist).length_le_of_subset (back i))
    apply Rat.natCast_le_natCast.mp
    rw [Rat.natCast_mul]
    exact (R.sizes i hi).2
  have finish := fun i hi j hj => R.finishes (samplesOf X P) T i (w i j) (valid i hi j hj)
  have ok : RoutesOK X E I R.label id (R.destination T) T d w := by
    refine ⟨ns,?_,fun i hi a ha => R.starts _ _ i hi _ (valid i hi a ha),
      finish,fun _ _ _ _ _ _ => all _,?_,clean,sep,?_⟩
    · intro i hi x hx y hy
      exact (Z.connected i hi x (back i hx) y (back i hy)).enlarge (inc i hi)
    · intro i hi j hj t ht
      by_cases eq : w i j t = w i j (t+1)
      · exact .inl eq
      exact .inr (law _ (all _) _ (all _) eq (R.sample_step M.rows hi (valid i hi j hj) t ht))
    · intro i hi j hj eq
      exact hcy 1 (by omega) (by omega) ((loop_iff _ _ _ _).mpr ⟨i,hi,j,hj,eq⟩)
  obtain ⟨f,hf,hconn,hsize,hrep⟩ := ok.partition M.simple (Balls.degree_balls deg M.simple) sc
    (Balls.reach M R (Z.late T (by omega)) Z.positive loops law)
  exact slot_lifting I X E f d g u (maxFibre D b T) D (R.destination T) w Z.distinct
    M.simple all sym deg (fun x => hf x (all x)) hsize hconn hg
    (fun i hi j hj => ns _ (all _) _ (finish i hi j hj)) hcy hflow hrep
theorem from_terminals (R : Terminals I X (b:Rat) ((D+1:Nat):Rat))
    (M : Walk X P ρ) (Z : Marking.TerminalBounds E P ρ p r T R)
    (all : ∀ x, x ∈ X) (sym : ∀ x y, E x y → E y x)
    (deg : _root_.Blocks.DegreeBound E X D)
    (support : ∀ v ∈ X, X.countP (fun y => decide (0 < P v y)) ≤ D+1)
    (loops : ∀ v ∈ X, 0 < P v v)
    (law : ∀ a ∈ X, ∀ c ∈ X, a ≠ c → 0 < P a c → E a c)
    (hg : 2 ≤ g) (hrt : r ≤ T) (hu : 0 < u)
    (hd : ((2*u:Nat):Rat) ≤ 1/(4*(4*((D+1:Nat):Rat))^2)*d)
    (small : ConnectedCuts.theta u ≤ 1/32)
    (ratio : ConnectedCuts.theta u * (((D+1)*b*(D+1)^(2*T):Nat):Rat)^2 ≤ 1/2)
    (hbig : 2 ≤ 6*(4*(D+1))*d)
    (hcut : 64 * (4*(D+1)) * (6*(4*(D+1))*d)^g ≤ I.length)
    (smix : 4*ρ^(2*T) ≤ p)
    (scy : 64 * (((6*(4*(D+1))*d:Nat):Rat)*(2*ρ^(2*T)/p)) ≤ 1)
    (sd : (d:Rat) * ((((2*T+1:Nat):Rat)*(4*(((D+1:Nat):Rat)*b*(1/X.length+ρ^r))))*2) ≤ 1/16)
    (sc : 32*(d:Rat)^2*((2*T+1:Nat):Rat)^2/b ≤ 1/16) :
    Result X E g u (bound D b T u) := by
  have hn := Z.distinct
  have hp := Z.positive
  have late := Z.late T (Nat.le_refl _)
  let A := M.rows
  let samples := R.samples (samplesOf X P) T
  have ne := R.samples_ne A M hp late
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ R.nonempty
  obtain ⟨x₀,_⟩ := List.exists_mem_of_ne_nil _ (ne i hi)
  have hQ := R.sample_marginals A M hp late hn Z.empty
  have mix := R.mixing M hp late smix
  obtain ⟨symm,degree,host⟩ := R.host_spec (D:=D) A M hn support T
  obtain ⟨cy,hcy,acy⟩ := cycles_of_mixing (R.destination T) samples x₀ _ mix
    R.nonempty hn (4*(D+1)) d g (6*(4*(D+1))*d)
    (by rw [Rat.natCast_mul] <;> exact Rat.le_refl) (by grind) hbig hcut scy hQ
  obtain ⟨cu,hcu,acu⟩ := cut_family (R.destination T) samples x₀ hQ mix hn _
    symm _ degree d u hu hd small ratio
  have sc' : 32*(d:Rat)^2*((List.range (2*T+1)).length:Rat)^2/b ≤ 1/16 := by
    rw [List.length_range]; exact sc
  obtain ⟨w,hw,clean,sep,hcy',hcu'⟩ := select_routes x₀ samples d I ne hn
    (List.range (2*T+1)) T id R.label (R.destination T) _ _ _ _ _
    (R.path_law A M hp late hn) (R.trajectoryBridge A M hp late hn)
    (R.dirty_probability A M loops hp late hn (Marking.separated M R Z.apart) hrt)
    sd sc' cy cu hcy hcu
  have valid : ∀ i ∈ I, ∀ j < d, w i j ∈ samples i :=
    fun i hi j hj => sample_mem (sample_mem hw hi) (List.mem_range.mpr hj)
  exact realization R M Z all sym deg loops law hg w valid clean sep ((acy w).mp hcy')
    (acu w hcu' (fun i hi j hj => host i hi _ (valid i hi j hj)))
end UniformGirth
-- PowerChoices
namespace Marking.Power
def b (C m : Nat) := C^m
def r (a m : Nat) := 6*a*m
def j (a : Nat) := 2+12*a
def K (a : Nat) := j a + 1
def B (a : Nat) := 2*K a + 2*j a + 4
def T (a m : Nat) := B a * a * m
def L (a : Nat) := 2*j a + 2 + 2*B a*a
def H (C a m : Nat) := C*b C m*C^(2*T a m)
def u (ℓ m : Nat) := ℓ*m
private theorem cb (C m : Nat) : C*b C m = C^(m+1) := by
  rw [Nat.pow_succ,Nat.mul_comm]
  rfl
private theorem conflicts_eq (C a m : Nat) :
    conflicts C (b C m) (r a m) = C^(m+1+2*r a m) := by
  rw [conflicts,cb,← Nat.pow_add]
theorem conflicts_le {C a m : Nat} (hC : 2 ≤ C) (hm : 1 ≤ m) :
    conflicts C (b C m) (r a m) ≤ (b C m)^(j a) := by
  rw [conflicts_eq,b,← Nat.pow_mul]
  apply Nat.pow_le_pow_right (by omega)
  unfold r j
  grind
theorem dependencies_le {C a m : Nat} (hC : 2 ≤ C) (hm : 1 ≤ m) :
    dependencies C (b C m) (r a m) (T a m) ≤ (b C m)^(L a) := by
  rw [dependencies,conflicts_eq,cb,b,← Nat.pow_mul]
  simp only [← Nat.pow_add]
  apply Nat.pow_le_pow_right (by omega)
  unfold T L r j
  grind
private theorem unit_pow {x : Rat} (hn : 0 ≤ x) (hx : x ≤ 1) (n : Nat) :
    x^n ≤ 1 := by
  induction n with
  | zero => rw [Rat.pow_zero] <;> exact Rat.le_refl
  | succ n ih =>
    rw [Rat.pow_succ]
    have h := Rat.mul_le_mul_of_nonneg_right ih hn
    rw [Rat.one_mul] at h
    exact Rat.le_trans h hx
theorem mixing {C a : Nat} {ρ : Rat} (hρ : 0 ≤ ρ) (hc : ρ^a*(C:Rat) ≤ 1)
    (m s : Nat) : ρ^(s*a*m) * ((b C m):Rat)^s ≤ 1 := by
  have h := unit_pow (Rat.mul_nonneg (Rat.pow_nonneg hρ) Rat.natCast_nonneg) hc (m*s)
  rw [ConnectedCuts.pow_product, ← ConnectedCuts.pow_times, ConnectedCuts.pow_times (C:Rat)] at h
  rw [b, Rat.natCast_pow,show s*a*m = a*(m*s) by grind]
  exact h
theorem first {C a m : Nat} {ρ : Rat} (hC : 2 ≤ C) (ha : 1 ≤ a) (hm : 1 ≤ m)
    (hρ : 0 ≤ ρ) (hc : ρ^a*(C:Rat) ≤ 1) :
    conflicts C (b C m) (r a m) ≤ (b C m)^(j a) ∧
    dependencies C (b C m) (r a m) (T a m) ≤ (b C m)^(L a) ∧
    j a + 1 ≤ K a ∧ 2*K a+2*j a+4 ≤ B a ∧
    ρ^(T a m)*((b C m):Rat)^(B a) ≤ 1 ∧
    ρ^(r a m)*((b C m):Rat)^6 ≤ 1 ∧ r a m ≤ T a m := by
  refine ⟨conflicts_le hC hm,dependencies_le hC hm,Nat.le_refl _,Nat.le_refl _,
    mixing hρ hc m (B a),mixing hρ hc m 6,?_⟩
  have h : 6 ≤ B a := by unfold B K j; omega
  exact Nat.mul_le_mul_right m (Nat.mul_le_mul_right a h)
theorem H_sq {C a m : Nat} (hC : 2 ≤ C) (hm : 1 ≤ m) :
    (H C a m)^2 ≤ (C^(4+4*B a*a))^m := by
  rw [H,cb,← Nat.pow_add,← Nat.pow_mul,← Nat.pow_mul]
  apply Nat.pow_le_pow_right (by omega)
  unfold T
  grind
theorem cut {C a m ℓ : Nat} (hC : 2 ≤ C) (hm : 1 ≤ m)
    (hc : ((8:Rat)/9)^ℓ*(C:Rat)^(4+4*B a*a) ≤ 1/64) :
    ConnectedCuts.theta (u ℓ m) ≤ 1/32 ∧
    ConnectedCuts.theta (u ℓ m)*((H C a m):Rat)^2 ≤ 1/2 := by
  let x := ((8:Rat)/9)^ℓ*(C:Rat)^(4+4*B a*a)
  have hn : 0 ≤ x := Rat.mul_nonneg (Rat.pow_nonneg (by grind))
    (Rat.pow_nonneg Rat.natCast_nonneg)
  have hx : x ≤ 1/64 := hc
  have hpow : x^m ≤ 1/64 := by
    have h := unit_pow hn (show x ≤ 1 by grind) (m-1)
    have h' := Rat.mul_le_mul_of_nonneg_right h hn
    rw [← Rat.pow_succ, Nat.sub_add_cancel hm, Rat.one_mul] at h'
    exact Rat.le_trans h' hx
  have hH : ((H C a m):Rat)^2 ≤ ((C:Rat)^(4+4*B a*a))^m := by
    simp only [← Rat.natCast_pow]
    exact Rat.natCast_le_natCast.mpr (H_sq hC hm)
  have hH' : 1 ≤ ((H C a m):Rat)^2 := by
    rw [← Rat.natCast_pow]
    apply Rat.natCast_le_natCast.mpr
    have pos : 0 < C := by omega
    exact Nat.pow_pos (Nat.mul_pos (Nat.mul_pos pos (Nat.pow_pos pos)) (Nat.pow_pos pos))
  have ratio : ((8:Rat)/9)^(u ℓ m)*((H C a m):Rat)^2 ≤ 1/64 := by
    apply Rat.le_trans _ hpow
    unfold x
    rw [ConnectedCuts.pow_product,u,ConnectedCuts.pow_times]
    exact Rat.mul_le_mul_of_nonneg_left hH (Rat.pow_nonneg (Rat.pow_nonneg (by grind)))
  have hsmall := Rat.mul_le_mul_of_nonneg_left hH'
    (Rat.pow_nonneg (n:=u ℓ m) (show (0:Rat) ≤ 8/9 by grind))
  unfold ConnectedCuts.theta
  constructor <;> grind
end Marking.Power
-- Exponents
namespace Marking.Power
theorem integer_above (x : Rat) : ∃ n : Nat, 1 ≤ n ∧ x ≤ (n : Rat) := by
  by_cases hn : 0 ≤ x
  · have h := Rat.num_divInt_den x
    rw [Rat.divInt_eq_div, Rat.intCast_natCast] at h
    have hd : (1 : Rat) ≤ (x.den : Rat) := Rat.natCast_le_natCast.mpr x.den_pos
    have he : x * (x.den : Rat) = (x.num.toNat : Rat) := by
      calc
        _ = (x.num : Rat) / (x.den : Rat) * (x.den : Rat) :=
          congrArg (· * (x.den : Rat)) h.symm
        _ = (x.num : Rat) := Rat.div_mul_cancel (by grind)
        _ = _ := by rw [← Rat.intCast_natCast,Int.toNat_of_nonneg (Rat.num_nonneg.mpr hn)]
    have hle := Rat.mul_le_mul_of_nonneg_left hd hn
    refine ⟨x.num.toNat+1,by omega,?_⟩
    rw [Rat.natCast_add]
    grind
  · exact ⟨1,by decide,by grind⟩
theorem reciprocal_bound {x : Rat} (hn : 0 ≤ x) (n : Nat) :
    x^n * (1 + (n : Rat) * (1 - x)) ≤ 1 := by
  induction n with
  | zero => rw [Rat.pow_zero]; grind
  | succ n ih =>
    have hsq := Concentration.sqnn (1-x)
    have hmul := Rat.mul_nonneg
      (show 0 ≤ (n : Rat) + 1 by have := Rat.natCast_nonneg (a:=n); grind) hsq
    have step : x * (1 + ((n : Rat)+1)*(1-x)) ≤ 1 + (n : Rat)*(1-x) := by grind
    rw [Rat.pow_succ,Rat.mul_assoc,Rat.natCast_add]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left step (Rat.pow_nonneg hn)) ih
theorem decay {x : Rat} (hn : 0 ≤ x) (hx : x < 1) (A : Rat) :
    ∃ n : Nat, 1 ≤ n ∧ x^n * A ≤ 1 := by
  obtain ⟨n,hn',hle⟩ := integer_above (A/(1-x))
  have hp : 0 < 1-x := by grind
  have h := Rat.mul_le_mul_of_nonneg_right hle (Rat.le_of_lt hp)
  rw [Rat.div_mul_cancel (Rat.ne_of_gt hp)] at h
  have ha : A ≤ 1 + (n : Rat)*(1-x) := by grind
  exact ⟨n,hn',Rat.le_trans (Rat.mul_le_mul_of_nonneg_left ha (Rat.pow_nonneg hn))
    (reciprocal_bound hn n)⟩
theorem exponents {ρ : Rat} {C : Nat} (hρ : 0 < ρ) (hρ' : ρ < 1) (_hC : 2 ≤ C) :
    ∃ a ℓ : Nat, 1 ≤ a ∧ 1 ≤ ℓ ∧ ρ^a*(C:Rat) ≤ 1 ∧
      ((8:Rat)/9)^ℓ*(C:Rat)^(4+4*B a*a) ≤ 1/64 := by
  obtain ⟨a,ha,mix⟩ := decay (Rat.le_of_lt hρ) hρ' (C:Rat)
  obtain ⟨ℓ,hℓ,tail⟩ := decay (show (0:Rat) ≤ 8/9 by grind)
    (by grind) (64*(C:Rat)^(4+4*B a*a))
  exact ⟨a,ℓ,ha,hℓ,mix,by grind⟩
end Marking.Power
-- SecondScale
namespace SecondScale
private theorem scaled (a b x y : Rat)
    (hn : 0 ≤ a) (hb : 1 ≤ y)
    (hxy : x*b ≤ y) (h : a*y ≤ 1) :
    a*a*x*b ≤ 1 := by
  have ha := Rat.mul_le_mul_of_nonneg_left hb hn
  rw [Rat.mul_one] at ha
  have hu := Rat.le_trans ha h
  have hv := Rat.mul_le_mul_of_nonneg_right hu hn
  rw [Rat.one_mul] at hv
  have hw := Rat.mul_le_mul_of_nonneg_right hv (show 0 ≤ y by grind)
  rw [Rat.mul_assoc (a*a)]
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hxy (Rat.mul_nonneg hn hn))
    (Rat.le_trans hw h)
private theorem mix (a b x L : Rat) (ha : 0 ≤ a) (hx : 0 < x)
    (hb : 4 ≤ b) (hl : 128*L ≤ b) (h : a*x*b ≤ 1) :
    4*a ≤ 1/x ∧ 64*(L*(2*a/(1/x))) ≤ 1 := by
  have u := Rat.mul_nonneg ha (Rat.le_of_lt hx)
  have s := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hb u) h
  have t := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hl u) h
  constructor
  · apply Rat.le_of_mul_le_mul_right _ hx
    rw [Rat.div_mul_cancel (Rat.ne_of_gt hx)]
    grind
  · rw [Rat.div_def _ (1/x), Rat.div_def 1 x, Rat.one_mul, Rat.inv_inv]
    grind
private theorem combine (u b n : Rat) (hn : 0 < n)
    (hb : b^2 ≤ n) (hr : u*b^2 ≤ 1) :
    (1/n+u)*b^2 ≤ 2 := by
  have hpos : 0 ≤ 1/n := by
    rw [Rat.div_def, Rat.one_mul]
    exact Rat.le_of_lt (Rat.inv_pos.mpr hn)
  have h := Rat.mul_le_mul_of_nonneg_left hb hpos
  rw [Rat.div_mul_cancel (Rat.ne_of_gt hn)] at h
  rw [Rat.add_mul]
  grind
private theorem dirty (u b C d t : Rat)
    (hb : 0 < b) (hC : 0 ≤ C) (hd : 0 ≤ d) (ht : 0 ≤ t)
    (h : u*b^2 ≤ 2) (large : 256*C*d*t ≤ b) :
    d * (t * (4*(C*b*u)) * 2) ≤ 1/16 := by
  have m := Rat.mul_le_mul_of_nonneg_left h
    (Rat.mul_nonneg (Rat.mul_nonneg hC hd) ht)
  apply Rat.le_of_mul_le_mul_right _ (Rat.mul_pos (show (0:Rat) < 16 by decide) hb)
  rw [← Rat.mul_assoc (1/16), Rat.div_mul_cancel (by decide : (16:Rat) ≠ 0), Rat.one_mul]
  grind
private theorem collision (b d t : Rat) (hb : 0 < b)
    (large : 512*d^2*t^2 ≤ b) : 32*d^2*t^2/b ≤ 1/16 := by
  apply Rat.le_of_mul_le_mul_right _ (Rat.mul_pos hb (show (0:Rat) < 16 by decide))
  rw [← Rat.mul_assoc, Rat.div_mul_cancel (Rat.ne_of_gt hb), Rat.mul_comm b,
    ← Rat.mul_assoc (1/16), Rat.div_mul_cancel (by decide : (16:Rat) ≠ 0), Rat.one_mul]
  grind
private theorem degrees (C b d t : Nat) (hc : 2 ≤ C) (hd : 1 ≤ d) (ht : 1 ≤ t)
    (h : 4096*C*d^2*t^2 ≤ b) :
    128*(6*(4*C)*d) ≤ b ∧ 256*C*d*t ≤ b ∧ 512*d^2*t^2 ≤ b := by
  have d2 : d ≤ d^2 := by simpa only [Nat.pow_one] using Nat.pow_le_pow_right (show d > 0 from hd) (by decide : 1 ≤ 2)
  have t2 := Nat.le_self_pow (n:=2) (by decide) t
  have h1 := Nat.mul_le_mul (Nat.mul_le_mul_left (4096*C) d2) (Nat.le_trans ht t2)
  rw [Nat.mul_one] at h1
  have hlo := Nat.le_trans h1 h
  have h2 := Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left (4096*C) d2) t2) h
  constructor
  · have e : 128*(6*(4*C)*d) = 3072*C*d := by grind
    rw [e]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))) hlo
  constructor
  · exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (by decide)))) h2
  · exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))) h
theorem estimates (ρ : Rat) (C b K B n T r d : Nat)
    (hρ : 0 < ρ) (hC : 2 ≤ C) (hb : 4 ≤ b) (hB : K+6 ≤ B)
    (hn : b^B ≤ n) (hT : ρ^T * (b:Rat)^B ≤ 1) (hr : ρ^r * (b:Rat)^6 ≤ 1)
    (hd : 1 ≤ d) (large : 4096*C*d^2*(2*T+1)^2 ≤ b) :
    4 * ρ^(2*T) ≤ 1/(b:Rat)^K ∧
    64 * (((6*(4*C)*d:Nat):Rat) * (2*ρ^(2*T)/(1/(b:Rat)^K))) ≤ 1 ∧
    (d:Rat) * (((2*T+1:Nat):Rat) * (4*((C:Rat)*b*(1/(n:Rat)+ρ^r))) * 2) ≤ 1/16 ∧
    32*(d:Rat)^2*((2*T+1:Nat):Rat)^2/b ≤ 1/16 := by
  have bp : 0 < b := by omega
  have bpos := Rat.natCast_pos.mpr bp
  have pw (i j : Nat) (h : i ≤ j) : (b:Rat)^i ≤ (b:Rat)^j := by
    rw [← Rat.natCast_pow, ← Rat.natCast_pow]
    exact Rat.natCast_le_natCast.mpr (Nat.pow_le_pow_right bp h)
  have hbB : (1:Rat) ≤ (b:Rat)^B := by
    rw [← Rat.natCast_pow]
    exact Rat.natCast_le_natCast.mpr (Nat.one_le_pow B b bp)
  have hxy := pw (K+1) B (by omega)
  rw [Rat.pow_succ] at hxy
  have hs := scaled (ρ^T) b ((b:Rat)^K) ((b:Rat)^B)
    (Rat.le_of_lt (Rat.pow_pos hρ)) hbB hxy hT
  have sq : ρ^(2*T) = ρ^T * ρ^T := by
    clear hT large hs
    induction T with
    | zero => simp [Rat.pow_zero]
    | succ T ih =>
      rw [Nat.mul_succ, Rat.pow_succ, Rat.pow_succ, ih, Rat.pow_succ]
      grind
  rw [← sq] at hs
  obtain ⟨hl,hdirt,hcol⟩ := degrees C b d (2*T+1) hC hd (by omega) large
  have hL := Rat.natCast_le_natCast.mpr hl
  rw [Rat.natCast_mul] at hL
  obtain ⟨h1,h2⟩ := mix (ρ^(2*T)) b ((b:Rat)^K) (6*(4*C)*d:Nat)
    (Rat.le_of_lt (Rat.pow_pos hρ)) (Rat.pow_pos bpos)
    (Rat.natCast_le_natCast.mpr hb) hL hs
  refine ⟨h1,h2,?_,?_⟩
  · have b2 : (b:Rat)^2 ≤ (n:Rat) := by
      rw [← Rat.natCast_pow]
      exact Rat.natCast_le_natCast.mpr (Nat.le_trans (Nat.pow_le_pow_right bp (by omega)) hn)
    have np : 0 < (n:Rat) := Rat.natCast_pos.mpr
      (Nat.lt_of_lt_of_le (Nat.pow_pos bp) hn)
    have hu := Rat.le_of_lt (Rat.pow_pos (n:=r) hρ)
    have h3 := combine (ρ^r) b n np b2
      (Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (pw 2 6 (by decide)) hu) hr)
    have h4 := Rat.natCast_le_natCast.mpr hdirt
    rw [Rat.natCast_mul, Rat.natCast_mul, Rat.natCast_mul] at h4
    exact dirty _ _ _ _ _ bpos Rat.natCast_nonneg Rat.natCast_nonneg Rat.natCast_nonneg h3 h4
  · have h4 := Rat.natCast_le_natCast.mpr hcol
    rw [Rat.natCast_mul, Rat.natCast_mul, Rat.natCast_pow, Rat.natCast_pow] at h4
    exact collision _ _ _ bpos h4
end SecondScale
-- PowerScale
namespace Marking.Power
def d (C ℓ m : Nat) := 8*(4*C)^2*(ℓ*m)
private theorem exponential (k : Nat) (hk : 8 ≤ k) : 5*k ≤ 2^k := by
  induction hk with
  | refl => decide
  | @step k hk ih =>
    change 8 ≤ k at hk
    rw [Nat.pow_succ]
    omega
private theorem large_scale (C A N : Nat) (hC : 2 ≤ C) :
    ∃ m : Nat, 1 ≤ m ∧ N ≤ C^m ∧ A*m^4 ≤ C^m := by
  let k := 8+A+N
  have h := exponential k (by unfold k; omega)
  have hk : A ≤ k ∧ N ≤ k ∧ 8 ≤ k := by unfold k; omega
  have hp : k < 2^k := Nat.lt_two_pow_self
  have hm : 2^k < 2^(2^k) := Nat.lt_two_pow_self
  have he := Nat.pow_le_pow_left hC (2^k)
  refine ⟨2^k,by omega,by omega,?_⟩
  calc
    A * (2^k)^4 ≤ 2^k * (2^k)^4 := Nat.mul_le_mul_right _ (by omega)
    _ = 2^(k + k*4) := by rw [Nat.pow_add 2 k (k*4), Nat.pow_mul 2 k 4]
    _ ≤ 2^(2^k) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ C^(2^k) := he
private theorem integer_constant (k : Nat) :
    ∃ q : Nat, Concentration.constant k = (q:Rat) := by
  induction k with
  | zero => exact ⟨1,rfl⟩
  | succ k ih =>
    obtain ⟨q,hq⟩ := ih
    refine ⟨1 + 5*k + 3*q,?_⟩
    rw [Concentration.constant,hq,Rat.natCast_add,Rat.natCast_add,Rat.natCast_mul,
      Rat.natCast_mul]
    rfl
private theorem cut_lower (C ℓ m : Nat) (hC : 2 ≤ C) :
    ((2*u ℓ m:Nat):Rat) ≤ 1/(4*(4*(C:Rat))^2)*(d C ℓ m:Rat) := by
  have hc := Rat.natCast_pos.mpr (show 0 < C by omega)
  have hpos : 0 < 4*(4*(C:Rat))^2 :=
    Rat.mul_pos (by decide) (Rat.pow_pos (Rat.mul_pos (by decide) hc))
  apply Rat.le_of_mul_le_mul_right _ hpos
  rw [Rat.mul_assoc (1 / _), Rat.mul_comm (d C ℓ m : Rat), ← Rat.mul_assoc (1 / _),
    Rat.div_mul_cancel (Rat.ne_of_gt hpos), Rat.one_mul]
  rw [d, u]
  simp only [Rat.natCast_mul, Rat.natCast_pow]
  change 2*((ℓ:Rat)*m) * (4*(4*C)^2) ≤ 8*(4*(C:Rat))^2*((ℓ:Rat)*m)
  grind
private theorem poly_bound (C D U m : Nat) (hm : 1 ≤ m) :
    4096*C*(D*m)^2*(2*(U*m)+1)^2 ≤ (4096*C*D^2*(2*U+1)^2)*m^4 := by
  have h : 2*(U*m)+1 ≤ (2*U+1)*m := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]; omega
  have h' := Nat.mul_le_mul_left (4096*C*(D*m)^2) (Nat.pow_le_pow_left h 2)
  apply Nat.le_trans h'
  rw [Nat.mul_pow, Nat.mul_pow, show m^4 = m^2 * m^2 from Nat.pow_add _ 2 2]
  apply Nat.le_of_eq
  ac_rfl
theorem choose_scale (C a ℓ : Nat) (hC : 2 ≤ C) (hℓ : 1 ≤ ℓ) :
    ∃ m : Nat, 1 ≤ m ∧ 1 ≤ b C m ∧ 4 ≤ b C m ∧
      64*(C:Rat)*Concentration.constant (L a+1) ≤ ((b C m):Rat) ∧
      1 ≤ d C ℓ m ∧ 2 ≤ 6*(4*C)*d C ℓ m ∧ 1 ≤ u ℓ m ∧
      ((2*u ℓ m:Nat):Rat) ≤ 1/(4*(4*(C:Rat))^2)*(d C ℓ m:Rat) ∧
      4096*C*(d C ℓ m)^2*(2*T a m+1)^2 ≤ b C m := by
  obtain ⟨q,hq⟩ := integer_constant (L a+1)
  let D := 8*(4*C)^2*ℓ
  let U := B a * a
  obtain ⟨m,hm,big,huge⟩ :=
    large_scale C (4096*C*D^2*(2*U+1)^2) (4+64*C*q) hC
  have hu : 1 ≤ u ℓ m := Nat.mul_pos hℓ hm
  have hd : 1 ≤ d C ℓ m :=
    Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (show 0 < 4*C by omega))) hu
  have hbig : 2 ≤ 6*(4*C)*d C ℓ m := by
    have := Nat.mul_le_mul (show 2 ≤ 6*(4*C) by omega) hd
    exact this
  refine ⟨m,hm,by unfold b; omega,by unfold b; omega,?_,hd,hbig,hu,
    cut_lower C ℓ m hC,?_⟩
  · have h := Rat.natCast_le_natCast.mpr (show 64*C*q ≤ b C m by unfold b; omega)
    rw [Rat.natCast_mul, Rat.natCast_mul] at h
    rw [hq]
    exact h
  · have h : d C ℓ m = D*m := by unfold D d; rw [Nat.mul_assoc _ ℓ m]
    rw [h]
    exact Nat.le_trans (poly_bound C D U m hm) huge
end Marking.Power
-- Cheeger
namespace Cheeger
open Routes
variable {I J : Type}
def graphExpansion (A : List I) (w : I → I → Rat) (h : Rat) :=
  ∀ S : I → Bool, 2*A.countP S ≤ A.length →
    2*h*(A.countP S : Rat) ≤ total A (fun i => total A (fun j =>
      w i j * (if S i = S j then (0:Rat) else 1)))
theorem sorted (L : List Rat) :
    ∃ R, List.Perm R L ∧ R.Pairwise (fun x y => x ≤ y) := by
  let cmp := fun x y : Rat => decide (x ≤ y)
  refine ⟨_, List.mergeSort_perm L cmp, ?_⟩
  have tr : ∀ a b c, cmp a b = true → cmp b c = true → cmp a c = true := by
    simp only [cmp, decide_eq_true_eq]
    exact fun _ _ _ => Rat.le_trans
  have tot : ∀ a b, (cmp a b || cmp b a) = true := by
    simp only [cmp, Bool.or_eq_true, decide_eq_true_eq]
    exact fun _ _ => Rat.le_total
  simpa only [cmp, decide_eq_true_eq] using List.pairwise_mergeSort tr tot L
theorem median (A : List I) (f : I → Rat) :
    ∃ m : Rat, 2 * A.countP (fun i => decide (f i < m)) ≤ A.length ∧
      2 * A.countP (fun i => decide (m < f i)) ≤ A.length := by
  obtain ⟨L,per,ordered⟩ := sorted (A.map f)
  have hlen : L.length = A.length := by rw [per.length_eq, List.length_map]
  by_cases emp : A.length = 0
  · have e := List.eq_nil_of_length_eq_zero emp
    exact ⟨0, by simp [e], by simp [e]⟩
  let n := L.length / 2
  let U := L.take n
  have hn : n < L.length := by unfold n; omega
  have hU : U.length = n := by unfold U; rw [List.length_take]; omega
  have hDrop : (L.drop n).length = L.length - n := List.length_drop
  have eq : U ++ L.drop n = L := List.take_append_drop n L
  cases h : L.drop n with
  | nil => exact False.elim ((Nat.not_le_of_gt hn) (List.drop_eq_nil_iff.mp h))
  | cons m W =>
    rw [h] at hDrop eq
    rw [List.length_cons] at hDrop
    have hW : 2*W.length ≤ A.length := by unfold n at *; omega
    have hU' : 2*U.length ≤ A.length := by unfold n at *; omega
    rw [← eq] at ordered
    obtain ⟨_,tail,le⟩ := List.pairwise_append.mp ordered
    have all : ∀ x ∈ m :: W, m ≤ x := by
      intro x hx
      rcases List.mem_cons.mp hx with e | inside
      · subst x; exact Rat.le_refl
      · exact (List.pairwise_cons.mp tail).1 _ inside
    have low := per.countP_eq (fun x => decide (x < m))
    have high := per.countP_eq (fun x => decide (m < x))
    rw [← eq, List.countP_append, List.countP_map] at low high
    have a : (m::W).countP (fun x => decide (x < m)) = 0 := by
      apply List.countP_eq_zero.mpr
      intro x hx
      have := all x hx
      simp; grind
    have b : U.countP (fun x => decide (m < x)) = 0 := by
      apply List.countP_eq_zero.mpr
      intro x hx
      have := le x hx m (by simp)
      simp; grind
    rw [a, Nat.add_zero] at low
    rw [b, Nat.zero_add, List.countP_cons, if_neg (by simp), Nat.add_zero] at high
    refine ⟨m, ?_, ?_⟩
    · change 2 * A.countP ((fun x => decide (x < m)) ∘ f) ≤ _
      rw [← low]
      exact Nat.le_trans (Nat.mul_le_mul_left 2 List.countP_le_length) hU'
    · change 2 * A.countP ((fun x => decide (m < x)) ∘ f) ≤ _
      rw [← high]
      exact Nat.le_trans (Nat.mul_le_mul_left 2 List.countP_le_length) hW
def bands (a : Rat) : List Rat → List (Rat × Rat)
  | [] => []
  | x :: xs => (a,x-a) :: bands x xs
def bit (a z : Rat) : Rat := if a < z then 1 else 0
theorem bands_pos {a : Rat} {L : List Rat} (order : L.Pairwise (fun x y => x ≤ y))
    (nonneg : 0 ≤ a) (lo : ∀ z ∈ L, a ≤ z) :
    ∀ t ∈ bands a L, 0 ≤ t.1 ∧ 0 ≤ t.2 := by
  induction L generalizing a with
  | nil => simp [bands]
  | cons x xs ih =>
    have ax := lo x (by simp)
    intro p hp
    rcases List.mem_cons.mp hp with he | h
    · subst p; exact ⟨nonneg, by dsimp; grind⟩
    · exact ih (List.pairwise_cons.mp order).2 (Rat.le_trans nonneg ax)
        (List.pairwise_cons.mp order).1 p h
theorem telescoping {a : Rat} {L : List Rat} (z : Rat)
    (order : L.Pairwise (fun x y => x ≤ y))
    (lo : ∀ x ∈ L, a ≤ x) (atLevel : z ≤ a ∨ z ∈ L) :
    total (bands a L) (fun p => p.2 * bit p.1 z) = if a < z then z-a else 0 := by
  induction L generalizing a with
  | nil =>
    simp at atLevel
    simp [bands, if_neg (show ¬ a < z by grind)]
  | cons x xs ih =>
    have ax := lo x (by simp)
    obtain ⟨lx, tail⟩ := List.pairwise_cons.mp order
    have next : z ≤ x ∨ z ∈ xs := by
      rcases atLevel with before | mem
      · exact .inl (Rat.le_trans before ax)
      · rcases List.mem_cons.mp mem with e | h
        · subst z; exact .inl Rat.le_refl
        · exact .inr h
    have step := ih tail lx next
    rw [bands, total_cons, step]; simp only [bit]
    by_cases az : a < z
    · have zx : x ≤ z := by
        rcases atLevel with bad | mem
        · grind
        · rcases List.mem_cons.mp mem with e | h
          · subst z; exact Rat.le_refl
          · exact lx z h
      grind
    · grind
theorem layer (L : List Rat) (order : L.Pairwise (fun x y => x ≤ y))
    (pos : ∀ x ∈ L, 0 ≤ x) (z : Rat) (hz : z ∈ L) :
    total (bands 0 L) (fun p => p.2 * bit p.1 z) = z := by
  have h := telescoping z order pos (Or.inr hz)
  have := pos z hz
  grind
def jump (a x y : Rat) : Rat := if decide (a < x) = decide (a < y) then 0 else 1
def gap (x y : Rat) : Rat := if y ≤ x then x-y else y-x
theorem layerGap (L : List Rat) (order : L.Pairwise (fun x y => x ≤ y))
    (pos : ∀ x ∈ L, 0 ≤ x) (x y : Rat) (hx : x ∈ L) (hy : y ∈ L) :
    total (bands 0 L) (fun p => p.2 * jump p.1 x y) = gap x y := by
  by_cases e : y ≤ x
  · have eq : ∀ p : Rat × Rat, p.2 * jump p.1 x y =
        p.2 * bit p.1 x - p.2 * bit p.1 y := by
      intro p
      unfold jump bit
      by_cases h₁ : p.1 < x <;> by_cases h₂ : p.1 < y <;> simp [h₁, h₂] <;> grind
    simp only [eq]
    rw [sub, layer L order pos _ hx, layer L order pos _ hy, gap, if_pos e]
  · have eq : ∀ p : Rat × Rat, p.2 * jump p.1 x y =
        p.2 * bit p.1 y - p.2 * bit p.1 x := by
      intro p
      unfold jump bit
      by_cases h₁ : p.1 < x <;> by_cases h₂ : p.1 < y <;> simp [h₁, h₂] <;> grind
    simp only [eq]
    rw [sub, layer L order pos _ hy, layer L order pos _ hx, gap, if_neg e]
theorem compareCount (A : List I) (p q : I → Bool)
    (imp : ∀ i ∈ A, p i = true → q i = true) : A.countP p ≤ A.countP q := by
  induction A with
  | nil => simp
  | cons i A ih =>
    have head := imp i (by simp)
    have tail := ih (fun x hx => imp x (by simp [hx]))
    rw [List.countP_cons, List.countP_cons]
    split <;> split <;> grind
theorem countBit (A : List I) (f : I → Rat) (a : Rat) :
    total A (fun i => bit a (f i)) = (A.countP (fun i => decide (a < f i)) : Rat) := by
  induction A with
  | nil => rfl
  | cons i A ih =>
    rw [total_cons, ih, List.countP_cons, Rat.natCast_add]
    by_cases h : a < f i <;> simp [bit, h] <;> grind
def pair (A : List I) (w F : I → I → Rat) : Rat :=
  total A (fun i => total A (fun j => w i j * F i j))
theorem pairSwap (A : List I) (w : I → I → Rat) (L : List J) (F : J → I → I → Rat) :
    pair A w (fun i j => total L (fun p => F p i j)) =
    total L (fun p => pair A w (F p)) := by
  unfold pair
  rw [swap L A]
  apply total_eq
  intro i _
  rw [swap L A]
  apply total_eq
  intro j _
  rw [scale]
theorem pairScale (A : List I) (w F : I → I → Rat) (c : Rat) :
    pair A w (fun i j => c * F i j) = c * pair A w F := by
  unfold pair
  rw [← scale]
  apply total_eq
  intro i _
  rw [← scale]
  apply total_eq
  intro j _
  grind
theorem pairAdd (A : List I) (w F H : I → I → Rat) :
    pair A w (fun i j => F i j + H i j) = pair A w F + pair A w H := by
  unfold pair
  simp only [Rat.mul_add, add]
theorem pairMono {A : List I} {w F H : I → I → Rat}
    (weights : ∀ i ∈ A, ∀ j ∈ A, 0 ≤ w i j)
    (bound : ∀ i ∈ A, ∀ j ∈ A, F i j ≤ H i j) :
    pair A w F ≤ pair A w H := by
  apply mono
  intro i hi
  apply mono
  intro j hj
  exact Rat.mul_le_mul_of_nonneg_left (bound i hi j hj) (weights i hi j hj)
theorem coarea (A : List I) (w : I → I → Rat) (h : Rat)
    (expands : graphExpansion A w h) (f : I → Rat)
    (pos : ∀ i ∈ A, 0 ≤ f i)
    (small : 2 * A.countP (fun i => decide (0 < f i)) ≤ A.length) :
    2*h*total A f ≤ pair A w (fun i j => gap (f i) (f j)) := by
  obtain ⟨L, per, ord⟩ := sorted (A.map f)
  have mem (i : I) (hi : i ∈ A) : f i ∈ L :=
    per.mem_iff.mpr (List.mem_map.mpr ⟨i, hi, rfl⟩)
  have nn : ∀ z ∈ L, 0 ≤ z := by
    intro z hz
    obtain ⟨i, hi, eq⟩ := List.mem_map.mp (per.mem_iff.mp hz)
    rw [← eq]
    exact pos _ hi
  let R := bands 0 L
  have pl : ∀ p ∈ R, 0 ≤ p.1 ∧ 0 ≤ p.2 := bands_pos ord Rat.le_refl nn
  have left : total A f = total R (fun p => p.2 * total A (fun i => bit p.1 (f i))) := by
    simp only [← scale]
    rw [swap R A]
    apply total_eq
    intro i hi
    exact (layer L ord nn _ (mem i hi)).symm
  have right : pair A w (fun i j => gap (f i) (f j)) =
      total R (fun p => p.2 * pair A w (fun i j => jump p.1 (f i) (f j))) := by
    simp only [← pairScale]
    rw [← pairSwap A w R (fun p i j => p.2 * jump p.1 (f i) (f j))]
    apply total_eq
    intro i hi
    apply total_eq
    intro j hj
    exact congrArg (fun t => w i j * t) (layerGap L ord nn _ _ (mem i hi) (mem j hj)).symm
  rw [left, right, ← scale]
  apply mono
  intro p hp
  obtain ⟨pa, pw⟩ := pl p hp
  have c := compareCount A (fun i => decide (p.1 < f i)) (fun i => decide (0 < f i))
    (by intro i _; simp; grind)
  have e := expands (fun i => decide (p.1 < f i))
      (Nat.le_trans (Nat.mul_le_mul_left 2 c) small)
  rw [countBit, ← Rat.mul_assoc, Rat.mul_comm (2*h) p.2, Rat.mul_assoc]
  exact Rat.mul_le_mul_of_nonneg_left e pw
def norm (A : List I) (f : I → Rat) := total A (fun i => f i * f i)
def energy (A : List I) (w : I → I → Rat) (f : I → Rat) :=
  pair A w (fun i j => (f i - f j)*(f i - f j))
theorem marginal (A : List I) (w : I → I → Rat) (f : I → Rat) (D : Rat)
    (symm : ∀ i ∈ A, ∀ j ∈ A, w i j = w j i) (deg : ∀ i ∈ A, total A (w i) ≤ D) :
    pair A w (fun i j => f i * f i + f j * f j) ≤ 2 * D * norm A f := by
  have one : pair A w (fun i _ => f i * f i) ≤ D * norm A f := by
    unfold pair norm
    rw [← scale]
    apply mono
    intro i hi
    rw [mul]
    exact Rat.mul_le_mul_of_nonneg_right (deg i hi) (square _)
  have eq : pair A w (fun _ j => f j * f j) = pair A w (fun i _ => f i * f i) := by
    unfold pair
    rw [swap A A (fun i j => w i j * (f j * f j))]
    apply total_eq
    intro i hi
    apply total_eq
    intro j hj
    rw [symm j hj i hi]
  rw [pairAdd A w (fun i _ => f i * f i) (fun _ j => f j * f j), eq]
  grind
theorem edgeCauchy (x y D h : Rat) :
    4*D*h*gap (x*x) (y*y) ≤
      4*D*D*((x-y)*(x-y)) + 2*h*h*(x*x+y*y) := by
  have a := square (h * (x-y))
  unfold gap
  split
  · have b := square (2*D*(x-y)-h*(x+y))
    grind
  · have b := square (2*D*(x-y)+h*(x+y))
    grind
theorem supported (A : List I) (w : I → I → Rat) (D h : Rat)
    (hd : 0 < D) (hh : 0 ≤ h)
    (weights : ∀ i ∈ A, ∀ j ∈ A, 0 ≤ w i j)
    (symm : ∀ i ∈ A, ∀ j ∈ A, w i j = w j i)
    (deg : ∀ i ∈ A, total A (w i) ≤ D)
    (expands : graphExpansion A w h)
    (f : I → Rat) (pos : ∀ i ∈ A, 0 ≤ f i)
    (small : 2 * A.countP (fun i => decide (0 < f i)) ≤ A.length) :
    h*h*norm A f ≤ D*energy A w f := by
  have cb := compareCount A (fun i => decide (0 < f i * f i)) (fun i => decide (0 < f i))
    (by
      intro i hi
      have hp := pos i hi
      simp only [decide_eq_true_eq]
      intro sq
      by_cases eq : f i = 0
      · rw [eq, Rat.zero_mul] at sq; grind
      · grind)
  have c := coarea A w h expands (fun i => f i * f i) (fun i _ => square _)
    (Nat.le_trans (Nat.mul_le_mul_left 2 cb) small)
  have hp : 0 < 4*D := Rat.mul_pos (by decide) hd
  have left := Rat.mul_le_mul_of_nonneg_left c (Rat.mul_nonneg (Rat.le_of_lt hp) hh)
  let V := fun i j => gap (f i * f i) (f j * f j)
  let E := fun i j => (f i - f j)*(f i - f j)
  let U := fun i j => f i * f i + f j * f j
  have mid : pair A w (fun i j => 4*D*h*V i j) ≤
      pair A w (fun i j => 4*D*D*E i j + 2*h*h*U i j) :=
    pairMono weights (fun i _ j _ => edgeCauchy _ _ _ _)
  rw [pairScale, pairAdd A w (fun i j => 4*D*D*E i j) (fun i j => 2*h*h*U i j),
      pairScale, pairScale] at mid
  have step := Rat.le_trans left mid
  have last := Rat.mul_le_mul_of_nonneg_left (marginal A w f D symm deg)
      (Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0:Rat) ≤ 2) hh) hh)
  apply Rat.le_of_mul_le_mul_left _ hp
  change 4 * D * h * (2 * h * norm A f) ≤ 4*D*D*energy A w f + 2*h*h*pair A w U at step
  change 2*h*h*pair A w U ≤ 2*h*h*(2*D*norm A f) at last
  grind
def plus (m x : Rat) := if m < x then x-m else 0
def minus (m x : Rat) := if x < m then m-x else 0
theorem medianEdge (m x y : Rat) :
    (plus m x - plus m y)*(plus m x - plus m y) +
    (minus m x - minus m y)*(minus m x - minus m y) ≤ (x-y)*(x-y) := by
  have h₁ : m ≤ x → y ≤ m → 0 ≤ (x-m)*(m-y) := by
    intro a b
    exact Rat.mul_nonneg (by grind) (by grind)
  have h₂ : m ≤ y → x ≤ m → 0 ≤ (y-m)*(m-x) := by
    intro a b
    exact Rat.mul_nonneg (by grind) (by grind)
  have up (z : Rat) (hz : m ≤ z) : plus m z = z-m ∧ minus m z = 0 := by
    unfold plus minus
    grind
  have dn (z : Rat) (hz : z ≤ m) : plus m z = 0 ∧ minus m z = m-z := by
    unfold plus minus
    grind
  rcases Rat.le_total (a:=m) (b:=x) with hx | hx <;> rcases Rat.le_total (a:=m) (b:=y) with hy | hy
  · rw [(up x hx).1, (up y hy).1, (up x hx).2, (up y hy).2]
    grind
  · rw [(up x hx).1, (dn y hy).1, (up x hx).2, (dn y hy).2]
    have h := h₁ hx hy
    grind
  · rw [(dn x hx).1, (up y hy).1, (dn x hx).2, (up y hy).2]
    have h := h₂ hy hx
    grind
  · rw [(dn x hx).1, (dn y hy).1, (dn x hx).2, (dn y hy).2]
    grind
theorem medianNorm (A : List I) (f : I → Rat) (m : Rat) (center : total A f = 0) :
    norm A f ≤ norm A (fun i => plus m (f i)) + norm A (fun i => minus m (f i)) := by
  have eq : norm A (fun i => plus m (f i)) + norm A (fun i => minus m (f i)) =
      total A (fun i => f i * f i - (2*m)*f i + m*m) := by
    unfold norm
    rw [← add]
    apply total_eq
    intro i _
    unfold plus minus
    grind
  rw [eq, add, sub, scale, center, const]
  have non := Rat.mul_nonneg (Rat.natCast_nonneg (a := A.length)) (square m)
  unfold norm
  grind
theorem meanZero (A : List I) (w : I → I → Rat) (D h : Rat)
    (hd : 0 < D) (hh : 0 ≤ h)
    (weights : ∀ i ∈ A, ∀ j ∈ A, 0 ≤ w i j)
    (symm : ∀ i ∈ A, ∀ j ∈ A, w i j = w j i)
    (deg : ∀ i ∈ A, total A (w i) ≤ D)
    (expands : graphExpansion A w h)
    (f : I → Rat) (center : total A f = 0) :
    h*h*norm A f ≤ D*energy A w f := by
  obtain ⟨m, below, above⟩ := median A f
  let p := fun i => plus m (f i)
  let n := fun i => minus m (f i)
  have sp := supported A w D h hd hh weights symm deg expands p
    (by intro i _; unfold p plus; grind)
    (Nat.le_trans (Nat.mul_le_mul_left 2 (compareCount _ _ _ (by
      intro i _
      simp only [decide_eq_true_eq]
      unfold p plus
      grind))) above)
  have sn := supported A w D h hd hh weights symm deg expands n
    (by intro i _; unfold n minus; grind)
    (Nat.le_trans (Nat.mul_le_mul_left 2 (compareCount _ _ _ (by
      intro i _
      simp only [decide_eq_true_eq]
      unfold n minus
      grind))) below)
  have le : energy A w p + energy A w n ≤ energy A w f := by
    unfold energy
    rw [← pairAdd]
    exact pairMono weights (fun i _ j _ => medianEdge _ _ _)
  have lo : h*h*norm A f ≤ h*h*(norm A p + norm A n) :=
    Rat.mul_le_mul_of_nonneg_left (medianNorm A f m center) (square h)
  have hi := Rat.mul_le_mul_of_nonneg_left le (Rat.le_of_lt hd)
  grind
theorem energyUpper (A : List I) (w : I → I → Rat) (D : Rat)
    (weights : ∀ i ∈ A, ∀ j ∈ A, 0 ≤ w i j)
    (symm : ∀ i ∈ A, ∀ j ∈ A, w i j = w j i)
    (deg : ∀ i ∈ A, total A (w i) ≤ D) (f : I → Rat) :
    energy A w f ≤ 4*D*norm A f := by
  have step : energy A w f ≤ pair A w (fun i j => 2 * (f i*f i + f j*f j)) := by
    apply pairMono weights
    intro i _ j _
    have h := square (f i+f j)
    grind
  rw [pairScale] at step
  have h := marginal A w f D symm deg
  grind
theorem energyPair (A : List I) (w : I → I → Rat)
    (symm : ∀ i ∈ A, ∀ j ∈ A, w i j = w j i) (f : I → Rat) :
    energy A w f = 2 * pair A w (fun i j => f i * (f i - f j)) := by
  let F := fun i j => f i * (f i - f j)
  have eq : energy A w f = pair A w (fun i j => F i j + F j i) := by
    apply total_eq
    intro i _
    apply total_eq
    intro j _
    unfold F
    grind
  have rev : pair A w (fun i j => F j i) = pair A w F := by
    unfold pair
    rw [swap A A (fun i j => w i j * F j i)]
    apply total_eq
    intro i hi
    apply total_eq
    intro j hj
    rw [symm j hj i hi]
  rw [eq, pairAdd A w F (fun i j => F j i), rev]
  change pair A w F + pair A w F = 2 * pair A w F
  grind
variable [DecidableEq I]
theorem lazyRow (A : List I) (w : I → I → Rat) (D : Rat)
    (nd : A.Nodup) (hd : 0 < D) (f : I → Rat) {i : I} (hi : i ∈ A) :
    total A (fun j => w i j * (f i * (f i - f j))) =
      2 * D * (f i * f i - 1 * f i * act A (lazyP A w D) f i) := by
  have pos : 0 < 2 * D := Rat.mul_pos (by decide) hd
  have row : 2*D*act A (lazyP A w D) f i =
      2*D*f i + total A (fun j => w i j * f j) - total A (w i) * f i := by
    calc
      _ = total A (fun j => 2*D*(if i=j then f j else 0) + w i j * f j -
            (if i = j then total A (w i) * f j else 0)) := by
        unfold act
        rw [← scale]
        apply total_eq
        intro j _
        unfold lazyP
        have h := Rat.div_mul_cancel (a := w i j - (if i = j then total A (w i) else 0))
          (Rat.ne_of_gt pos)
        by_cases he : i = j <;> simp only [he, if_false, if_true] at * <;> grind
      _ = _ := by
        rw [sub, add, scale, pointMass nd hi f, pointMass nd hi (fun j => total A (w i) * f j)]
  calc
    _ = total A (fun j => w i j * (f i*f i) - (w i j * f j) * f i) := by
      apply total_eq
      intro j _
      grind
    _ = _ := by
      rw [sub, mul, mul]
      rw [show 2*D*(f i*f i - 1*f i*act A (lazyP A w D) f i) =
            2*D*(f i*f i) - (2*D*act A (lazyP A w D) f i)*f i by grind, row]
      grind
theorem lazyForm (A : List I) (w : I → I → Rat) (D : Rat)
    (nd : A.Nodup) (hd : 0 < D)
    (symm : ∀ i ∈ A, ∀ j ∈ A, w i j = w j i) (f : I → Rat) :
    energy A w f = 4 * D * (norm A f - dot A (fun _ => 1) f (act A (lazyP A w D) f)) := by
  rw [energyPair A w symm f]
  have eq : pair A w (fun i j => f i * (f i - f j)) =
      total A (fun i => 2*D*(f i*f i - 1*f i*act A (lazyP A w D) f i)) := by
    exact total_eq (fun i hi => lazyRow A w D nd hd f hi)
  rw [eq, scale, sub]
  unfold norm dot
  grind
theorem lazyBounds (A : List I) (w : I → I → Rat) (D h : Rat)
    (nd : A.Nodup) (hd : 0 < D) (hh : 0 ≤ h)
    (weights : ∀ i ∈ A, ∀ j ∈ A, 0 ≤ w i j)
    (symm : ∀ i ∈ A, ∀ j ∈ A, w i j = w j i)
    (deg : ∀ i ∈ A, total A (w i) ≤ D) (expands : graphExpansion A w h) :
    (∀ f : I → Rat, 0 ≤ dot A (fun _=>1) f (act A (lazyP A w D) f)) ∧
    ∀ f : I → Rat, total A f = 0 →
      dot A (fun _=>1) f (act A (lazyP A w D) f) ≤
        (1 - h*h/(4*D*D)) * dot A (fun _=>1) f f := by
  have hp : 0 < 4*D := Rat.mul_pos (by decide) hd
  constructor
  · intro f
    have h := energyUpper A w D weights symm deg f
    rw [lazyForm A w D nd hd symm f] at h
    apply Rat.le_of_mul_le_mul_left _ hp
    grind
  · intro f center
    have h₁ := meanZero A w D h hd hh weights symm deg expands f center
    rw [lazyForm A w D nd hd symm f] at h₁
    have p : 0 < 4*D*D := Rat.mul_pos hp hd
    have normeq : dot A (fun _=>1) f f = norm A f := by simp [dot, norm, Rat.one_mul]
    rw [normeq]
    apply Rat.le_of_mul_le_mul_right _ p
    have div := Rat.div_mul_cancel (a := h*h) (Rat.ne_of_gt p)
    have simplify : (1-h*h/(4*D*D))*(4*D*D) = 4*D*D - h*h := by grind
    rw [Rat.mul_assoc (1-h*h/(4*D*D)) (norm A f) (4*D*D), Rat.mul_comm (norm A f) (4*D*D),
      ← Rat.mul_assoc (1-h*h/(4*D*D)) (4*D*D) (norm A f), simplify]
    grind
end Cheeger
-- CheegerTransfer
namespace Cheeger
open Routes
variable {V I : Type} [DecidableEq V]
def rho (D h : Rat) := 1 - h*h/(8*D*D)
theorem rho_bounds {D h : Rat} (hd : 0 < D) (hh : 0 ≤ h) (hu : h ≤ D) :
    0 < rho D h ∧ 1 - h*h/(4*D*D) ≤ rho D h := by
  have a : 0 < 4*D*D := Rat.mul_pos (Rat.mul_pos (by decide) hd) hd
  have b : 0 < 8*D*D := Rat.mul_pos (Rat.mul_pos (by decide) hd) hd
  have h₄ := Rat.div_mul_cancel (a := h*h) (Rat.ne_of_gt a)
  have h₈ := Rat.div_mul_cancel (a := h*h) (Rat.ne_of_gt b)
  have hj := Rat.mul_le_mul_of_nonneg_right hu hh
  have hk := Rat.mul_le_mul_of_nonneg_left hu (Rat.le_of_lt hd)
  have hp := Rat.mul_pos hd hd
  have hpos : h*h/(8*D*D) < 1 := by
    by_cases hc : 1 ≤ h*h/(8*D*D)
    · have hf := Rat.mul_le_mul_of_nonneg_right hc (Rat.le_of_lt b)
      grind
    grind
  unfold rho
  constructor
  · grind
  have hstep : h*h/(8*D*D) ≤ h*h/(4*D*D) := by
    apply Rat.le_of_mul_le_mul_right _ b
    have hn := square h
    grind
  grind
theorem asWalk (A : List V) (w : V → V → Rat) (D h : Rat)
    (nd : A.Nodup) (hd : 0 < D) (hh : 0 ≤ h) (hu : h ≤ D)
    (weights : ∀ i ∈ A, ∀ j ∈ A, 0 ≤ w i j)
    (symm : ∀ i ∈ A, ∀ j ∈ A, w i j = w j i)
    (deg : ∀ i ∈ A, total A (w i) ≤ D)
    (bounds : (∀ f : V → Rat, 0 ≤ dot A (fun _ => 1) f (act A (lazyP A w D) f)) ∧
      ∀ f : V → Rat, total A f = 0 →
        dot A (fun _ => 1) f (act A (lazyP A w D) f) ≤
          (1-h*h/(4*D*D))*dot A (fun _ => 1) f f) :
    Routes.Walk A (lazyP A w D) (rho D h) := by
  obtain ⟨hr,hm⟩ := rho_bounds hd hh hu
  refine ⟨nd, fun _ hi _ hj => lazyNonnegative hd weights deg hi hj,
    fun _ hi _ hj => lazySymm symm hi hj,
    fun _ hi => lazyNormalized nd hi, hr, bounds.1, ?_⟩
  intro f hf
  have hn : 0 ≤ dot A (fun _ => 1) f f := by
    unfold dot
    simp only [Rat.one_mul]
    exact nonneg (fun _ _ => square _)
  exact Rat.le_trans (bounds.2 f hf) (Rat.mul_le_mul_of_nonneg_right hm hn)
end Cheeger
namespace Cheeger
open Routes
variable {V I : Type} [DecidableEq V]
theorem graphWalk (X : List V) (w : V → V → Rat) (D h : Rat)
    (nd : X.Nodup) (hd : 0 < D) (hh : 0 ≤ h) (hu : h ≤ D)
    (weights : ∀ i ∈ X, ∀ j ∈ X, 0 ≤ w i j)
    (symm : ∀ i ∈ X, ∀ j ∈ X, w i j = w j i)
    (deg : ∀ i ∈ X, total X (w i) ≤ D) (expands : graphExpansion X w h) :
    Routes.Walk X (lazyP X w D) (rho D h) :=
  asWalk X w D h nd hd hh hu weights symm deg
    (lazyBounds X w D h nd hd hh weights symm deg expands)
theorem graphMixing {A : List I} {X : List V} {b C p : Rat} {T : Nat}
    (w : V → V → Rat) (D h : Rat)
    (nd : X.Nodup) (hd : 0 < D) (hh : 0 ≤ h) (hu : h ≤ D)
    (weights : ∀ i ∈ X, ∀ j ∈ X, 0 ≤ w i j)
    (symm : ∀ i ∈ X, ∀ j ∈ X, w i j = w j i)
    (deg : ∀ i ∈ X, total X (w i) ≤ D) (expands : graphExpansion X w h)
    (R : Terminals A X b C) (hp : 0 < p) (late : R.Late (lazyP X w D) T p)
    (small : 4*(rho D h)^(2*T) ≤ p) :
    (R.chain (graphWalk X w D h nd hd hh hu weights symm deg expands) hp late).Mixing
      ((rho D h)^(2*T)) (2*(rho D h)^(2*T)/p) :=
  R.mixing _ hp late small
end Cheeger
-- GraphWalk
namespace GraphWalk
open Routes Cheeger
variable {V : Type} {A : List V} {E : V → V → Prop} {D : Nat} {h : Rat}
noncomputable def Adj (E : V → V → Prop) (x y : V) : Rat := by
  classical
  exact if E x y then 1 else 0
theorem adj_nonnegative (E : V → V → Prop) (x y : V) : 0 ≤ Adj E x y := by
  unfold Adj
  split <;> decide
theorem adj_symmetric (sym : ∀ x y, E x y → E y x) (x y : V) : Adj E x y = Adj E y x := by
  by_cases e : E x y
  · simp [Adj,e,sym x y e]
  · have f : ¬ E y x := fun h => e (sym y x h)
    simp [Adj,e,f]
private theorem num (L : List V) (f : V → Bool) :
    total L (fun y => if f y then 1 else 0) = (L.countP f : Rat) := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    rw [total_cons, List.countP_cons, ih, Rat.natCast_add]
    cases f x <;> simp <;> grind
theorem adj_degree (deg : _root_.Blocks.DegreeBound E A D) (nd : A.Nodup)
    (x : V) (hx : x ∈ A) : total A (Adj E x) ≤ (D:Rat) := by
  classical
  let f := fun y => decide (E x y)
  have hc := deg x hx (A.filter f) List.filter_sublist.subset
    (nd.sublist List.filter_sublist) (fun _ hy => of_decide_eq_true (List.mem_filter.mp hy).2)
  rw [← List.countP_eq_length_filter] at hc
  have e : total A (Adj E x) = (A.countP f : Rat) := by
    rw [← num]
    apply total_eq
    intro y _
    simp [f,Adj]
  rw [e]
  exact Rat.natCast_le_natCast.mpr hc
private theorem both_counts (A : List V) (S : V → Bool) :
    A.countP S + A.countP (fun x => !(S x)) = A.length := by
  induction A with
  | nil => rfl
  | cons x xs ih =>
    rw [List.countP_cons,List.countP_cons,List.length_cons]
    cases S x <;> simp <;> omega
private theorem no_small_component (hh : 0 < h) (expands : graphExpansion A (Adj E) h)
    (S : V → Bool) (nonempty : ∃ x ∈ A, S x = true)
    (closed : ∀ x ∈ A, ∀ y ∈ A, E x y → S x = S y) :
    A.length < 2*A.countP S := by
  by_cases le : 2*A.countP S ≤ A.length
  · have bd := expands S le
    have z : ∀ x ∈ A, total A (fun y =>
        Adj E x y * (if S x = S y then (0:Rat) else 1)) = 0 := by
      intro x hx
      have e : ∀ y ∈ A, Adj E x y * (if S x = S y then (0:Rat) else 1) = 0 := by
        intro y hy
        by_cases ed : E x y
        · rw [if_pos (closed x hx y hy ed), Rat.mul_zero]
        · simp [Adj,ed,Rat.zero_mul]
      rw [total_eq (g:=fun _ => 0) e, const, Rat.mul_zero]
    rw [total_eq (g:=fun _ => 0) z, const, Rat.mul_zero] at bd
    have pos := Rat.mul_pos (Rat.mul_pos (by decide : (0:Rat) < 2) hh)
      (Rat.natCast_pos.mpr (List.countP_pos_iff.mpr nonempty))
    grind
  · omega
theorem connected (hh : 0 < h) (expands : graphExpansion A (Adj E) h) :
    _root_.Blocks.Connected E A := by
  classical
  intro x hx y hy
  by_cases hxy : _root_.Blocks.Path E A x y
  · exact hxy
  let S := fun v => decide (_root_.Blocks.Path E A x v)
  have closed : ∀ v ∈ A, ∀ w ∈ A, E v w → S v = S w := by
    intro v hv w hw e
    have step : _root_.Blocks.Path E A v w := .edge hv hw e
    apply Bool.eq_iff_iff.mpr
    simp only [S, decide_eq_true_eq]
    exact ⟨fun p => .trans p step, fun q => .trans q (.symm step)⟩
  have h₁ := no_small_component hh expands S ⟨x,hx,decide_eq_true (.refl hx)⟩ closed
  have h₂ := no_small_component hh expands (fun v => !(S v)) ⟨y,hy,by simp [S,hxy]⟩
    (fun v hv w hw e => congrArg Bool.not (closed v hv w hw e))
  have := both_counts A S
  omega
theorem rho_lt_one {D : Rat} (hd : 0 < D) (hh : 0 < h) : rho D h < 1 := by
  have hp := Rat.mul_pos (Rat.mul_pos (by decide : (0:Rat) < 8) hd) hd
  have hq := Rat.mul_pos (Rat.mul_pos hh hh) (Rat.inv_pos.mpr hp)
  unfold rho
  rw [Rat.div_def]
  grind
variable [DecidableEq V]
theorem law (A : List V) (D : Nat) (x y : V) (ne : x ≠ y)
    (step : 0 < lazyP A (Adj E) (D:Rat) x y) : E x y := by
  by_cases h : E x y
  · exact h
  · simp [lazyP,Adj,h,ne,Rat.div_def,Rat.sub_self,Rat.zero_mul,Rat.add_zero] at step
theorem support (deg : _root_.Blocks.DegreeBound E A D) (nd : A.Nodup)
    (x : V) (hx : x ∈ A) :
    A.countP (fun y => decide (0 < lazyP A (Adj E) (D:Rat) x y)) ≤ D+1 := by
  obtain ⟨L,len,contains⟩ := Balls.degree_balls deg nd x hx
  rw [List.countP_eq_length_filter]
  refine Nat.le_trans ((nd.sublist List.filter_sublist).length_le_of_subset ?_) len
  intro y hy
  obtain ⟨hy,h⟩ := List.mem_filter.mp hy
  apply contains y hy
  by_cases ne : x = y
  · exact .inl ne
  · exact .inr (law A D x y ne (of_decide_eq_true h))
theorem loops (irr : ∀ x, ¬ E x x) (deg : _root_.Blocks.DegreeBound E A D)
    (nd : A.Nodup) (hd : 0 < (D:Rat)) (x : V) (hx : x ∈ A) :
    0 < lazyP A (Adj E) (D:Rat) x x := by
  have h₁ := adj_degree deg nd x hx
  have hp : 0 < 2*(D:Rat) := Rat.mul_pos (by decide) hd
  have h₀ : Adj E x x = 0 := by simp [Adj, irr x]
  have h₂ : 0 < lazyP A (Adj E) (D:Rat) x x * (2*(D:Rat)) := by
    unfold lazyP
    rw [if_pos rfl, if_pos rfl, Rat.add_mul, Rat.div_mul_cancel (Rat.ne_of_gt hp), h₀]
    grind
  by_cases le : lazyP A (Adj E) (D:Rat) x x ≤ 0
  · have := Rat.mul_le_mul_of_nonneg_right le (Rat.le_of_lt hp)
    rw [Rat.zero_mul] at this
    grind
  · grind
theorem from_graph (sym : ∀ x y, E x y → E y x) (irr : ∀ x, ¬ E x x)
    (deg : _root_.Blocks.DegreeBound E A D) (nd : A.Nodup) (hh : 0 < h) (hu : h ≤ (D:Rat))
    (expands : graphExpansion A (Adj E) h) :
    Walk A (lazyP A (Adj E) (D:Rat)) (rho (D:Rat) h) ∧
    _root_.Blocks.Connected E A ∧ rho (D:Rat) h < 1 ∧
    (∀ x ∈ A, A.countP (fun y => decide (0 < lazyP A (Adj E) (D:Rat) x y)) ≤ D+1) ∧
    (∀ x ∈ A, 0 < lazyP A (Adj E) (D:Rat) x x) ∧
    (∀ x ∈ A, ∀ y ∈ A, x ≠ y → 0 < lazyP A (Adj E) (D:Rat) x y → E x y) := by
  have hd : 0 < (D:Rat) := by grind
  exact ⟨graphWalk A (Adj E) (D:Rat) h nd hd (Rat.le_of_lt hh) hu
    (fun x _ y _ => adj_nonnegative E x y) (fun x _ y _ => adj_symmetric sym x y)
    (adj_degree deg nd) expands,
    connected hh expands, rho_lt_one hd hh, support deg nd, loops irr deg nd hd,
    fun x _ y _ => law A D x y⟩
end GraphWalk
-- Construction
namespace UniformGirth
open Routes Marking Marking.Power
theorem terminal_threshold {b k n c z f t g : Nat}
    (hb : 0 < b) (hc : 0 < c)
    (size : markProb b k * (n:Rat) ≤ 2 * (c:Rat) * (b:Rat) * (z:Rat))
    (many : (64*f*(2*c*b)*b^k)*t^g ≤ n) :
    64*f*t^g ≤ z := by
  have h := Rat.mul_le_mul_of_nonneg_right size (Rat.pow_nonneg (n:=k) (Rat.natCast_nonneg (a:=b)))
  have he := (power_law (K:=k) hb).2.2
  rw [Rat.mul_comm (markProb b k),Rat.mul_assoc,he,Rat.mul_one] at h
  have hh : n ≤ (2*c*b*z)*b^k := by
    apply Rat.natCast_le_natCast.mp
    simp only [Rat.natCast_mul, Rat.natCast_pow]
    exact h
  have eq : (64*f*(2*c*b)*b^k)*t^g = 64*f*t^g*(2*c*b*b^k) := by grind
  have eq' : 2*c*b*z*b^k = z*(2*c*b*b^k) := by grind
  rw [eq] at many
  rw [eq'] at hh
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans many hh)
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hc) hb) (Nat.pow_pos hb))
theorem all_graphs (D : Nat) (hD : 3 ≤ D) (h : Rat) (hh : 0 < h) (hu : h ≤ (D:Rat)) :
    ∃ U Z A F N : Nat, 0 < U ∧ 0 < Z ∧ 0 < A ∧ 2 ≤ F ∧
      ∀ (V : Type) [DecidableEq V] (X : List V) (E : V → V → Prop),
      (∀ x, x ∈ X) → X.Nodup → (∀ x y, E x y → E y x) → (∀ x, ¬ E x x) →
      _root_.Blocks.DegreeBound E X D → Cheeger.graphExpansion X (GraphWalk.Adj E) h →
      N ≤ X.length → ∀ g : Nat, 2 ≤ g → A*F^g ≤ X.length → Result X E g U Z := by
  let C := D+1
  have hC : 2 ≤ C := by unfold C; omega
  have hd : 0 < (D:Rat) := Rat.natCast_pos.mpr (by omega)
  have hρ := (Cheeger.rho_bounds hd (Rat.le_of_lt hh) hu).1
  have hρ' := GraphWalk.rho_lt_one hd hh
  obtain ⟨a,ℓ,ha,hℓ,ha',hℓ'⟩ := exponents hρ hρ' hC
  obtain ⟨m,hm,hb,hb4,hlarge,hd1,hbig,hpos,hmean,hpoly⟩ := choose_scale C a ℓ hC hℓ
  obtain ⟨hm₁,hm₂,hk,hB,hT,hr,hrt⟩ := first hC ha hm (Rat.le_of_lt hρ) ha'
  obtain ⟨hsm,hratio⟩ := cut hC hm hℓ'
  have hp : 0 < C := by omega
  have hM : 0 < maxFibre D (b C m) (T a m) :=
    Nat.mul_pos (Nat.mul_pos hp hb) (Nat.pow_pos hp)
  have hZ : 0 < bound D (b C m) (T a m) (u ℓ m) :=
    Nat.mul_pos hM (by omega)
  have hA : 0 < 64*(4*C)*(2*C*b C m)*(b C m)^(K a) :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.mul_pos (by decide) hp))
      (Nat.mul_pos (Nat.mul_pos (by decide) hp) hb)) (Nat.pow_pos hb)
  refine ⟨u ℓ m,bound D (b C m) (T a m) (u ℓ m),64*(4*C)*(2*C*b C m)*(b C m)^(K a),
    6*(4*C)*d C ℓ m,(b C m)^(B a),hpos,hZ,hA,hbig,?_⟩
  intro V inst X E all nd sym irr deg exp hn g hg hg'
  obtain ⟨M,conn,_,support,loops,law⟩ := GraphWalk.from_graph sym irr deg nd hh hu exp
  have hn' : ((b C m):Rat)^(B a) ≤ (X.length:Rat) := by
    rw [← Rat.natCast_pow]; exact Rat.natCast_le_natCast.mpr hn
  obtain ⟨I,R,Z⟩ := walk_terminals M E D (b C m) (r a m) (T a m) (j a) (K a) (B a) (L a)
    sym deg conn support loops hb4 hlarge hm₁ hm₂ hk hB hn' hT
  have cutg := terminal_threshold hb hp Z.many hg'
  have hb' : K a + 6 ≤ B a := by unfold B K j; omega
  obtain ⟨sm,scy,sd,sc⟩ := SecondScale.estimates _ C (b C m) (K a) (B a) X.length
    (T a m) (r a m) (d C ℓ m) hρ hC hb4 hb' hn hT hr hd1 hpoly
  exact from_terminals R M Z all sym deg support loops law hg hrt hpos hmean hsm hratio
    hbig cutg sm scy sd sc
end UniformGirth
-- FromSimple
namespace FromSimple
variable {n D : ℕ}
noncomputable def vertices (n : ℕ) := (Finset.univ : Finset (Fin n)).toList
noncomputable def bdry (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : ℕ :=
  {e : Fin n × Fin n | e.1 ∈ S ∧ e.2 ∉ S ∧ G.Adj e.1 e.2}.ncard
def cheeger (G : SimpleGraph (Fin n)) (c : ℝ) : Prop :=
  ∀ S : Finset (Fin n), 0 < S.card → 2 * S.card ≤ n →
    c * (S.card : ℝ) < (bdry G S : ℝ)
theorem mem_vertices (i : Fin n) : i ∈ vertices n := by
  simp [vertices]
theorem nodup_vertices (n : ℕ) : (vertices n).Nodup :=
  Finset.nodup_toList _
theorem length_vertices (n : ℕ) : (vertices n).length = n := by
  simp [vertices]
theorem degree (G : SimpleGraph (Fin n)) (hd : ∀ v, (G.neighborSet v).ncard ≤ D) :
    Blocks.DegreeBound G.Adj (vertices n) D := by
  intro v _ L _ hn ha
  have hs : (↑L.toFinset : Set (Fin n)) ⊆ G.neighborSet v := by
    intro x hx
    exact (G.mem_neighborSet v x).mpr (ha x (List.mem_toFinset.mp hx))
  have h := Nat.le_trans (Set.ncard_le_ncard hs) (hd v)
  rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup hn] at h
  exact h
theorem total_eq_univ (f : Fin n → Rat) :
    Routes.total (vertices n) f = ∑ i, f i := by
  unfold Routes.total vertices
  rw [← List.sum_toFinset f (Finset.nodup_toList _), Finset.toList_toFinset]
noncomputable def selected (S : Fin n → Bool) : Finset (Fin n) :=
  ((vertices n).filter S).toFinset
theorem mem_selected (S : Fin n → Bool) (i : Fin n) : i ∈ selected S ↔ S i = true := by
  simp [selected,mem_vertices]
theorem card_selected (S : Fin n → Bool) : (selected S).card = (vertices n).countP S := by
  rw [selected, List.toFinset_card_of_nodup ((nodup_vertices _).filter S),
    List.countP_eq_length_filter]
noncomputable def out (G : SimpleGraph (Fin n)) (S : Fin n → Bool) (i j : Fin n) : Rat := by
  classical
  exact if S i = true ∧ S j ≠ true ∧ G.Adj i j then 1 else 0
theorem outgoing (G : SimpleGraph (Fin n)) (S : Fin n → Bool) :
    (∑ i, ∑ j, out G S i j) = (bdry G (selected S) : Rat) := by
  classical
  let P := fun e : Fin n × Fin n => S e.1 = true ∧ S e.2 ≠ true ∧ G.Adj e.1 e.2
  have he : {e : Fin n × Fin n | e.1 ∈ selected S ∧ e.2 ∉ selected S ∧ G.Adj e.1 e.2} =
      (↑(Finset.univ.filter P) : Set (Fin n × Fin n)) := by
    ext e
    simp [P,mem_selected]
  rw [bdry, he, Set.ncard_coe_finset, ← Finset.sum_boole, Fintype.sum_prod_type]
  rfl
theorem doubled (G : SimpleGraph (Fin n)) (S : Fin n → Bool) :
    Routes.total (vertices n) (fun i => Routes.total (vertices n) (fun j =>
      GraphWalk.Adj G.Adj i j * (if S i = S j then (0:Rat) else 1))) =
      2 * (bdry G (selected S) : Rat) := by
  classical
  have h (i j : Fin n) : GraphWalk.Adj G.Adj i j * (if S i = S j then (0:Rat) else 1) =
      out G S i j + out G S j i := by
    have hg := G.adj_comm j i
    cases hi : S i <;> cases hj : S j <;> simp [GraphWalk.Adj, out, hi, hj, hg]
  simp only [total_eq_univ, h, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f:=fun i j => out G S j i), outgoing, two_mul]
theorem expansion (G : SimpleGraph (Fin n)) {ε : ℝ} {h : Rat}
    (hc : cheeger G ε) (hh : (h:ℝ) ≤ ε) :
    Cheeger.graphExpansion (vertices n) (GraphWalk.Adj G.Adj) h := by
  intro S hs
  rw [doubled, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by decide : (0:Rat) ≤ 2)
  rw [← card_selected]
  by_cases hp : 0 < (selected S).card
  · have hs' : 2 * (selected S).card ≤ n := by
      rw [card_selected]
      rwa [length_vertices] at hs
    apply (Rat.cast_le (K:=ℝ)).mp
    rw [Rat.cast_mul, Rat.cast_natCast, Rat.cast_natCast]
    exact (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _)).trans
      (le_of_lt (hc (selected S) hp hs'))
  · rw [show (selected S).card = 0 by omega, Nat.cast_zero, mul_zero]
    exact Nat.cast_nonneg _
end FromSimple
-- ToSimple
namespace ToSimple
variable {V : Type}
def graph (F : List (V × V)) : SimpleGraph V :=
  SimpleGraph.fromRel (fun x y => (x,y) ∈ F)
theorem subgraph (G : SimpleGraph V) (F : List (V × V))
    (inside : ∀ e ∈ F, G.Adj e.1 e.2) : graph F ≤ G := by
  intro x y h
  rcases h.2 with h|h
  · exact inside (x,y) h
  · exact (inside (y,x) h).symm
theorem readWalk (F : List (V × V)) {x y : V} (w : (graph F).Walk x y) :
    ∃ P : List (V × V), Lifting.Walk Prod.fst Prod.snd x y P ∧ P ⊆ F ∧
      P.map (fun e => Sym2.mk e.1 e.2) = w.edges := by
  induction w with
  | nil => exact ⟨[], .nil _, by simp, rfl⟩
  | @cons x y z adj w ih =>
    obtain ⟨P, walk, sub, edges⟩ := ih
    rcases adj.2 with h|h
    · refine ⟨(x,y)::P, .cons (.inl ⟨rfl,rfl⟩) walk, List.cons_subset.mpr ⟨h, sub⟩, ?_⟩
      rw [List.map_cons, edges, SimpleGraph.Walk.edges_cons]
    · refine ⟨(y,x)::P, .cons (.inr ⟨rfl,rfl⟩) walk, List.cons_subset.mpr ⟨h, sub⟩, ?_⟩
      rw [List.map_cons, edges, SimpleGraph.Walk.edges_cons]
      exact congrArg (fun e => e :: w.edges) Sym2.eq_swap
theorem girth (F : List (V × V)) (g : ℕ)
    (bound : Lifting.GirthAtLeast Prod.fst Prod.snd F g) :
    ∀ (v : V) (w : (graph F).Walk v v), w.IsCycle → g ≤ w.length := by
  intro v w cyc
  obtain ⟨P, walk, sub, edges⟩ := readWalk F w
  have len : P.length = w.length := by
    simpa only [List.length_map, SimpleGraph.Walk.length_edges] using
      congrArg List.length edges
  have nd : P.Nodup := List.Nodup.of_map (fun e => Sym2.mk e.1 e.2)
    (edges.symm ▸ cyc.edges_nodup)
  have ne : P ≠ [] := by
    intro empty
    have large := cyc.three_le_length
    rw [empty,List.length_nil] at len
    omega
  exact (bound _ _ walk sub nd ne).trans_eq len
section Boundary
variable [DecidableEq V]
def side (S : Finset V) (x : V) : Bool := decide (x ∈ S)
def orient (S : Finset V) (e : V × V) : V × V :=
  if e.1 ∈ S then e else (e.2,e.1)
abbrev cut (F : List (V × V)) (S : Finset V) :=
  F.filter (Lifting.boundary Prod.fst Prod.snd (side S))
theorem cut_iff {F : List (V × V)} {S : Finset V} {x y : V} :
    (x,y) ∈ cut F S ↔ (x,y) ∈ F ∧ ((x ∈ S ∧ y ∉ S) ∨ (x ∉ S ∧ y ∈ S)) := by
  by_cases a : x ∈ S <;> by_cases b : y ∈ S <;>
    simp [cut,Lifting.boundary,side,a,b]
theorem orient_nodup (F : List (V × V)) (S : Finset V) (nd : F.Nodup)
    (rev : ∀ e ∈ F, (e.2,e.1) ∉ F) :
    ((cut F S).map (orient S)).Nodup := by
  apply List.Nodup.map_on _ (nd.sublist List.filter_sublist)
  intro e he d hd eq
  have out := rev e (List.mem_filter.mp he).1
  have mem := (List.mem_filter.mp hd).1
  obtain ⟨x,y⟩ := e
  obtain ⟨a,b⟩ := d
  by_cases hx : x ∈ S <;> by_cases ha : a ∈ S <;>
    simp [orient,hx,ha] at eq ⊢ <;> grind
theorem mem_orient (F : List (V × V)) (S : Finset V) (x y : V) :
    (x,y) ∈ (cut F S).map (orient S) ↔
      x ∈ S ∧ y ∉ S ∧ (graph F).Adj x y := by
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,h,eq⟩ := List.mem_map.mp h
    obtain ⟨mem,sep⟩ := cut_iff.mp h
    rcases sep with ⟨ha,hb⟩|⟨ha,hb⟩
    · simp [orient,ha] at eq
      rcases eq with ⟨rfl,rfl⟩
      exact ⟨ha,hb,fun eq => hb (eq ▸ ha),Or.inl mem⟩
    · simp [orient,ha] at eq
      rcases eq with ⟨rfl,rfl⟩
      exact ⟨hb,ha,fun eq => ha (eq ▸ hb),Or.inr mem⟩
  · rintro ⟨hx,hy,_,h|h⟩
    · exact List.mem_map.mpr ⟨(x,y),cut_iff.mpr ⟨h,.inl ⟨hx,hy⟩⟩,by simp [orient,hx]⟩
    · exact List.mem_map.mpr ⟨(y,x),cut_iff.mpr ⟨h,.inr ⟨hy,hx⟩⟩,by simp [orient,hy]⟩
theorem boundary_eq (F : List (V × V)) (nd : F.Nodup)
    (rev : ∀ e ∈ F, (e.2,e.1) ∉ F) (S : Finset V) :
    {e : V × V | e.1 ∈ S ∧ e.2 ∉ S ∧ (graph F).Adj e.1 e.2}.ncard =
      (cut F S).length := by
  have set_eq : {e : V × V | e.1 ∈ S ∧ e.2 ∉ S ∧ (graph F).Adj e.1 e.2} =
      (↑((cut F S).map (orient S)).toFinset : Set (V × V)) := by
    ext ⟨x,y⟩
    exact (mem_orient F S x y).symm.trans List.mem_toFinset.symm
  rw [set_eq, Set.ncard_coe_finset, List.toFinset_card_of_nodup (orient_nodup F S nd rev),
    List.length_map]
theorem count_side (X : List V) (hX : ∀ v, v ∈ X) (hn : X.Nodup) (S : Finset V) :
    X.countP (side S) = S.card := by
  have eq : (X.filter (side S)).toFinset = S := by
    ext x
    simp [side, hX]
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup
    (hn.sublist List.filter_sublist), eq]
end Boundary
theorem realize {n : ℕ} (X : List (Fin n)) (G : SimpleGraph (Fin n))
    (hX : ∀ v, v ∈ X) (hn : X.Nodup)
    (F : List (Fin n × Fin n)) (nd : F.Nodup)
    (inside : ∀ e ∈ F, e.1 ∈ X ∧ e.2 ∈ X ∧ G.Adj e.1 e.2)
    (rev : ∀ e ∈ F, (e.2,e.1) ∉ F)
    (g u B : ℕ) (hg : Lifting.GirthAtLeast Prod.fst Prod.snd F g)
    (expand : ∀ p : Fin n → Bool,
      u * min (X.countP p) (X.countP (fun v => !(p v))) ≤
        B * (F.filter (Lifting.boundary Prod.fst Prod.snd p)).length) :
    ∃ H : SimpleGraph (Fin n), H ≤ G ∧
      (∀ S : Finset (Fin n), 2 * S.card ≤ n →
        u * S.card ≤ B *
          {e : Fin n × Fin n | e.1 ∈ S ∧ e.2 ∉ S ∧ H.Adj e.1 e.2}.ncard) ∧
      (∀ (v : Fin n) (w : H.Walk v v), w.IsCycle → g ≤ w.length) := by
  refine ⟨graph F, subgraph G F (fun e he => (inside e he).2.2), ?_, girth F g hg⟩
  intro S half
  have nX : X.length = n := by
    have univ : X.toFinset = Finset.univ := by ext v; simp [hX]
    rw [← List.toFinset_card_of_nodup hn, univ, Finset.card_univ, Fintype.card_fin]
  have vol := Lifting.volumes (side S) X
  rw [nX,count_side X hX hn S] at vol
  have le : S.card ≤ X.countP (fun v => !(side S v)) := by omega
  have cutBound := expand (side S)
  rw [count_side X hX hn S, Nat.min_eq_left le] at cutBound
  rw [boundary_eq F nd rev S]
  exact cutBound
end ToSimple
-- SizeGeneric
variable (log : ℝ → ℝ)
variable (log_pos : ∀ {x : ℝ}, 1 < x → 0 < log x)
variable (log_lt_log : ∀ {x y : ℝ}, 0 < x → x < y → log x < log y)
variable (log_pow : ∀ (x : ℝ) (n : ℕ), log (x ^ n) = n * log x)
namespace SizeGirth
theorem scale (A L n : ℕ) (hA : 1 ≤ A) (hL : 2 ≤ L) (hn : A * L^2 ≤ n) :
    ∃ g : ℕ, 2 ≤ g ∧ A * L^g ≤ n ∧ n < (A * L)^(g+1) := by
  have unbounded : ∃ k : ℕ, n < A * L^k := by
    refine ⟨n, Nat.lt_of_lt_of_le Nat.lt_two_pow_self ?_⟩
    exact (Nat.pow_le_pow_left hL n).trans (Nat.le_mul_of_pos_left _ hA)
  have hAbove := Nat.find_spec unbounded
  have large : 2 < Nat.find unbounded := by
    by_contra! small
    have p := Nat.pow_le_pow_right (by omega : 0 < L) small
    exact (Nat.not_lt_of_ge ((Nat.mul_le_mul_left A p).trans hn)) hAbove
  let g := Nat.find unbounded - 1
  have eq : g+1 = Nat.find unbounded := by omega
  have below := Nat.find_min unbounded (show g < Nat.find unbounded by omega)
  refine ⟨g, by omega, Nat.le_of_not_lt below, ?_⟩
  rw [mul_pow]
  rw [← eq] at hAbove
  exact hAbove.trans_le (Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) A))
include log_pos log_lt_log log_pow in
theorem large (A L : ℕ) (hA : 1 ≤ A) (hL : 2 ≤ L) :
    ∃ n₀ : ℕ, ∃ C : ℝ, 1 ≤ n₀ ∧ 0 < C ∧
      ∀ n : ℕ, n₀ ≤ n → ∃ g : ℕ, 2 ≤ g ∧ A * L^g ≤ n ∧
        log (n : ℝ) < C * ((g+1 : ℕ) : ℝ) := by
  have pos : 1 ≤ A * L^2 :=
    (Nat.one_le_pow 2 L (by omega)).trans (Nat.le_mul_of_pos_left _ hA)
  have one : 1 < A * L := Nat.lt_of_lt_of_le hL (Nat.le_mul_of_pos_left _ hA)
  refine ⟨A * L^2, log ((A * L : ℕ) : ℝ), pos, log_pos ?_, ?_⟩
  · exact_mod_cast one
  intro n hn
  obtain ⟨g, hg, low, high⟩ := scale A L n hA hL hn
  refine ⟨g, hg, low, ?_⟩
  have np : 0 < (n : ℝ) := Nat.cast_pos.mpr (pos.trans hn)
  have upper := log_lt_log np (Nat.cast_lt.mpr high)
  rw [Nat.cast_pow, log_pow, mul_comm] at upper
  exact upper
end SizeGirth
-- Finish
namespace UniformGirth
def Raw (D : ℕ) (h : Rat) : Prop :=
  ∃ u Z A L N : ℕ, 0 < u ∧ 0 < Z ∧ 0 < A ∧ 2 ≤ L ∧
    ∀ n : ℕ, N ≤ n → ∀ g : ℕ, 2 ≤ g → A * L^g ≤ n →
      ∀ G : SimpleGraph (Fin n), (∀ v, (G.neighborSet v).ncard ≤ D) →
        Cheeger.graphExpansion (FromSimple.vertices n) (GraphWalk.Adj G.Adj) h →
          Result (FromSimple.vertices n) G.Adj g u Z
theorem weaken_expansion {n : ℕ} {G : SimpleGraph (Fin n)} {κ ε : ℝ}
    (le : κ ≤ ε) (exp : FromSimple.cheeger G ε) : FromSimple.cheeger G κ := by
  intro S pos half
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right le (Nat.cast_nonneg _)) (exp S pos half)
theorem strict_expansion {n u Z : ℕ} {H : SimpleGraph (Fin n)} {κ : ℝ}
    (pos : 0 < Z) (small : κ < (u : ℝ) / Z)
    (exp : ∀ S : Finset (Fin n), 2 * S.card ≤ n → u * S.card ≤ Z * FromSimple.bdry H S) :
    FromSimple.cheeger H κ := by
  intro S ne half
  have h : (u : ℝ) * S.card ≤ (Z : ℝ) * FromSimple.bdry H S := by
    rw [← Nat.cast_mul, ← Nat.cast_mul]
    exact Nat.cast_le.mpr (exp S half)
  apply lt_of_lt_of_le (mul_lt_mul_of_pos_right small (Nat.cast_pos.mpr ne))
  rw [div_mul_eq_mul_div, div_le_iff₀ (Nat.cast_pos.mpr pos), mul_comm _ (Z : ℝ)]
  exact h
theorem finish_log
    (can : ∀ D : ℕ, 3 ≤ D → ∀ h : Rat, 0 < h → h ≤ (D : Rat) → Raw D h)
    (log : ℝ → ℝ)
    (log_pos : ∀ {x : ℝ}, 1 < x → 0 < log x)
    (log_lt_log : ∀ {x y : ℝ}, 0 < x → x < y → log x < log y)
    (log_pow : ∀ (x : ℝ) (n : ℕ), log (x ^ n) = n * log x)
    (ε : ℝ) (hε : 0 < ε) (D : ℕ) :
    ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧
      ∀ n : ℕ, ∀ G : SimpleGraph (Fin n), (∀ v, (G.neighborSet v).ncard ≤ D) →
        FromSimple.cheeger G ε →
        ∃ H : SimpleGraph (Fin n), H ≤ G ∧ FromSimple.cheeger H κ ∧
          ∀ (v : Fin n) (w : H.Walk v v), w.IsCycle →
            log (n : ℝ) < C * (w.length : ℝ) := by
  let d := max D 3
  have hd : 3 ≤ d := le_max_right _ _
  have dp : 0 < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨h, hp, hk⟩ := exists_rat_btwn (lt_min hε dp)
  have hd' : h ≤ (d : Rat) := by
    apply (Rat.cast_le (K := ℝ)).mp
    rw [Rat.cast_natCast]
    exact ((lt_min_iff.mp hk).2).le
  obtain ⟨u,Z,A,L,N,hu,hZ,hA,hL,build⟩ := can d hd h (Rat.cast_pos.mp hp) hd'
  obtain ⟨n₀,C₀,_,hC₀,scale⟩ :=
    SizeGirth.large log log_pos log_lt_log log_pow A L hA hL
  let M := max N n₀
  let C := max C₀ (log (M : ℝ))
  have big : C₀ ≤ C := le_max_left _ _
  have hC := hC₀.trans_le big
  let r := (u : ℝ) / Z
  have hr : 0 < r := div_pos (Nat.cast_pos.mpr hu) (Nat.cast_pos.mpr hZ)
  let κ := min ε (r / 2)
  have hκ : 0 < κ := lt_min hε (div_pos hr zero_lt_two)
  refine ⟨κ,C,hκ,hC,?_⟩
  intro n G deg exp
  by_cases size : M ≤ n
  · obtain ⟨g,hg,fit,hlog⟩ := scale n ((le_max_right _ _).trans size)
    have hdg := fun v => (deg v).trans (le_max_left D 3)
    have he := FromSimple.expansion G exp (lt_min_iff.mp hk).1.le
    obtain ⟨F,nd,inside,rev,girth,bnd⟩ :=
      build n ((le_max_left _ _).trans size) g hg fit G hdg he
    obtain ⟨H,sub,hcut,hcyc⟩ := ToSimple.realize (FromSimple.vertices n) G
      FromSimple.mem_vertices (FromSimple.nodup_vertices n) F nd inside rev (g+1) u Z girth bnd
    have narrow : κ < r := lt_of_le_of_lt (min_le_right _ _) (div_lt_self hr one_lt_two)
    refine ⟨H,sub,strict_expansion hZ narrow hcut,?_⟩
    intro v w hw
    exact hlog.trans_le
      (mul_le_mul big (Nat.cast_le.mpr (hcyc v w hw)) (Nat.cast_nonneg _) hC.le)
  · refine ⟨G,le_rfl,weaken_expansion (min_le_left _ _) exp,?_⟩
    intro v w hw
    have hlog : log (n : ℝ) < log (M : ℝ) :=
      log_lt_log (Nat.cast_pos.mpr v.pos) (Nat.cast_lt.mpr (Nat.lt_of_not_ge size))
    have one : 1 ≤ (w.length : ℝ) := by
      rw [← Nat.cast_one (R := ℝ)]
      exact Nat.cast_le.mpr (Nat.le_trans (by decide : 1 ≤ 3) hw.three_le_length)
    exact hlog.trans_le ((le_max_right _ _).trans (le_mul_of_one_le_right hC.le one))
end UniformGirth
-- Final
namespace UniformGirth
theorem can (D : Nat) (hD : 3 ≤ D) (h : Rat) (hh : 0 < h) (hu : h ≤ (D:Rat)) :
    Raw D h := by
  obtain ⟨u,Z,A,L,N,h₁,h₂,h₃,h₄,build⟩ := all_graphs D hD h hh hu
  refine ⟨u,Z,A,L,N,h₁,h₂,h₃,h₄,?_⟩
  intro n hn g hg hfit G hdeg hex
  have len := FromSimple.length_vertices n
  rw [← len] at hn hfit
  exact build (Fin n) (FromSimple.vertices n) G.Adj FromSimple.mem_vertices
    (FromSimple.nodup_vertices _) (fun x y h => h.symm) (fun v => G.loopless.irrefl v)
    (FromSimple.degree G hdeg) hex hn g hg hfit
end UniformGirth

namespace UniformGirth

theorem logarithmic (ε : ℝ) (hε : 0 < ε) (D : ℕ) :
    ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧
      ∀ n : ℕ, ∀ G : SimpleGraph (Fin n), (∀ v, (G.neighborSet v).ncard ≤ D) →
        FromSimple.cheeger G ε →
        ∃ H : SimpleGraph (Fin n), H ≤ G ∧ FromSimple.cheeger H κ ∧
          ∀ (v : Fin n) (w : H.Walk v v), w.IsCycle →
            Real.log (n : ℝ) < C * (w.length : ℝ) :=
  finish_log can Real.log Real.log_pos Real.log_lt_log Real.log_pow ε hε D

end UniformGirth

-- Turn logarithmic girth into the required bound without splitting the degree range.
-- Use a radius which is a fixed integer multiple of the given cycle length.
namespace UniformDiameter
open FromSimple
variable {n D : ℕ} {H : SimpleGraph (Fin n)} {κ : ℝ}

noncomputable def disc (H : SimpleGraph (Fin n)) (v : Fin n) (r : ℕ) : Finset (Fin n) :=
  open Classical in Finset.univ.filter (fun u => H.edist v u ≤ r)

theorem in_disc {v u : Fin n} {r : ℕ} : u ∈ disc H v r ↔ H.edist v u ≤ r := by
  classical
  simp only [disc, Finset.mem_filter, Finset.mem_univ, true_and]

theorem nested (H : SimpleGraph (Fin n)) (v : Fin n) (r : ℕ) :
    disc H v r ⊆ disc H v (r+1) := by
  intro u hu
  exact in_disc.mpr ((in_disc.mp hu).trans (Nat.cast_le.mpr (Nat.le_succ r)))

-- Project each outgoing edge to the endpoint in the next shell.
-- The other endpoint identifies the edge inside its fibre.
theorem shell (deg : ∀ x, (H.neighborSet x).ncard ≤ D) (v : Fin n) (r : ℕ) :
    bdry H (disc H v r) ≤ D * (disc H v (r+1) \ disc H v r).card := by
  classical
  let s := disc H v r
  let edges := (Finset.univ : Finset (Fin n × Fin n)).filter
    (fun e => e.1 ∈ s ∧ e.2 ∉ s ∧ H.Adj e.1 e.2)
  have hb : bdry H s = edges.card := by
    rw [← Set.ncard_coe_finset]
    unfold bdry
    congr 1
    ext e
    simp [edges]
  rw [hb]
  refine Finset.card_le_mul_card_image_of_maps_to (f := Prod.snd) ?_ D ?_
  · intro e he
    obtain ⟨h₁,h₂,h₃⟩ := (Finset.mem_filter.mp he).2
    refine Finset.mem_sdiff.mpr ⟨in_disc.mpr ?_,h₂⟩
    rw [Nat.cast_add, Nat.cast_one]
    exact SimpleGraph.edist_triangle.trans
      (add_le_add (in_disc.mp h₁) (SimpleGraph.edist_eq_one_iff_adj.mpr h₃).le)
  · intro y _
    rw [← Set.ncard_coe_finset]
    apply le_trans _ (deg y)
    apply Set.ncard_le_ncard_of_injOn Prod.fst
    · intro e he
      obtain ⟨he,hy⟩ := Finset.mem_filter.mp he
      rw [← hy]
      exact (Finset.mem_filter.mp he).2.2.2.symm
    · intro a ha b hb' h
      exact Prod.ext h ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb').2.symm)

theorem majority (pos : 0 < κ) (d : 0 < D) (deg : ∀ x, (H.neighborSet x).ncard ≤ D)
    (expansion : cheeger H κ) (v : Fin n) (r : ℕ)
    (small : 2 * (disc H v r).card ≤ n) :
    (1 + κ / (D : ℝ)) ^ r ≤ ((disc H v r).card : ℝ) := by
  have center (i : ℕ) : 0 < (disc H v i).card := by
    exact Finset.card_pos.mpr ⟨v, in_disc.mpr (by simp)⟩
  induction r with
  | zero =>
    rw [pow_zero]
    exact_mod_cast center 0
  | succ r ih =>
    have sub := nested H v r
    have half : 2 * (disc H v r).card ≤ n :=
      (Nat.mul_le_mul_left 2 (Finset.card_le_card sub)).trans small
    have ban := expansion _ (center r) half
    have count := shell deg v r
    have hD : (0 : ℝ) < D := Nat.cast_pos.mpr d
    have bound : κ * ((disc H v r).card : ℝ) <
        D * ((disc H v (r+1) \ disc H v r).card : ℝ) :=
      ban.trans_le (by exact_mod_cast count)
    have inc : κ / (D : ℝ) * (disc H v r).card <
        ((disc H v (r+1) \ disc H v r).card : ℝ) := by
      rw [← mul_div_right_comm, div_lt_iff₀ hD, mul_comm _ (D : ℝ)]
      exact bound
    rw [pow_succ']
    refine (mul_le_mul_of_nonneg_left (ih half) (by positivity)).trans ?_
    rw [add_mul, one_mul, add_comm]
    have h := congrArg (fun j : ℕ => (j : ℝ)) (Finset.card_sdiff_add_card_eq_card sub)
    rw [Nat.cast_add] at h
    exact (add_le_add_left inc.le _).trans_eq h

theorem cover (pos : 0 < κ) (d : 0 < D) (deg : ∀ x, (H.neighborSet x).ncard ≤ D)
    (expansion : cheeger H κ) (r : ℕ) (big : (n : ℝ) < (1 + κ / (D : ℝ)) ^ r) :
    H.diam ≤ r+r := by
  have rich (v : Fin n) : n < 2 * (disc H v r).card := by
    by_contra! small
    have h := big.trans_le (majority pos d deg expansion v r small)
    have h' := Nat.cast_lt.mp h
    omega
  apply ENat.toNat_le_of_le_natCast
  rw [SimpleGraph.ediam_le_iff]
  intro u v
  have h : (Finset.univ : Finset (Fin n)).card < (disc H u r).card + (disc H v r).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    have := rich u
    have := rich v
    omega
  obtain ⟨x,hx⟩ := Finset.inter_nonempty_of_card_lt_card_add_card
    (Finset.subset_univ _) (Finset.subset_univ _) h
  obtain ⟨hu,hv⟩ := Finset.mem_inter.mp hx
  rw [Nat.cast_add]
  have back : H.edist x v ≤ r := by rw [SimpleGraph.edist_comm]; exact in_disc.mp hv
  exact SimpleGraph.edist_triangle.trans (add_le_add (in_disc.mp hu) back)
end UniformDiameter

theorem OMA.solution : type_of% @OMA.S_arxiv_2012_15502.main := by
  intro ε hε D
  obtain ⟨κ,C,hκ,hC,build⟩ := UniformGirth.logarithmic ε hε D
  let B := D + 1
  have d : 0 < B := Nat.succ_pos D
  let b : ℝ := 1 + κ / (B : ℝ)
  have big : 1 < b := lt_add_of_pos_right _ (div_pos hκ (Nat.cast_pos.mpr d))
  have logpos := Real.log_pos big
  obtain ⟨k,hk⟩ := exists_nat_gt (C / Real.log b)
  have margin := (div_lt_iff₀ logpos).mp hk
  refine ⟨κ,(k : ℝ) + k + 1,hκ,by positivity,?_⟩
  intro n G deg exp
  obtain ⟨H,sub,expH,girth⟩ := build n G deg exp
  refine ⟨H,sub,expH,?_⟩
  intro v w hw
  have bound (u : Fin n) : (H.neighborSet u).ncard ≤ B :=
    (Set.ncard_le_ncard (show H.neighborSet u ⊆ G.neighborSet u from fun _ hx => sub hx)).trans
      ((deg u).trans (Nat.le_succ D))
  have len : (0 : ℝ) < w.length := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 3) hw.three_le_length)
  have size : (n : ℝ) < b ^ (k * w.length) := by
    apply (Real.log_lt_log_iff (Nat.cast_pos.mpr v.pos)
      (pow_pos (lt_trans zero_lt_one big) _)).mp
    rw [Real.log_pow, Nat.cast_mul, mul_right_comm]
    exact (girth v w hw).trans (mul_lt_mul_of_pos_right margin len)
  have hd := UniformDiameter.cover hκ d bound expH _ size
  have hd' : (H.diam : ℝ) ≤ ((k : ℝ) * w.length + k * (w.length : ℝ)) := by
    exact_mod_cast hd
  rw [add_mul, add_mul, one_mul]
  exact lt_of_le_of_lt hd' (lt_add_of_pos_right _ len)
