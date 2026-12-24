import OMAStatements.S_mo_336798

/-!
A finite version of the Cameron–Goethals–Seidel argument for the initial
partition of ordered triples. All sums are over the actual vertex set.
The proof uses an integral multiple of a spectral projector. A contraction
of its third tensor power is a sum of squares.
-/

namespace OMA.R_mo_336798_R2

open OMA.S_mo_336798

section Totals

variable {V : Type}

lemma list_scale (l : List V) (a : ℤ) (f : V → ℤ) :
    (l.map fun x => a * f x).sum = a * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih, Int.mul_add]

lemma list_swap (l m : List V) (f : V → V → ℤ) :
    (l.map fun x => (m.map fun y => f x y).sum).sum =
      (m.map fun y => (l.map fun x => f x y).sum).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.sum_map_add]

lemma list_bound (l : List V) (f : V → ℤ) (hf : ∀ x, 0 ≤ f x) :
    0 ≤ (l.map f).sum ∧ ∀ x ∈ l, f x ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons y l ih =>
    rw [List.map_cons, List.sum_cons]
    refine ⟨Int.add_nonneg (hf y) ih.1, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with h | h
    · subst x
      exact Int.le_add_of_nonneg_right ih.1
    · exact Int.le_trans (ih.2 x h) (Int.le_add_of_nonneg_left (hf y))

lemma list_single [DecidableEq V] (l : List V) (a : V) (f : V → ℤ)
    (hl : l.Nodup) :
    (l.map fun x => if x = a then f x else 0).sum = if a ∈ l then f a else 0 := by
  induction l with
  | nil => simp
  | cons y l ih =>
    obtain ⟨hy, ht⟩ := List.nodup_cons.mp hl
    by_cases h : y = a
    · subst y
      simp [ih ht, hy]
    · simp [ih ht, h, Ne.symm h]

variable {n : ℕ} {S : (Fin n → ℤ) → ℤ}

lemma total_add (hs : ∀ f, S f = ((List.finRange n).map f).sum) (f g : Fin n → ℤ) :
    S (fun i => f i + g i) = S f + S g := by
  simp only [hs, List.sum_map_add]

lemma total_left (hs : ∀ f, S f = ((List.finRange n).map f).sum) (a : ℤ) (f : Fin n → ℤ) :
    S (fun i => a * f i) = a * S f := by
  rw [hs, hs, list_scale]

lemma total_right (hs : ∀ f, S f = ((List.finRange n).map f).sum) (f : Fin n → ℤ) (a : ℤ) :
    S (fun i => f i * a) = S f * a := by
  simp only [Int.mul_comm _ a, total_left hs]

lemma total_sub (hs : ∀ f, S f = ((List.finRange n).map f).sum) (f g : Fin n → ℤ) :
    S (fun i => f i - g i) = S f - S g := by
  simp only [Int.sub_eq_add_neg, ← Int.neg_one_mul (g _), total_add hs, total_left hs]
  simp

lemma total_const (hs : ∀ f, S f = ((List.finRange n).map f).sum) (a : ℤ) :
    S (fun _ => a) = (n : ℤ) * a := by
  rw [hs]
  have h (l : List (Fin n)) : (l.map fun _ => a).sum = (l.length : ℤ) * a := by
    induction l with
    | nil => simp
    | cons x l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Int.natCast_add,
        Int.natCast_one]
      grind only
  rw [h, List.length_finRange]

lemma total_swap (hs : ∀ f, S f = ((List.finRange n).map f).sum) (f : Fin n → Fin n → ℤ) :
    S (fun x => S (fun y => f x y)) = S (fun y => S (fun x => f x y)) := by
  simp only [hs]
  exact list_swap _ _ f

lemma total_single (hs : ∀ f, S f = ((List.finRange n).map f).sum)
    (a : Fin n) (f : Fin n → ℤ) :
    S (fun x => (if x = a then 1 else 0) * f x) = f a := by
  simp only [ite_mul, Int.one_mul, Int.zero_mul, hs, list_single _ a f (List.nodup_finRange n),
    if_pos (List.mem_finRange a)]

lemma total_delta (hs : ∀ f, S f = ((List.finRange n).map f).sum) (a : Fin n) :
    S (fun x => if x = a then 1 else 0) = 1 := by
  simpa using total_single hs a (fun _ => 1)

lemma total_nonneg (hs : ∀ f, S f = ((List.finRange n).map f).sum) (f : Fin n → ℤ)
    (hf : ∀ i, 0 ≤ f i) : 0 ≤ S f := by
  rw [hs]
  exact (list_bound _ f hf).1

lemma total_vanish (hs : ∀ f, S f = ((List.finRange n).map f).sum) (f : Fin n → ℤ)
    (hf : ∀ i, 0 ≤ f i) (hz : S f = 0) (i : Fin n) : f i = 0 := by
  rw [hs] at hz
  exact Int.le_antisymm (hz ▸ (list_bound _ f hf).2 i (List.mem_finRange i)) (hf i)

end Totals

section Contraction

variable {n : ℕ} {S : (Fin n → ℤ) → ℤ}
  {B : Fin n → Fin n → ℤ} {d : ℤ}

lemma int_sq (a : ℤ) : a ^ 2 = a * a := by grind only

lemma total_prod (hs : ∀ f, S f = ((List.finRange n).map f).sum) (u v : Fin n → ℤ) :
    S u * S v = S (fun x => S (fun y => u x * v y)) := by
  simp only [total_left hs, total_right hs]

lemma contract (hs : ∀ f, S f = ((List.finRange n).map f).sum)
    (hd : ∀ x y, S (fun i => B i x * B i y) = d * B x y)
    (F : Fin n → Fin n → ℤ) :
    S (fun i => S (fun x => S (fun y => F x y * (B i x * B i y)))) =
      S (fun x => S (fun y => F x y * (d * B x y))) := by
  rw [total_swap hs]
  apply congrArg S
  funext x
  rw [total_swap hs]
  simp only [total_left hs, hd]

lemma contract_third (hs : ∀ f, S f = ((List.finRange n).map f).sum)
    (hd : ∀ x y, S (fun i => B i x * B i y) = d * B x y)
    (a b : Fin n) :
    S (fun c => (S fun x => B a x * B b x * B c x) ^ 2) =
    S (fun x => S (fun y => (B a x * B b x * (B a y * B b y)) * (d * B x y))) := by
  rw [← contract hs hd (fun x y => B a x * B b x * (B a y * B b y))]
  apply congrArg S
  funext c
  rw [int_sq, total_prod hs]
  apply congrArg S
  funext x
  apply congrArg S
  funext y
  grind only

lemma contract_second (hs : ∀ f, S f = ((List.finRange n).map f).sum)
    (hd : ∀ x y, S (fun i => B i x * B i y) = d * B x y)
    (a : Fin n) :
    S (fun b => S (fun c => (S fun x => B a x * B b x * B c x) ^ 2)) =
      S (fun x => S (fun y => (d * B x y) ^ 2 * (B a x * B a y))) := by
  simp only [contract_third hs hd]
  have e := contract hs hd (fun x y => d * B x y * (B a x * B a y))
  refine Eq.trans ?_ (Eq.trans e ?_)
  · apply congrArg S
    funext b
    apply congrArg S
    funext x
    apply congrArg S
    funext y
    grind only
  · apply congrArg S
    funext x
    apply congrArg S
    funext y
    grind only

/-- Contract the third moment tensor with itself one index at a time.
The input is a scaled projector with vanishing entrywise cubic row sums. -/
lemma zero_tensor (hs : ∀ f, S f = ((List.finRange n).map f).sum)
    (hd : ∀ x y, S (fun i => B i x * B i y) = d * B x y)
    (hc : ∀ x, S (fun y => B x y ^ 3) = 0) (a b c : Fin n) :
    S (fun x => B a x * B b x * B c x) = 0 := by
  let t := fun i j l => S fun x => B i x * B j x * B l x
  have h : S (fun i => S fun j => S fun l => t i j l ^ 2) = 0 := by
    simp only [t, contract_second hs hd]
    rw [contract hs hd (fun x y => (d * B x y) ^ 2)]
    have e (x y : Fin n) : (d * B x y) ^ 2 * (d * B x y) = d ^ 3 * B x y ^ 3 := by
      grind only
    simp only [e, total_left hs, hc, Int.mul_zero, total_const hs]
  have ht (i j : Fin n) := total_nonneg hs (fun l => t i j l ^ 2) (fun _ => Int.sq_nonneg _)
  have ha := total_vanish hs _ (fun i => total_nonneg hs _ (ht i)) h a
  have hb := total_vanish hs _ (ht a) ha b
  have hsq := total_vanish hs (fun l => t a b l ^ 2) (fun _ => Int.sq_nonneg _) hb c
  rw [int_sq, Int.mul_eq_zero] at hsq
  exact hsq.elim id id

end Contraction

section Parameters

set_option maxHeartbeats 1000000 in
/-- Clear the denominators of the spectral equality. Interchanging r and s
covers either of the two diagonal Krein parameters. -/
lemma krein_cubic (n k μ r s : ℤ) (hμ : μ ≠ 0) (hp : μ = k + r * s)
    (hn : n * μ = (k - r) * (k - s))
    (hq : (s + 1) * (k + s + 2 * r * s) = (k + s) * (r + 1) ^ 2) :
    (-(n * r) - (k - r)) ^ 3 + k * (n - (k - r)) ^ 3 +
      (n - 1 - k) * (-(k - r)) ^ 3 = 0 := by
  apply Int.eq_of_mul_eq_mul_left (Int.mul_ne_zero hμ hμ)
  calc
    _ = n * ((k - r ^ 3) * (n * μ) ^ 2 -
        3 * (k - r) * (k + r ^ 2) * (n * μ) * μ + 2 * (k - r) ^ 3 * μ ^ 2) := by
      clear hq hn hp hμ
      grind only
    _ = n * (k * (k - r) ^ 2 * (r + 1) *
        ((s + 1) * (k + s + 2 * r * s) - (k + s) * (r + 1) ^ 2)) := by
      rw [hn, hp]
      clear hq hn hp hμ
      grind only
    _ = _ := by rw [hq]; simp

variable {n : ℕ} {S : (Fin n → ℤ) → ℤ}
  {A B : Fin n → Fin n → ℤ} {k μ r s : ℤ}

lemma projector_symm (ha : ∀ x y, A x y = A y x)
    (hb : ∀ x i, B x i = (n : ℤ) * A x i -
      ((n : ℤ) * r) * (if i = x then 1 else 0) - (k - r)) (x y : Fin n) :
    B x y = B y x := by
  rw [hb, hb, ha x y]
  by_cases h : x = y
  · subst y; rfl
  · simp [h, Ne.symm h]

lemma projector_sum (hs : ∀ f, S f = ((List.finRange n).map f).sum)
    (hk : ∀ x, S (A x) = k)
    (hb : ∀ x i, B x i = (n : ℤ) * A x i -
      ((n : ℤ) * r) * (if i = x then 1 else 0) - (k - r)) (x : Fin n) :
    S (B x) = 0 := by
  rw [show B x = _ from funext (hb x)]
  simp only [total_sub hs, total_left hs, hk, total_delta hs, total_const hs]
  grind only

lemma projector_mixed (hs : ∀ f, S f = ((List.finRange n).map f).sum)
    (hk : ∀ x, S (A x) = k)
    (hA : ∀ x y, S (fun i => A x i * A y i) =
      (k - μ) * (if y = x then 1 else 0) + (r + s) * A x y + μ)
    (hb : ∀ x i, B x i = (n : ℤ) * A x i -
      ((n : ℤ) * r) * (if i = x then 1 else 0) - (k - r))
    (ha : ∀ x y, A x y = A y x)
    (hp : μ = k + r * s) (hn : (n : ℤ) * μ = (k - r) * (k - s)) (x y : Fin n) :
    S (fun i => B x i * A y i) = s * B x y := by
  simp only [hb, Int.sub_mul, Int.mul_assoc, total_sub hs, total_left hs, hA,
    total_single hs, hk]
  rw [ha y x]
  grind only

lemma projector_dot (hs : ∀ f, S f = ((List.finRange n).map f).sum)
    (hb : ∀ x i, B x i = (n : ℤ) * A x i -
      ((n : ℤ) * r) * (if i = x then 1 else 0) - (k - r))
    (hy : ∀ x y, B x y = B y x)
    (hz : ∀ x, S (B x) = 0)
    (hm : ∀ x y, S (fun i => B x i * A y i) = s * B x y) (x y : Fin n) :
    S (fun i => B i x * B i y) = ((n : ℤ) * (s - r)) * B x y := by
  have e (i : Fin n) : B i x * B i y = (n : ℤ) * (B x i * A y i) -
      ((n : ℤ) * r) * ((if i = y then 1 else 0) * B x i) - (k - r) * B x i := by
    rw [hy i x, hy i y, hb y i]
    grind only
  simp only [e, total_sub hs, total_left hs, total_single hs, hm, hz]
  grind only

lemma projector_cubic (hs : ∀ f, S f = ((List.finRange n).map f).sum)
    (hk : ∀ x, S (A x) = k) (h0 : ∀ x, A x x = 0)
    (h01 : ∀ x y, A x y = 0 ∨ A x y = 1)
    (hb : ∀ x i, B x i = (n : ℤ) * A x i -
      ((n : ℤ) * r) * (if i = x then 1 else 0) - (k - r))
    (hc : (-((n : ℤ) * r) - (k - r)) ^ 3 + k * ((n : ℤ) - (k - r)) ^ 3 +
      ((n : ℤ) - 1 - k) * (-(k - r)) ^ 3 = 0) (x : Fin n) :
    S (fun y => B x y ^ 3) = 0 := by
  let u := (-((n : ℤ) * r) - (k - r)) ^ 3
  let v := ((n : ℤ) - (k - r)) ^ 3
  let w := (-(k - r)) ^ 3
  have e (y : Fin n) : B x y ^ 3 =
      (u - w) * (if y = x then 1 else 0) + (v - w) * A x y + w := by
    rw [hb]
    by_cases h : y = x
    · subst y
      simp [u, h0]
    · rcases h01 x y with ha | ha <;> simp [ha, h, w, v]
  simp only [e, total_add hs, total_left hs, total_delta hs, hk, total_const hs]
  change u + k * v + ((n : ℤ) - 1 - k) * w = 0 at hc
  grind only

end Parameters

section Profiles

open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)} {S : (Fin n → ℤ) → ℤ}
  {A B : Fin n → Fin n → ℤ} {L : Fin n → Fin n → Prop × Prop → ℤ}
  {c d e : ℤ}

lemma profile_weight (hs : ∀ f, S f = ((List.finRange n).map f).sum)
    (ha : ∀ x y, A x y = if G.Adj x y then 1 else 0)
    (hl : ∀ x y p, L x y p = if (y = x, G.Adj x y) = p then 1 else 0)
    (a : Fin n) (P : Fin n → ℤ) (p : Prop × Prop) :
    S (fun x => L a x p * P x) =
      (let u : ℤ := if (False, False) = p then 1 else 0
       let v : ℤ := if (False, True) = p then 1 else 0
       let w : ℤ := if (True, False) = p then 1 else 0
       u * S P + (v - u) * S (fun x => A a x * P x) + (w - u) * P a) := by
  let u : ℤ := if (False, False) = p then 1 else 0
  let v : ℤ := if (False, True) = p then 1 else 0
  let w : ℤ := if (True, False) = p then 1 else 0
  have hx (x : Fin n) : L a x p * P x =
      u * P x + (v - u) * (A a x * P x) + (w - u) * ((if x = a then 1 else 0) * P x) := by
    rw [hl, ha]
    by_cases h : x = a
    · subst x
      simp [u, w]
      grind only
    · by_cases g : G.Adj a x
      · simp [u, v, h, g]
        grind only
      · simp [h, g, u]
  simp only [hx, total_add hs, total_left hs, total_single hs, u, v, w]

lemma raise_weight (hs : ∀ f, S f = ((List.finRange n).map f).sum)
    (ha : ∀ x y, A x y = if G.Adj x y then 1 else 0)
    (hl : ∀ x y p, L x y p = if (y = x, G.Adj x y) = p then 1 else 0)
    (hb : ∀ x i, B x i = c * A x i - d * (if i = x then 1 else 0) - e)
    (hc : c ≠ 0) (a b : Fin n) (P Q : Fin n → ℤ) (p : Prop × Prop)
    (he : P a = Q b) (ht : S P = S Q)
    (hw : S (fun x => B a x * P x) = S (fun x => B b x * Q x)) :
    S (fun x => L a x p * P x) = S (fun x => L b x p * Q x) := by
  have h : S (fun x => A a x * P x) = S (fun x => A b x * Q x) := by
    apply Int.eq_of_mul_eq_mul_left hc
    simp only [hb, Int.sub_mul, Int.mul_assoc, total_sub hs, total_left hs, total_single hs,
      he, ht] at hw
    omega
  rw [profile_weight hs ha hl, profile_weight hs ha hl, h, he, ht]

lemma count_match {V W : Type} [DecidableEq W] (l : List V) (f : V → W) (p : W) :
    (Multiset.count p (Multiset.map f (l : Multiset V)) : ℤ) =
      (l.map fun x => if f x = p then (1 : ℤ) else 0).sum := by
  rw [Multiset.map_coe, Multiset.coe_count]
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons, List.count_cons, List.map_cons, List.sum_cons]
    by_cases h : f x = p <;> simp [h, ih, Int.add_comm]

lemma match_three (f p : Fin 3 → Prop × Prop) :
    (if f = p then (1 : ℤ) else 0) =
    (if f 0 = p 0 then 1 else 0) * ((if f 1 = p 1 then 1 else 0) *
      (if f 2 = p 2 then 1 else 0)) := by
  have h : f = p ↔ f 0 = p 0 ∧ f 1 = p 1 ∧ f 2 = p 2 := by
    rw [funext_iff]
    simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    rfl
  simp only [h]
  split_ifs <;> simp_all

lemma profile_multiset (hs : ∀ f, S f = ((List.finRange n).map f).sum)
    (hl : ∀ x y p, L x y p = if (y = x, G.Adj x y) = p then 1 else 0)
    (a b : Triple n)
    (hm : ∀ p : Fin 3 → Prop × Prop,
      S (fun x => L (a 0) x (p 0) * (L (a 1) x (p 1) * L (a 2) x (p 2))) =
      S (fun x => L (b 0) x (p 0) * (L (b 1) x (p 1) * L (b 2) x (p 2)))) :
    (Finset.univ : Finset (Fin n)).val.map (fun x i => (x = a i, G.Adj (a i) x)) =
    (Finset.univ : Finset (Fin n)).val.map (fun x i => (x = b i, G.Adj (b i) x)) := by
  apply Multiset.ext.mpr
  intro p
  apply Int.ofNat_inj.mp
  rw [Finset.val_univ_fin, count_match, count_match]
  simp only [match_three]
  simpa only [hs, hl] using hm p

/-- A single profile retains all three replacement colors jointly. -/
lemma joint_colors {a b : Triple n} (h : initialColor G a = initialColor G b)
    (hm : (Finset.univ : Finset (Fin n)).val.map (fun x i => (x = a i, G.Adj (a i) x)) =
          (Finset.univ : Finset (Fin n)).val.map (fun x i => (x = b i, G.Adj (b i) x))) :
    replacementColors G a = replacementColors G b := by
  let out := fun (t : Triple n) (p : Fin 3 → Prop × Prop) (i j k : Fin 3) =>
    if j = i then (if k = i then (True, False) else p k)
    else if k = i then p j else initialColor G t j k
  have ho (t : Triple n) : replacementColors G t = Multiset.map (out t)
      ((Finset.univ : Finset (Fin n)).val.map (fun x i => (x = t i, G.Adj (t i) x))) := by
    unfold replacementColors
    rw [Multiset.map_map]
    apply congrArg (fun f => Multiset.map f (Finset.univ : Finset (Fin n)).val)
    funext x i j k
    by_cases hj : j = i <;> by_cases hk : k = i
    · subst j; subst k
      simp [out, initialColor]
    · subst j
      simp [out, initialColor, hk, Function.update_of_ne, G.adj_comm x]
    · subst k
      simp [out, initialColor, hj, Function.update_of_ne, eq_comm (a := x)]
    · simp [out, initialColor, hj, hk, Function.update_of_ne]
  have eo : out a = out b := by
    simp only [out, h]
  rw [ho, ho, hm, eo]

lemma pair_tables {a b : Triple n} (h : initialColor G a = initialColor G b) (i j : Fin 3) :
    (a i = a j ↔ b i = b j) ∧ (G.Adj (a i) (a j) ↔ G.Adj (b i) (b j)) := by
  have eq := congrFun (congrFun h i) j
  exact ⟨Iff.of_eq (congrArg Prod.fst eq), Iff.of_eq (congrArg Prod.snd eq)⟩

/-- Moments up to order three determine the entire distribution. The
diagonal contribution is evaluated at its vertex, even for repeated indices. -/
lemma moments_stable (hs : ∀ f, S f = ((List.finRange n).map f).sum)
    (ha : ∀ x y, A x y = if G.Adj x y then 1 else 0)
    (hb : ∀ x i, B x i = c * A x i - d * (if i = x then 1 else 0) - e)
    (hc : c ≠ 0)
    (h1 : ∀ (a b : Triple n), initialColor G a = initialColor G b → ∀ i,
      S (B (a i)) = S (B (b i)))
    (h2 : ∀ (a b : Triple n), initialColor G a = initialColor G b → ∀ i j,
      S (fun x => B (a i) x * B (a j) x) = S (fun x => B (b i) x * B (b j) x))
    (h3 : ∀ (a b : Triple n), initialColor G a = initialColor G b → ∀ i j l,
      S (fun x => B (a i) x * (B (a j) x * B (a l) x)) =
      S (fun x => B (b i) x * (B (b j) x * B (b l) x))) :
    Stable3WL G := by
  intro a b hab
  let L := fun (x y : Fin n) (p : Prop × Prop) =>
    if (y = x, G.Adj x y) = p then (1 : ℤ) else 0
  have hl : ∀ x y p, L x y p = if (y = x, G.Adj x y) = p then 1 else 0 := fun _ _ _ => rfl
  have bval (i j : Fin 3) : B (a i) (a j) = B (b i) (b j) := by
    simp only [hb, ha, (pair_tables hab i j).2, (pair_tables hab j i).1]
  apply joint_colors hab
  apply profile_multiset hs hl
  intro p
  let U := fun i x => L (a i) x (p i)
  let V := fun i x => L (b i) x (p i)
  have lval (i j : Fin 3) : U i (a j) = V i (b j) := by
    simp only [U, V, hl, (pair_tables hab i j).2, (pair_tables hab j i).1]
  have liftW (i : Fin 3) (P Q : Fin n → ℤ) (he : P (a i) = Q (b i)) (ht : S P = S Q)
      (hw : S (fun x => B (a i) x * P x) = S (fun x => B (b i) x * Q x)) :
      S (fun x => U i x * P x) = S (fun x => V i x * Q x) :=
    raise_weight hs ha hl hb hc _ _ _ _ (p i) he ht hw
  have one (i : Fin 3) : S (U i) = S (V i) := by
    simpa only [Int.mul_one] using liftW i (fun _ => 1) (fun _ => 1) rfl rfl
      (by simpa only [Int.mul_one] using h1 a b hab i)
  have two (i j : Fin 3) :
      S (fun x => B (a i) x * U j x) = S (fun x => B (b i) x * V j x) := by
    simpa only [Int.mul_comm _ (U j _), Int.mul_comm _ (V j _)] using
      liftW j (B (a i)) (B (b i)) (bval i j) (h1 a b hab i) (h2 a b hab j i)
  have pair (i j : Fin 3) : S (fun x => U i x * U j x) = S (fun x => V i x * V j x) :=
    liftW i _ _ (lval j i) (one j) (two i j)
  have three (i j l : Fin 3) :
      S (fun x => B (a i) x * (B (a j) x * U l x)) =
      S (fun x => B (b i) x * (B (b j) x * V l x)) := by
    have eq := liftW l (fun x => B (a i) x * B (a j) x)
      (fun x => B (b i) x * B (b j) x) (by rw [bval i l, bval j l])
      (h2 a b hab i j) (h3 a b hab l i j)
    simpa only [← Int.mul_assoc, Int.mul_comm _ (U l _), Int.mul_comm _ (V l _)] using eq
  have mixed (i j l : Fin 3) :
      S (fun x => B (a i) x * (U j x * U l x)) =
      S (fun x => B (b i) x * (V j x * V l x)) := by
    have eq := liftW j (fun x => B (a i) x * U l x) (fun x => B (b i) x * V l x)
      (by rw [bval i j, lval l j]) (two i l) (three j i l)
    simpa only [Int.mul_left_comm (U j _), Int.mul_left_comm (V j _)] using eq
  exact liftW 0 (fun x => U 1 x * U 2 x) (fun x => V 1 x * V 2 x)
    (by rw [lval 1 0, lval 2 0]) (pair 1 2) (mixed 0 1 2)

end Profiles

section Arithmetic

/-- Rational roots of a monic quadratic are integral. Descending on the
denominator avoids introducing any field or polynomial library. -/
lemma monic_ratio (t m : ℤ) (N : ℕ) (x y : ℤ) (hy : y ≠ 0)
    (hn : y.natAbs ≤ N) (hp : x * x = t * x * y + m * y * y) :
    ∃ r : ℤ, x = y * r := by
  induction N using Nat.strongRecOn generalizing x y with
  | ind N ih =>
    let q := x / y
    let b := x % y
    have he : b + y * q = x := Int.emod_add_mul_ediv _ _
    by_cases hb : b = 0
    · exact ⟨q, by rw [hb, Int.zero_add] at he; exact he.symm⟩
    have hlt : b.natAbs < N := by
      have h0 : 0 ≤ b := Int.emod_nonneg _ hy
      have h1 : b < (y.natAbs : ℤ) := Int.emod_lt _ hy
      omega
    let a := t * x + m * y - x * q
    have cross : a * y = b * x := by
      dsimp only [a]
      grind only
    have hnew : a * a = t * a * b + m * b * b := by
      apply Int.eq_of_mul_eq_mul_right (Int.mul_ne_zero hy hy)
      calc
        _ = (a * y) * (a * y) := by grind only
        _ = b * b * (x * x) := by rw [cross]; grind only
        _ = t * (b * x) * (b * y) + m * b * b * (y * y) := by rw [hp]; grind only
        _ = _ := by rw [← cross]; grind only
    obtain ⟨r, hr⟩ := ih b.natAbs hlt a b hb (Nat.le_refl _) hnew
    refine ⟨r, Int.eq_of_mul_eq_mul_left hb ?_⟩
    rw [← cross, hr]
    grind only

/-- The exceptional simultaneous zero forces valency two. -/
lemma both_zero (k l μ : ℤ) (hm : 0 < μ) (hk : μ < k)
    (hu : l ^ 2 - l * k - μ ^ 2 + 2 * μ * k - μ - k ^ 2 + k = 0)
    (hv : -l * k - l + μ * k - 2 * μ = 0) : k = 2 := by
  have eq : (k + 1) * (μ - l) = 3 * μ := by grind only
  have h : 0 < k + 1 := by omega
  have hlo : 1 ≤ μ - l := by
    by_contra hbad
    have hle := Int.mul_le_mul_of_nonneg_left (show μ - l ≤ 0 by omega) (Int.le_of_lt h)
    rw [eq, Int.mul_zero] at hle
    omega
  have hhi : μ - l ≤ 2 := by
    by_contra hbad
    have hle := Int.mul_le_mul_of_nonneg_left (show 3 ≤ μ - l by omega) (Int.le_of_lt h)
    rw [eq] at hle
    omega
  rcases (show μ - l = 1 ∨ μ - l = 2 by omega) with e | e
  · rw [e, Int.mul_one] at eq
    have el : l = μ - 1 := by omega
    have ek : k = 3 * μ - 1 := by omega
    have hz : (μ - 1) * (3 * μ - 1) = 0 := by
      rw [el, ek] at hu
      grind only
    rcases Int.mul_eq_zero.mp hz with h0 | h0 <;> omega
  · rw [e] at eq
    have el : l = μ - 2 := by omega
    have ek : 2 * k = 3 * μ - 2 := by omega
    have hz : μ * (μ - 2) = 0 := by
      rw [el] at hu
      grind only
    rcases Int.mul_eq_zero.mp hz with h0 | h0 <;> omega

lemma cancel_quadratic (v r k l μ : ℤ) (hv : v ≠ 0)
    (hp : v * r * (v * r) = (l - μ) * (v * r) * v + (k - μ) * v * v) :
    μ = k + r * (l - μ - r) := by
  apply Int.eq_of_mul_eq_mul_left (Int.mul_ne_zero hv hv)
  grind only

/-- Reduce the two conjugate Krein expressions modulo the restricted
eigenvalue equation. Their product is an integer in the SRG parameters. -/
lemma krein_roots (k l μ : ℤ) (hm : 0 < μ) (hk : μ < k)
    (hq : let u := l ^ 2 - l * k - μ ^ 2 + 2 * μ * k - μ - k ^ 2 + k
          let v := -l * k - l + μ * k - 2 * μ
          u ^ 2 + (l - μ) * u * v + (μ - k) * v ^ 2 = 0) :
    k = 2 ∨ ∃ r s : ℤ, l - μ = r + s ∧ μ = k + r * s ∧
      (s + 1) * (k + s + 2 * r * s) = (k + s) * (r + 1) ^ 2 := by
  let u := l ^ 2 - l * k - μ ^ 2 + 2 * μ * k - μ - k ^ 2 + k
  let v := -l * k - l + μ * k - 2 * μ
  change u ^ 2 + (l - μ) * u * v + (μ - k) * v ^ 2 = 0 at hq
  by_cases hv : v = 0
  · left
    have hu : u * u = 0 := by rw [hv] at hq; grind only
    exact both_zero k l μ hm hk ((Int.mul_eq_zero.mp hu).elim id id) hv
  right
  have hp : (-u) * (-u) = (l - μ) * (-u) * v + (k - μ) * v * v := by grind only
  obtain ⟨r, hr⟩ := monic_ratio (l - μ) (k - μ) v.natAbs (-u) v hv (Nat.le_refl _) hp
  let s := l - μ - r
  have es : l - μ = r + s := by dsimp [s]; omega
  have ep : μ = k + r * s := by
    rw [hr] at hp
    exact cancel_quadratic v r k l μ hv hp
  refine ⟨r, s, es, ep, ?_⟩
  have e : l = k + r * s + r + s := by omega
  dsimp only [u, v] at hr
  rw [e, ep] at hr
  clear hq hp hv hm hk
  grind only

end Arithmetic

section Stability

open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)} {S : (Fin n → ℤ) → ℤ}
  {A : Fin n → Fin n → ℤ} {k l μ : ℤ}

lemma entry_symm (ha : ∀ x y, A x y = if G.Adj x y then 1 else 0) (x y : Fin n) :
    A x y = A y x := by
  simp only [ha, G.adj_comm x y]

lemma entry_binary (ha : ∀ x y, A x y = if G.Adj x y then 1 else 0) (x y : Fin n) :
    A x y = 0 ∨ A x y = 1 := by
  rw [ha]
  split <;> simp

lemma low_degree (hs : ∀ f, S f = ((List.finRange n).map f).sum)
    (ha : ∀ x y, A x y = if G.Adj x y then 1 else 0) (hk : ∀ x, S (A x) = 2)
    (x y z : Fin n) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    S (fun i => A x i * (A y i * A z i)) = 0 := by
  have hzero (i : Fin n) : A x i * (A y i * A z i) = 0 := by
    rcases entry_binary ha x i with h | hx
    · rw [h, Int.zero_mul]
    rcases entry_binary ha y i with h | hy
    · rw [h, Int.zero_mul, Int.mul_zero]
    rcases entry_binary ha z i with h | hz
    · rw [h, Int.mul_zero, Int.mul_zero]
    have h := total_nonneg hs (fun j => A i j -
        ((if j = x then 1 else 0) + (if j = y then 1 else 0) + (if j = z then 1 else 0))) (by
      intro j
      rw [entry_symm ha i j]
      by_cases ex : j = x
      · subst j; simp [hx, hxy, hxz]
      by_cases ey : j = y
      · subst j; simp [hy, ex, hyz]
      by_cases ez : j = z
      · subst j; simp [hz, ex, ey]
      rcases entry_binary ha j i with h | h <;> simp [h, ex, ey, ez])
    simp only [total_sub hs, total_add hs, total_delta hs, hk] at h
    omega
  simp only [hzero, total_const hs, Int.mul_zero]

lemma valency_two_stable (hs : ∀ f, S f = ((List.finRange n).map f).sum)
    (ha : ∀ x y, A x y = if G.Adj x y then 1 else 0) (hk : ∀ x, S (A x) = 2)
    (h2 : ∀ (a b : Triple n), initialColor G a = initialColor G b → ∀ i j,
      S (fun x => A (a i) x * A (a j) x) = S (fun x => A (b i) x * A (b j) x)) :
    Stable3WL G := by
  apply moments_stable (B := A) (c := 1) (d := 0) (e := 0) hs ha
    (by intro x y; simp) (by omega) (by intros; rw [hk, hk]) h2
  intro a b h i j m
  have idm (u v : Fin n) (x : Fin n) : A u x * (A u x * A v x) = A u x * A v x := by
    rcases entry_binary ha u x with e | e <;> simp [e]
  have idr (u v : Fin n) (x : Fin n) : A u x * (A v x * A u x) = A u x * A v x := by
    rcases entry_binary ha u x with e | e <;> simp [e]
  have ids (u : Fin n) (x : Fin n) : A u x * A u x = A u x := by
    rcases entry_binary ha u x with e | e <;> simp [e]
  by_cases e : a i = a j
  · simp only [e, (pair_tables h i j).1.mp e, idm]
    exact h2 a b h j m
  by_cases f : a i = a m
  · simp only [f, (pair_tables h i m).1.mp f, idr]
    exact h2 a b h m j
  by_cases g : a j = a m
  · simp only [g, (pair_tables h j m).1.mp g, ids]
    exact h2 a b h i m
  rw [low_degree hs ha hk _ _ _ e f g, low_degree hs ha hk _ _ _
    (mt (pair_tables h i j).1.mpr e) (mt (pair_tables h i m).1.mpr f)
    (mt (pair_tables h j m).1.mpr g)]

lemma parameter_identity (hs : ∀ f, S f = ((List.finRange n).map f).sum)
    (ha : ∀ x y, A x y = if G.Adj x y then 1 else 0) (hk : ∀ x, S (A x) = k)
    (hA : ∀ x y, S (fun i => A x i * A y i) =
      (k - μ) * (if y = x then 1 else 0) + (l - μ) * A x y + μ)
    (r s : ℤ) (hl : l - μ = r + s) (hp : μ = k + r * s) (x : Fin n) :
    (n : ℤ) * μ = (k - r) * (k - s) := by
  have h := total_swap hs (fun y i => A x i * A y i)
  have hc (i : Fin n) : S (fun y => A y i) = k := by
    simp only [entry_symm ha _ i, hk]
  simp only [hA, total_add hs, total_const hs, total_left hs, hc, total_right hs,
    hk, total_delta hs] at h
  grind only

lemma spectral_stable (hs : ∀ f, S f = ((List.finRange n).map f).sum)
    (ha : ∀ x y, A x y = if G.Adj x y then 1 else 0) (hk : ∀ x, S (A x) = k)
    (hA : ∀ x y, S (fun i => A x i * A y i) =
      (k - μ) * (if y = x then 1 else 0) + (l - μ) * A x y + μ)
    (hn : 0 < n) (hm : μ ≠ 0) (r s : ℤ) (hl : l - μ = r + s)
    (hp : μ = k + r * s) (hq : (s + 1) * (k + s + 2 * r * s) = (k + s) * (r + 1) ^ 2) :
    Stable3WL G := by
  let B := fun x i => (n : ℤ) * A x i - ((n : ℤ) * r) * (if i = x then 1 else 0) - (k - r)
  have hb : ∀ x i, B x i = (n : ℤ) * A x i -
      ((n : ℤ) * r) * (if i = x then 1 else 0) - (k - r) := fun _ _ => rfl
  have h0 (x : Fin n) : A x x = 0 := by simp [ha]
  have nu := parameter_identity hs ha hk hA r s hl hp ⟨0, hn⟩
  have hy := projector_symm (entry_symm ha) hb
  have hz := projector_sum hs hk hb
  have hmixed := projector_mixed hs hk (by simpa only [hl] using hA) hb
    (entry_symm ha) hp nu
  have hd := projector_dot hs hb hy hz hmixed
  have cube := projector_cubic hs hk h0 (entry_binary ha) hb (krein_cubic n k μ r s hm hp nu hq)
  have ht := zero_tensor hs hd cube
  apply moments_stable hs ha hb (by omega)
  · intro a b _ i
    rw [hz, hz]
  · intro a b h i j
    have hd' (x y : Fin n) : S (fun i => B x i * B y i) = ((n : ℤ) * (s - r)) * B x y := by
      refine Eq.trans ?_ (hd x y)
      apply congrArg S
      funext i
      rw [hy i x, hy i y]
    rw [hd', hd']
    simp only [hb, ha, (pair_tables h i j).2, (pair_tables h j i).1]
  · intro a b _ i j m
    simp only [← Int.mul_assoc, ht]

lemma count_total (hs : ∀ f, S f = ((List.finRange n).map f).sum)
    (P : Fin n → Prop) [DecidablePred P] :
    S (fun i => if P i then 1 else 0) =
      ((Finset.univ : Finset (Fin n)).val.countP P : ℤ) := by
  rw [hs, Finset.val_univ_fin]
  generalize List.finRange n = l
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons, List.sum_cons, ← Multiset.cons_coe, Multiset.countP_cons, ih]
    by_cases h : P x <;> simp [h, Int.add_comm]

lemma matrix_entry (hs : ∀ f, S f = ((List.finRange n).map f).sum)
    (ha : ∀ x y, A x y = if G.Adj x y then 1 else 0)
    (hk : ∀ x, S (A x) = k)
    (hcn : ∀ x y, x ≠ y →
      ((Finset.univ : Finset (Fin n)).val.countP (fun i => G.Adj x i ∧ G.Adj y i) : ℤ) =
      if G.Adj x y then l else μ) (x y : Fin n) :
    S (fun i => A x i * A y i) =
      (k - μ) * (if y = x then 1 else 0) + (l - μ) * A x y + μ := by
  by_cases h : x = y
  · subst y
    have he (i : Fin n) : A x i * A x i = A x i := by
      rcases entry_binary ha x i with h0 | h0 <;> simp [h0]
    simp only [he, hk]
    simp [ha]
  · have he (i : Fin n) : A x i * A y i = if G.Adj x i ∧ G.Adj y i then 1 else 0 := by
      by_cases g : G.Adj x i <;> simp [ha, g]
    simp only [he, if_neg (Ne.symm h)]
    rw [count_total hs, hcn x y h, ha x y]
    by_cases g : G.Adj x y <;> simp [g]

/-- Cameron–Goethals–Seidel, in a form involving only vertex degrees,
pair intersections and a polynomial in the parameters. The polynomial
is the product of the two conjugate Krein equality tests. -/
theorem KreinZeroSRG (G : SimpleGraph (Fin n)) (k l μ : ℤ)
    (hn : 0 < n) (hm : 0 < μ) (hk : μ < k)
    (hdeg : ∀ x, ((Finset.univ : Finset (Fin n)).val.countP (G.Adj x) : ℤ) = k)
    (hcn : ∀ x y, x ≠ y →
      ((Finset.univ : Finset (Fin n)).val.countP (fun i => G.Adj x i ∧ G.Adj y i) : ℤ) =
      if G.Adj x y then l else μ)
    (hq : let u := l ^ 2 - l * k - μ ^ 2 + 2 * μ * k - μ - k ^ 2 + k
          let v := -l * k - l + μ * k - 2 * μ
          u ^ 2 + (l - μ) * u * v + (μ - k) * v ^ 2 = 0) :
    Stable3WL G := by
  let S := fun f : Fin n → ℤ => ((List.finRange n).map f).sum
  have hs : ∀ f, S f = ((List.finRange n).map f).sum := fun _ => rfl
  let A := fun x y => if G.Adj x y then (1 : ℤ) else 0
  have ha : ∀ x y, A x y = if G.Adj x y then 1 else 0 := fun _ _ => rfl
  have hd (x : Fin n) : S (A x) = k := (count_total hs (G.Adj x)).trans (hdeg x)
  have hA := matrix_entry hs ha hd hcn
  rcases krein_roots k l μ hm hk hq with h | ⟨r, s, hl, hp, he⟩
  · subst k
    apply valency_two_stable hs ha hd
    intro a b hab i j
    rw [hA, hA]
    simp only [ha, (pair_tables hab i j).2, (pair_tables hab j i).1]
  · exact spectral_stable hs ha hd hA hn (Int.ne_of_gt hm) r s hl hp he

/-- The spectral equality itself also suffices, with either ordering of
the two restricted eigenvalues. -/
theorem of_krein_equality (G : SimpleGraph (Fin n)) (k l μ r s : ℤ)
    (hn : 0 < n) (hm : μ ≠ 0)
    (hdeg : ∀ x, ((Finset.univ : Finset (Fin n)).val.countP (G.Adj x) : ℤ) = k)
    (hcn : ∀ x y, x ≠ y →
      ((Finset.univ : Finset (Fin n)).val.countP (fun i => G.Adj x i ∧ G.Adj y i) : ℤ) =
      if G.Adj x y then l else μ)
    (hl : l - μ = r + s) (hp : μ = k + r * s)
    (hq : (s + 1) * (k + s + 2 * r * s) = (k + s) * (r + 1) ^ 2) :
    Stable3WL G := by
  let S := fun f : Fin n → ℤ => ((List.finRange n).map f).sum
  have hs : ∀ f, S f = ((List.finRange n).map f).sum := fun _ => rfl
  let A := fun x y => if G.Adj x y then (1 : ℤ) else 0
  have ha : ∀ x y, A x y = if G.Adj x y then 1 else 0 := fun _ _ => rfl
  have hd (x : Fin n) : S (A x) = k := (count_total hs (G.Adj x)).trans (hdeg x)
  exact spectral_stable hs ha hd (matrix_entry hs ha hd hcn) hn hm r s hl hp hq

end Stability

section OtherCriteria

open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)}

lemma replacement_moment (t : Triple n) (i j k : Fin 3) :
    (Finset.univ : Finset (Fin n)).val.countP
        (fun x => G.Adj (t i) x ∧ G.Adj (t j) x ∧ G.Adj (t k) x) =
    (replacementColors G t).countP (fun F =>
      (F (if i = 0 then 1 else 0) i (if i = 0 then 1 else 0)).2 ∧
      (F (if j = 0 then 1 else 0) j (if j = 0 then 1 else 0)).2 ∧
      (F (if k = 0 then 1 else 0) k (if k = 0 then 1 else 0)).2) := by
  unfold replacementColors
  rw [Multiset.countP_map, ← Multiset.countP_eq_card_filter]
  apply Multiset.countP_congr rfl
  intro x _
  have h (u : Fin 3) : u ≠ (if u = 0 then 1 else 0) := by
    split <;> omega
  simp only [initialColor, Function.update_self, Function.update_of_ne (h _)]

/-- Exact equivalence for all graphs, with no regularity assumed.
Repeated indices recover both the degree and the pair moments. -/
theorem stable_iff_counts (G : SimpleGraph (Fin n)) :
    Stable3WL G ↔
      ∀ a b : Triple n, initialColor G a = initialColor G b → ∀ i j k : Fin 3,
        (Finset.univ : Finset (Fin n)).val.countP
          (fun x => G.Adj (a i) x ∧ G.Adj (a j) x ∧ G.Adj (a k) x) =
        (Finset.univ : Finset (Fin n)).val.countP
          (fun x => G.Adj (b i) x ∧ G.Adj (b j) x ∧ G.Adj (b k) x) := by
  constructor
  · intro h a b hab i j k
    rw [replacement_moment, replacement_moment, h a b hab]
  intro h
  let S := fun f : Fin n → ℤ => ((List.finRange n).map f).sum
  have hs : ∀ f, S f = ((List.finRange n).map f).sum := fun _ => rfl
  let A := fun x y => if G.Adj x y then (1 : ℤ) else 0
  have ha : ∀ x y, A x y = if G.Adj x y then 1 else 0 := fun _ _ => rfl
  have e (u v w x : Fin n) : A u x * (A v x * A w x) =
      if G.Adj u x ∧ G.Adj v x ∧ G.Adj w x then 1 else 0 := by
    by_cases p : G.Adj u x <;> by_cases q : G.Adj v x <;> simp [A, p, q]
  have h3 (a b : Triple n) (hab : initialColor G a = initialColor G b) (i j k : Fin 3) :
      S (fun x => A (a i) x * (A (a j) x * A (a k) x)) =
      S (fun x => A (b i) x * (A (b j) x * A (b k) x)) := by
    simp only [e]
    rw [count_total hs, count_total hs, h a b hab i j k]
  have sq (u x : Fin n) : A u x * A u x = A u x := by
    rcases entry_binary ha u x with t | t <;> simp [t]
  apply moments_stable (B := A) (c := 1) (d := 0) (e := 0) hs ha
    (by intro x y; simp) (by omega) _ _ h3
  · intro a b hab i
    simpa only [sq] using h3 a b hab i i i
  · intro a b hab i j
    simpa only [sq] using h3 a b hab i j j

/-- A signed Hadamard spin identity is an alternative certificate of
stability. The same proof handles either sign of the row sum. -/
theorem stable_of_spin (G : SimpleGraph (Fin n)) (H : Fin n → Fin n → ℤ) (s : ℤ)
    (hh : ∀ i j, H i j = if G.Adj i j then -1 else 1)
    (ho : ∀ i j, i ≠ j → ((List.finRange n).map (fun x => H i x * H j x)).sum = 0)
    (ht : ∀ i j k, ((List.finRange n).map (fun x => H i x * (H j x * H k x))).sum =
      s * H i j * H i k * H j k) : Stable3WL G := by
  let S := fun f : Fin n → ℤ => ((List.finRange n).map f).sum
  have hs : ∀ f, S f = ((List.finRange n).map f).sum := fun _ => rfl
  let A := fun x y => if G.Adj x y then (1 : ℤ) else 0
  have ha : ∀ x y, A x y = if G.Adj x y then 1 else 0 := fun _ _ => rfl
  have hb (i x : Fin n) : H i x = -2 * A i x - 0 * (if x = i then 1 else 0) - -1 := by
    by_cases h : G.Adj i x <;> simp [A, h, hh]
  have sq (i x : Fin n) : H i x * H i x = 1 := by
    by_cases h : G.Adj i x <;> simp [hh, h]
  have row (i : Fin n) : S (H i) = s := by
    rw [hs]
    have h := ht i i i
    simp only [sq, Int.mul_one] at h
    have hdiag : H i i = 1 := by simp [hh]
    simpa only [hdiag, Int.mul_one] using h
  apply moments_stable hs ha hb (by omega)
  · intro a b _ i
    rw [row, row]
  · intro a b h i j
    by_cases e : a i = a j
    · simp only [e, (pair_tables h i j).1.mp e, sq]
    · rw [hs, hs, ho _ _ e, ho _ _ (mt (pair_tables h i j).1.mpr e)]
  · intro a b h i j l
    rw [hs, hs, ht, ht]
    simp only [hh, (pair_tables h i j).2, (pair_tables h i l).2, (pair_tables h j l).2]

/-- Extremal quadrangle parameters alone suffice, without lines as input. -/
theorem quadrangle_parameters (G : SimpleGraph (Fin n)) (q : ℤ) (hn : 0 < n)
    (hdeg : ∀ x, ((Finset.univ : Finset (Fin n)).val.countP (G.Adj x) : ℤ) =
        q * (q ^ 2 + 1))
    (hcn : ∀ x y, x ≠ y →
      ((Finset.univ : Finset (Fin n)).val.countP (fun i => G.Adj x i ∧ G.Adj y i) : ℤ) =
      if G.Adj x y then q - 1 else q ^ 2 + 1) :
    Stable3WL G := by
  apply of_krein_equality G _ _ _ (q - 1) (-(q ^ 2 + 1)) hn _ hdeg hcn
  all_goals first | (have h := Int.sq_nonneg q; omega) | grind only

end OtherCriteria

section FourRows

open scoped Classical

variable {n : ℕ} {S : (Fin n → ℤ) → ℤ} {H : Fin n → Fin n → ℤ} {s : ℤ}

lemma sign_resolution (hs : ∀ f, S f = ((List.finRange n).map f).sum)
    (hy : ∀ x y, H x y = H y x) (sq : ∀ x y, H x y * H x y = 1)
    (ho : ∀ i j, i ≠ j → S (fun x => H i x * H j x) = 0)
    (i : Fin n) (f : Fin n → ℤ) :
    S (fun j => H j i * S (fun x => H j x * f x)) = (n : ℤ) * f i := by
  have orth (x : Fin n) : S (fun j => H j i * H j x) =
      (n : ℤ) * (if x = i then 1 else 0) := by
    by_cases h : x = i
    · subst x
      simp only [sq, total_const hs, if_true]
    · rw [if_neg h, Int.mul_zero]
      refine Eq.trans ?_ (ho i x (Ne.symm h))
      apply congrArg S
      funext j
      rw [hy j i, hy j x]
  have h (j : Fin n) : H j i * S (fun x => H j x * f x) =
      S (fun x => (H j i * H j x) * f x) := by
    rw [← total_left hs]
    simp only [Int.mul_assoc]
  simp only [h]
  rw [total_swap hs]
  have hx (x : Fin n) : S (fun j => H j i * H j x * f x) =
      (n : ℤ) * ((if x = i then 1 else 0) * f x) := by
    rw [total_right hs, orth, Int.mul_assoc]
  simp only [hx, total_left hs, total_single hs]

/-- A product of two rows is an eigenvector precisely when it has the
right sign on every row-product component. This is the forward test. -/
lemma spin_via_four (hs : ∀ f, S f = ((List.finRange n).map f).sum)
    (hy : ∀ x y, H x y = H y x) (sq : ∀ x y, H x y * H x y = 1)
    (ho : ∀ i j, i ≠ j → S (fun x => H i x * H j x) = 0)
    (hd : ∀ i, H i i = 1) (hr : ∀ i, S (H i) = s) (hn : s * s = (n : ℤ)) (hp : s ≠ 0)
    (hc : ∀ a b i j, H a b ≠ H i j →
      S (fun x => H a x * H b x * (H i x * H j x)) = 0)
    (u i j : Fin n) :
    S (fun x => H u x * (H i x * H j x)) = s * H u i * H u j * H i j := by
  let f := fun x => H u x * (H i x * H j x)
  let c := fun b => S (fun x => H u x * H b x * (H i x * H j x))
  have hsum : S c = s * S f := by
    dsimp only [c]
    rw [total_swap hs, ← total_left hs]
    apply congrArg S
    funext x
    have h : S (fun b => H b x) = s := by
      refine Eq.trans ?_ (hr x)
      apply congrArg S
      funext b
      exact hy b x
    rw [total_right hs, total_left hs, h]
    dsimp only [f]
    grind only
  have ec (b : Fin n) : c b = H i j * (H b u * S (fun x => H b x * f x)) := by
    have e : S (fun x => H b x * f x) = c b := by
      apply congrArg S
      funext x
      dsimp only [f]
      grind only
    rw [e]
    by_cases h : H u b = H i j
    · rw [hy b u, h, ← Int.mul_assoc, sq, Int.one_mul]
    · have q : c b = 0 := hc u b i j h
      simp [q]
  have hh : S c = H i j * ((n : ℤ) * f u) := by
    have a := funext ec
    rw [a, total_left hs, sign_resolution hs hy sq ho]
  have hu := hd u
  apply Int.eq_of_mul_eq_mul_left hp
  change s * S f = _
  rw [← hsum, hh, ← hn]
  dsimp only [f]
  rw [hu, hy i u, hy j u]
  grind only

lemma sign_symmetric_sum (hs : ∀ f, S f = ((List.finRange n).map f).sum)
    (hy : ∀ x y, H x y = H y x) (f g : Fin n → ℤ) :
    S (fun x => S (fun y => H x y * f y) * g x) =
    S (fun y => f y * S (fun x => H y x * g x)) := by
  have left (x : Fin n) : S (fun y => H x y * f y) * g x =
      S (fun y => H x y * f y * g x) := (total_right hs _ _).symm
  simp only [left]
  rw [total_swap hs]
  apply congrArg S
  funext y
  rw [← total_left hs]
  apply congrArg S
  funext x
  rw [hy x y]
  grind only

lemma four_via_spin (hs : ∀ f, S f = ((List.finRange n).map f).sum)
    (hy : ∀ x y, H x y = H y x) (hp : s ≠ 0)
    (ht : ∀ i j k, S (fun x => H i x * (H j x * H k x)) = s * H i j * H i k * H j k)
    (a b i j : Fin n) (hne : H a b ≠ H i j) :
    S (fun x => H a x * H b x * (H i x * H j x)) = 0 := by
  have ev (u v x : Fin n) :
      S (fun y => H x y * (H u y * H v y)) = s * H u v * (H u x * H v x) := by
    rw [ht, hy x u, hy x v]
    grind only
  have h := sign_symmetric_sum hs hy (fun x => H a x * H b x) (fun x => H i x * H j x)
  have e (x : Fin n) : H a x * H b x * (s * H i j * (H i x * H j x)) =
      s * H i j * (H a x * H b x * (H i x * H j x)) := by grind only
  simp only [ev, e] at h
  have hl : (H a b - H i j) * S (fun x => H a x * H b x * (H i x * H j x)) = 0 := by
    apply Int.eq_of_mul_eq_mul_left hp
    have hw : s * H a b * S (fun x => H a x * H b x * (H i x * H j x)) =
        s * H i j * S (fun x => H a x * H b x * (H i x * H j x)) := by
      simpa only [Int.mul_assoc, total_left hs] using h
    grind only
  exact (Int.mul_eq_zero.mp hl).resolve_left (by omega)

theorem stable_of_four_rows (G : SimpleGraph (Fin n)) (H : Fin n → Fin n → ℤ) (s : ℤ)
    (hh : ∀ i j, H i j = if G.Adj i j then -1 else 1)
    (ho : ∀ i j, i ≠ j → ((List.finRange n).map (fun x => H i x * H j x)).sum = 0)
    (hr : ∀ i, ((List.finRange n).map (H i)).sum = s)
    (hn : s * s = (n : ℤ)) (hp : s ≠ 0)
    (hc : ∀ a b i j, H a b ≠ H i j →
      ((List.finRange n).map (fun x => H a x * H b x * (H i x * H j x))).sum = 0) :
    Stable3WL G := by
  let S := fun f : Fin n → ℤ => ((List.finRange n).map f).sum
  have hs : ∀ f, S f = ((List.finRange n).map f).sum := fun _ => rfl
  have hy (i j : Fin n) : H i j = H j i := by simp only [hh, G.adj_comm i j]
  have sq (i j : Fin n) : H i j * H i j = 1 := by by_cases e : G.Adj i j <;> simp [hh, e]
  exact stable_of_spin G H s hh ho (spin_via_four hs hy sq ho (by intro i; simp [hh]) hr hn hp hc)

/-- An isolated nonconstant row-product direction forces a symmetry.
Here the condition is given in its signed row-translation form. -/
theorem symmetry_of_row_translation (G : SimpleGraph (Fin n)) (H : Fin n → Fin n → ℤ)
    (hh : ∀ i j, H i j = if G.Adj i j then -1 else 1)
    (ho : ∀ i j, i ≠ j → ((List.finRange n).map (fun x => H i x * H j x)).sum = 0)
    (hc : ∀ a b i j, H a b ≠ H i j →
      ((List.finRange n).map (fun x => H a x * H b x * (H i x * H j x))).sum = 0)
    (r t : Fin n) (h : r ≠ t)
    (hker : ∀ i, ∃ j, ∃ d : ℤ, d * d = 1 ∧
      ∀ x, H i x * H j x = d * (H r x * H t x)) :
    ∃ f : G ≃g G, ∀ i, f i ≠ i := by
  let S := fun f : Fin n → ℤ => ((List.finRange n).map f).sum
  have hs : ∀ f, S f = ((List.finRange n).map f).sum := fun _ => rfl
  let σ := fun i => Classical.choose (hker i)
  let d := fun i => Classical.choose (Classical.choose_spec (hker i))
  have hσ (i : Fin n) : d i * d i = 1 ∧
      ∀ x, H i x * H (σ i) x = d i * (H r x * H t x) :=
    Classical.choose_spec (Classical.choose_spec (hker i))
  have sq (i j : Fin n) : H i j * H i j = 1 := by
    by_cases e : G.Adj i j <;> simp [hh, e]
  have hn : (n : ℤ) ≠ 0 := by have := r.isLt; omega
  have hd (i : Fin n) : d i ≠ 0 := by
    intro hz
    have e := (hσ i).1
    rw [hz, Int.zero_mul] at e
    omega
  have hmove (i : Fin n) : σ i ≠ i := by
    intro he
    have hrt : S (fun x => H r x * H t x) = 0 := ho r t h
    have h1 : S (fun x => H i x * H (σ i) x) = 0 := by
      simp only [(hσ i).2, total_left hs, hrt, Int.mul_zero]
    rw [he] at h1
    simp only [sq, total_const hs, Int.mul_one] at h1
    exact hn h1
  have paired (i j : Fin n) :
      S (fun x => H i x * H j x * (H (σ i) x * H (σ j) x)) ≠ 0 := by
    have hprod (x : Fin n) :
        H i x * H j x * (H (σ i) x * H (σ j) x) = d i * d j := by
      calc
        _ = (H i x * H (σ i) x) * (H j x * H (σ j) x) := by grind only
        _ = _ := by
          rw [(hσ i).2, (hσ j).2]
          have hr := sq r x
          have ht := sq t x
          grind only
    simp only [hprod, total_const hs]
    exact Int.mul_ne_zero hn (Int.mul_ne_zero (hd i) (hd j))
  have hinj : Function.Injective σ := by
    intro i j he
    by_contra hij
    apply paired i j
    have hz : S (fun x => H i x * H j x) = 0 := ho i j hij
    simp only [he, sq, Int.mul_one, hz]
  have hb : Function.Bijective σ :=
    (Fintype.bijective_iff_injective_and_card σ).mpr ⟨hinj, rfl⟩
  have hm (i j : Fin n) : G.Adj (σ i) (σ j) ↔ G.Adj i j := by
    have e : H i j = H (σ i) (σ j) := by
      by_contra he
      exact paired i j (hc i j (σ i) (σ j) he)
    rw [hh, hh] at e
    by_cases a : G.Adj (σ i) (σ j) <;> by_cases b : G.Adj i j <;> simp [a, b] at e ⊢
  exact ⟨RelIso.mk (Equiv.ofBijective σ hb) (fun {i j} => hm i j), hmove⟩

end FourRows

/-!
In the dense order 256 case a clique of size 16 forces a nonidentity
automorphism. We work with seven-element traces on the clique.
-/

section DenseMoments

open scoped Classical

variable {n : ℕ} {S : (Fin n → ℤ) → ℤ} {G : SimpleGraph (Fin n)}
  {A : Fin n → Fin n → ℤ} {F T : Fin n → ℤ}

lemma total_set (hs : ∀ f, S f = ((List.finRange n).map f).sum)
    (C : Finset (Fin n)) : S (fun x => if x ∈ C then 1 else 0) = (C.card : ℤ) := by
  rw [count_total hs, Multiset.countP_eq_card_filter, ← Finset.filter_val]
  have h : (Finset.univ : Finset (Fin n)).filter (fun x => x ∈ C) = C := by
    ext x
    simp
  rw [h]
  rfl

lemma total_indicator (hs : ∀ f, S f = ((List.finRange n).map f).sum)
    (C : Finset (Fin n)) (f : Fin n → ℤ)
    (hf : ∀ x, f x = if x ∈ C then 1 else 0) : S f = (C.card : ℤ) := by
  rw [funext hf, total_set hs]

lemma total_on_set (S : (Fin n → ℤ) → ℤ)
    (C : Finset (Fin n)) (f g : Fin n → ℤ)
    (hf : ∀ x ∈ C, f x = g x) :
    S (fun x => (if x ∈ C then 1 else 0) * f x) =
      S (fun x => (if x ∈ C then 1 else 0) * g x) := by
  apply congrArg S
  funext x
  by_cases h : x ∈ C
  · rw [hf x h]
  · simp [h]

lemma sign_count_transfer (hs : ∀ f, S f = ((List.finRange n).map f).sum)
    (ha : ∀ x y, A x y = if G.Adj x y then 1 else 0)
    (ht : ∀ x, T x = S (fun i => A x i * F i)) (f : Fin n → ℤ) :
    S (fun x => T x * f x) = S (fun i => F i * S (fun x => A i x * f x)) := by
  simp only [ht]
  exact sign_symmetric_sum hs (entry_symm ha) F f

lemma dense_moments (hs : ∀ f, S f = ((List.finRange n).map f).sum)
    (ha : ∀ x y, A x y = if G.Adj x y then 1 else 0)
    (hd : ∀ x, S (A x) = 120)
    (hp : ∀ x y, S (fun i => A x i * A y i) =
      64 * (if y = x then 1 else 0) + 56)
    (ht : ∀ x, T x = S (fun i => A x i * F i))
    (hf : ∀ i, F i * F i = F i) :
    S T = 120 * S F ∧
    (∀ x, S (fun i => T i * A x i) = 64 * F x + 56 * S F) ∧
    S (fun i => T i ^ 2) = 64 * S F + 56 * S F * S F := by
  have tr := sign_count_transfer hs ha ht
  have cross (x : Fin n) : S (fun i => T i * A x i) = 64 * F x + 56 * S F := by
    have h := tr (A x)
    have e (i : Fin n) : F i * S (fun v => A i v * A x v) =
        64 * ((if i = x then 1 else 0) * F i) + 56 * F i := by
      rw [hp]
      by_cases hix : i = x
      · subst i; simp; grind only
      · simp [hix, Ne.symm hix, Int.mul_comm]
    rw [h]
    simp only [e, total_add hs, total_left hs, total_single hs]
  refine ⟨?_, cross, ?_⟩
  · have e := tr (fun _ => 1)
    simpa only [Int.mul_one, hd, total_left hs, Int.mul_comm _ 120] using e
  · have he (x : Fin n) : S (fun i => A x i * T i) = 64 * F x + 56 * S F := by
      refine Eq.trans ?_ (cross x)
      apply congrArg S
      funext i
      exact Int.mul_comm _ _
    have hh (i : Fin n) : F i * (64 * F i + 56 * S F) =
        64 * (F i * F i) + (56 * S F) * F i := by grind only
    simp only [int_sq, tr T, he, hh, hf, total_add hs, total_left hs]

lemma pair_moment_binary (ha : ∀ x y, A x y = if G.Adj x y then 1 else 0)
    (x y i : Fin n) : A x i * A y i * (A x i * A y i) = A x i * A y i := by
  rcases entry_binary ha x i with e | e <;>
    rcases entry_binary ha y i with d | d <;> simp [e, d]

lemma triple_transfer (hs : ∀ f, S f = ((List.finRange n).map f).sum)
    (ha : ∀ x y, A x y = if G.Adj x y then 1 else 0)
    (st : Stable3WL G) (x y z w : Fin n)
    (zx : z ≠ x) (zy : z ≠ y) (wx : w ≠ x) (wy : w ≠ y)
    (e : A x z = A x w) (f : A y z = A y w) :
    S (fun i => A z i * (A x i * A y i)) = S (fun i => A w i * (A x i * A y i)) := by
  have adj (a : Fin n) (h : A a z = A a w) : G.Adj a z ↔ G.Adj a w := by
    rw [ha, ha] at h
    by_cases g : G.Adj a z <;> by_cases l : G.Adj a w <;> simp [g,l] at h ⊢
  let t := fun (v : Fin n) (j : Fin 3) => if j = 0 then v else if j = 1 then x else y
  have ech : initialColor G (t z) = initialColor G (t w) := by
    have ex := adj x e
    have ey := adj y f
    have ex' : G.Adj z x ↔ G.Adj w x := (G.adj_comm z x).trans (ex.trans (G.adj_comm x w))
    have ey' : G.Adj z y ↔ G.Adj w y := (G.adj_comm z y).trans (ey.trans (G.adj_comm y w))
    funext i j
    have ci (u : Fin 3) : u = 0 ∨ u = 1 ∨ u = 2 := by omega
    rcases ci i with hi | hi | hi <;> rcases ci j with hj | hj | hj <;>
      subst i <;> subst j <;>
      simp [t, initialColor, zx, zy, wx, wy, Ne.symm zx, Ne.symm zy,
        Ne.symm wx, Ne.symm wy, ex, ey, ex', ey']
  have ee (v i : Fin n) : A v i * (A x i * A y i) =
      if G.Adj v i ∧ G.Adj x i ∧ G.Adj y i then 1 else 0 := by
    by_cases g : G.Adj v i <;> by_cases u : G.Adj x i <;> simp [ha, g, u]
  simp only [ee]
  rw [count_total hs, count_total hs]
  exact congrArg (fun k : ℕ => (k : ℤ)) ((stable_iff_counts G).mp st _ _ ech 0 1 2)

lemma get_scalar {ι : Type} (P : ι → Prop) (U : ι → ℤ)
    (he : ∀ z w, P z → P w → U z = U w) :
    ∃ c : ℤ, ∀ z, P z → U z = c := by
  by_cases h : ∃ z, P z
  · obtain ⟨w, hw⟩ := h
    exact ⟨U w, fun z hz => he z w hz hw⟩
  · exact ⟨0, fun z hz => (h ⟨z, hz⟩).elim⟩

end DenseMoments

section DenseTriples

open scoped Classical

variable {n : ℕ} {S : (Fin n → ℤ) → ℤ} {G : SimpleGraph (Fin n)}
  {A : Fin n → Fin n → ℤ} {F T : Fin n → ℤ}

lemma binary_two_values (a b q v w t u : ℤ) (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1)
    (h11 : a = 1 → b = 1 → u = q) (h10 : a = 1 → b = 0 → u = v)
    (h01 : a = 0 → b = 1 → u = w) (h00 : a = 0 → b = 0 → u = t) :
    u * a = v * a + (q - v) * (a * b) ∧
    u * b = w * b + (q - w) * (a * b) ∧
    u = t + (v - t) * a + (w - t) * b + (q - v - w + t) * (a * b) := by
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb] at * <;> omega

lemma triple_parameters (hs : ∀ f, S f = ((List.finRange n).map f).sum)
    (ha : ∀ x y, A x y = if G.Adj x y then 1 else 0) (hn : n = 256)
    (hd : ∀ x, S (A x) = 120)
    (hm : S T = 6720)
    (x y : Fin n) (hxy : x ≠ y)
    (hF : S (fun z => A x z * A y z) = 56)
    (tx : T x = 56) (ty : T y = 56)
    (ux : S (fun z => T z * A x z) = 3136)
    (uy : S (fun z => T z * A y z) = 3136)
    (reg : ∀ z w, z ≠ x → z ≠ y → w ≠ x → w ≠ y →
      A x z = A x w → A y z = A y w → T z = T w) :
    ∃ q v w t : ℤ,
      (56 * q + (64 - A x y) * v = 3136 - 56 * A x y) ∧
      (56 * q + (64 - A x y) * w = 3136 - 56 * A x y) ∧
      (56 * q + (64 - A x y) * (v + w) + (70 + 2 * A x y) * t = 6608) ∧
      ∀ z, z ≠ x → z ≠ y →
        (A x z = 1 → A y z = 1 → T z = q) ∧ (A x z = 1 → A y z = 0 → T z = v) ∧
        (A x z = 0 → A y z = 1 → T z = w) ∧ (A x z = 0 → A y z = 0 → T z = t) := by
  have sc (a b : ℤ) := get_scalar (fun z => z ≠ x ∧ z ≠ y ∧ A x z = a ∧ A y z = b) T
    (fun z u hz hu => reg z u hz.1 hz.2.1 hu.1 hu.2.1
      (hz.2.2.1.trans hu.2.2.1.symm) (hz.2.2.2.trans hu.2.2.2.symm))
  obtain ⟨q, hq⟩ := sc 1 1
  obtain ⟨v, hv⟩ := sc 1 0
  obtain ⟨w, hw⟩ := sc 0 1
  obtain ⟨t, ht⟩ := sc 0 0
  have ee (z : Fin n) (hz : z ≠ x) (hy : z ≠ y) := binary_two_values
    (A x z) (A y z) q v w t (T z) (entry_binary ha x z) (entry_binary ha y z)
    (fun a b => hq z ⟨hz, hy, a, b⟩) (fun a b => hv z ⟨hz, hy, a, b⟩)
    (fun a b => hw z ⟨hz, hy, a, b⟩) (fun a b => ht z ⟨hz, hy, a, b⟩)
  have aa (i : Fin n) : A i i = 0 := by simp [ha]
  have e1 (z : Fin n) : T z * A x z = v * A x z + (q - v) * (A x z * A y z) +
      ((56 - v) * A x y) * (if z = y then 1 else 0) := by
    by_cases hz : z = x
    · subst z; simp [aa, hxy]
    by_cases hy : z = y
    · subst z; rw [ty, aa, if_pos rfl]; grind only
    simp only [if_neg hy, Int.mul_zero, Int.add_zero]
    exact (ee z hz hy).1
  have e2 (z : Fin n) : T z * A y z = w * A y z + (q - w) * (A x z * A y z) +
      ((56 - w) * A x y) * (if z = x then 1 else 0) := by
    by_cases hz : z = x
    · subst z; rw [tx, aa, if_pos rfl, entry_symm ha y x]; grind only
    by_cases hy : z = y
    · subst z; simp [aa, Ne.symm hxy]
    simp only [if_neg hz, Int.mul_zero, Int.add_zero]
    exact (ee z hz hy).2.1
  have e3 (z : Fin n) : T z = t + (v - t) * A x z + (w - t) * A y z +
      (q - v - w + t) * (A x z * A y z) +
      (56 - t - (w - t) * A x y) * (if z = x then 1 else 0) +
      (56 - t - (v - t) * A x y) * (if z = y then 1 else 0) := by
    by_cases hz : z = x
    · subst z; rw [tx, aa, if_pos rfl, if_neg hxy, entry_symm ha y x]; grind only
    by_cases hy : z = y
    · subst z; rw [ty, aa, if_neg (Ne.symm hxy), if_pos rfl]; grind only
    simp only [if_neg hz, if_neg hy, Int.mul_zero, Int.add_zero]
    exact (ee z hz hy).2.2
  simp only [e1, total_add hs, total_left hs, hd, hF, total_delta hs] at ux
  simp only [e2, total_add hs, total_left hs, hd, hF, total_delta hs] at uy
  have ht' := congrArg S (funext e3)
  simp only [hm, total_add hs, total_const hs, total_left hs, hd, hF, total_delta hs] at ht'
  have hn' : (n : ℤ) = 256 := by omega
  rw [hn'] at ht'
  refine ⟨q, v, w, t, ?_, ?_, ?_, ?_⟩
  · grind only
  · grind only
  · grind only
  · exact fun z ex ey => ⟨fun a b => hq z ⟨ex, ey, a, b⟩,
      fun a b => hv z ⟨ex, ey, a, b⟩, fun a b => hw z ⟨ex, ey, a, b⟩,
      fun a b => ht z ⟨ex, ey, a, b⟩⟩

end DenseTriples

section DenseCounts

open scoped Classical

variable {n : ℕ} {S : (Fin n → ℤ) → ℤ} {G : SimpleGraph (Fin n)}
  {A : Fin n → Fin n → ℤ} {H : Fin n → Fin n → ℤ}

set_option maxHeartbeats 1000000 in
lemma triple_gap (e q v w t : ℤ) (he : e = 0 ∨ e = 1)
    (h1 : 56 * q + (64 - e) * v = 3136 - 56 * e)
    (h2 : 56 * q + (64 - e) * w = 3136 - 56 * e)
    (h3 : 56 * q + (64 - e) * (v + w) + (70 + 2 * e) * t = 6608) :
    ∀ a b u : ℤ, (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) →
      ((a = 1 → b = 1 → u = q) ∧ (a = 1 → b = 0 → u = v) ∧
        (a = 0 → b = 1 → u = w) ∧ (a = 0 → b = 0 → u = t)) →
      (u ≤ 24 ∨ 28 ≤ u) ∧
      ((u = 24 ∨ u = 28) → 208 - 8 * u = 16 * (1 - 2 * e) * (1 - 2 * a) * (1 - 2 * b)) := by
  rintro a b u (ha | ha) (hb | hb) hh <;> rcases he with he | he <;>
    subst e <;> subst a <;> subst b <;> simp at hh h1 h2 h3 ⊢
  all_goals
    have gap : u ≤ 24 ∨ 28 ≤ u := by
      by_contra h
      have cases : u = 25 ∨ u = 26 ∨ u = 27 := by omega
      rcases cases with h | h | h <;> omega
    refine ⟨gap, ?_⟩
    rintro (h | h) <;> omega

lemma moment_gap_zero (hs : ∀ f, S f = ((List.finRange n).map f).sum)
    (hn : n = 256) (x y : Fin n) (hxy : x ≠ y)
    (T : Fin n → ℤ) (tx : T x = 56) (ty : T y = 56)
    (ht : S T = 6720) (h2 : S (fun i => T i ^ 2) = 179200)
    (hgap : ∀ z, z ≠ x → z ≠ y → T z ≤ 24 ∨ 28 ≤ T z) :
    ∀ z, z ≠ x → z ≠ y → T z = 24 ∨ T z = 28 := by
  let B := fun z => (T z - 24) * (T z - 28) -
    896 * (if z = x then 1 else 0) - 896 * (if z = y then 1 else 0)
  have pos (z : Fin n) : 0 ≤ B z := by
    by_cases e : z = x
    · subst z; simp [B, tx, hxy]
    by_cases f : z = y
    · subst z; simp [B, ty, Ne.symm hxy]
    simp only [B, if_neg e, if_neg f, Int.mul_zero, Int.sub_zero]
    rcases hgap z e f with h | h
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact Int.mul_nonneg (by omega) (by omega)
  have eq (z : Fin n) : (T z - 24) * (T z - 28) = T z ^ 2 - 52 * T z + 672 := by
    grind only
  have zero : S B = 0 := by
    have hn' : (n : ℤ) = 256 := by omega
    simp only [B, eq, total_add hs, total_sub hs, total_const hs, total_left hs,
      total_delta hs, h2, ht, hn']
    omega
  intro z e f
  have hz := total_vanish hs B pos zero z
  simp only [B, if_neg e, if_neg f, Int.mul_zero, Int.sub_zero, Int.mul_eq_zero] at hz
  omega

lemma dense_triples (hs : ∀ f, S f = ((List.finRange n).map f).sum)
    (ha : ∀ x y, A x y = if G.Adj x y then 1 else 0) (hn : n = 256)
    (hd : ∀ x, S (A x) = 120)
    (hp : ∀ x y, S (fun i => A x i * A y i) =
      64 * (if y = x then 1 else 0) + 56)
    (st : Stable3WL G) (x y z : Fin n) (hxy : x ≠ y) (hxz : z ≠ x) (hyz : z ≠ y) :
    208 - 8 * S (fun i => A z i * (A x i * A y i)) =
      16 * (1 - 2 * A x y) * (1 - 2 * A x z) * (1 - 2 * A y z) := by
  let F := fun i => A x i * A y i
  let T := fun w => S (fun i => A w i * F i)
  have hF : S F = 56 := by simp only [F, hp, if_neg (Ne.symm hxy), Int.mul_zero, Int.zero_add]
  have hT (w : Fin n) : T w = S (fun i => A w i * F i) := rfl
  obtain ⟨hm, cross, h2⟩ := dense_moments hs ha hd hp hT (pair_moment_binary ha x y)
  rw [hF] at hm h2
  have fx : F x = 0 := by simp [F, ha]
  have fy : F y = 0 := by simp [F, ha]
  have tx : T x = 56 := by
    have h (i : Fin n) : A x i * F i = F i := by
      rcases entry_binary ha x i with e | e <;> simp [F, e]
    simpa only [hT, h] using hF
  have ty : T y = 56 := by
    have h (i : Fin n) : A y i * F i = F i := by
      rcases entry_binary ha y i with e | e <;> simp [F, e]
    simpa only [hT, h] using hF
  have cx := cross x
  have cy := cross y
  rw [hF, fx] at cx
  rw [hF, fy] at cy
  obtain ⟨q,v,w,t,e1,e2,e3,hv⟩ := triple_parameters hs ha hn hd hm x y hxy hF tx ty cx cy
    (triple_transfer hs ha st x y)
  have gap (u : Fin n) (e : u ≠ x) (f : u ≠ y) :=
    triple_gap _ q v w t (entry_binary ha x y) e1 e2 e3 _ _ _ (entry_binary ha x u)
      (entry_binary ha y u) (hv u e f)
  have eq := moment_gap_zero hs hn x y hxy T tx ty hm h2
    (fun u e f => (gap u e f).1) z hxz hyz
  exact (gap z hxz hyz).2 eq

end DenseCounts

section DenseSigns

open scoped Classical

variable {n : ℕ} {S : (Fin n → ℤ) → ℤ} {G : SimpleGraph (Fin n)}
  {A H : Fin n → Fin n → ℤ}

lemma sign_adj (hh : ∀ i j, H i j = if G.Adj i j then -1 else 1)
    (i j k l : Fin n) (he : H i j = H k l) : G.Adj i j ↔ G.Adj k l := by
  rw [hh, hh] at he
  by_cases h : G.Adj i j <;> by_cases f : G.Adj k l <;> simp [h, f] at he ⊢

lemma sign_sq (hh : ∀ i j, H i j = if G.Adj i j then -1 else 1)
    (i j : Fin n) : H i j * H i j = 1 := by
  by_cases g : G.Adj i j <;> simp [hh, g]

lemma sign_sym (hh : ∀ i j, H i j = if G.Adj i j then -1 else 1)
    (i j : Fin n) : H i j = H j i := by simp only [hh, G.adj_comm i j]

lemma dense_signs (hs : ∀ f, S f = ((List.finRange n).map f).sum)
    (ha : ∀ x y, A x y = if G.Adj x y then 1 else 0)
    (hh : ∀ i j, H i j = if G.Adj i j then -1 else 1)
    (hn : n = 256) (hd : ∀ x, S (A x) = 120)
    (hp : ∀ x y, S (fun i => A x i * A y i) =
      64 * (if y = x then 1 else 0) + 56) (st : Stable3WL G) :
    (∀ i, S (H i) = 16) ∧
    (∀ i j, i ≠ j → S (fun x => H i x * H j x) = 0) ∧
    (∀ i j k, S (fun x => H i x * (H j x * H k x)) = 16 * H i j * H i k * H j k) := by
  have e (i j : Fin n) : H i j = 1 - 2 * A i j := by
    by_cases h : G.Adj i j <;> simp [hh, ha, h]
  have n' : (n : ℤ) = 256 := by omega
  have row (i : Fin n) : S (H i) = 16 := by
    rw [funext (e i), total_sub hs, total_const hs, total_left hs, hd, n']
    omega
  refine ⟨row, ?_, ?_⟩
  · intro i j h
    have E (x : Fin n) : H i x * H j x =
        1 - 2 * A i x - 2 * A j x + 4 * (A i x * A j x) := by
      rw [e, e]
      grind only
    simp only [E, total_add hs, total_sub hs, total_const hs, total_left hs, hd, hp,
      if_neg (Ne.symm h), n']
    omega
  · intro i j k
    by_cases h : j = k
    · subst k
      simp only [sign_sq hh, Int.mul_one, row]
      rw [show H j j = 1 by simp [hh]]
      have q := sign_sq hh i j
      grind only
    by_cases a : i = j
    · subst j
      simp only [← Int.mul_assoc, sign_sq hh, Int.one_mul, row]
      rw [show H i i = 1 by simp [hh]]
      have q := sign_sq hh i k
      grind only
    by_cases b : i = k
    · subst k
      have r (x : Fin n) : H i x * (H j x * H i x) = H j x := by
        rw [Int.mul_comm (H j x), ← Int.mul_assoc, sign_sq hh, Int.one_mul]
      simp only [r, row, sign_sym hh j i]
      rw [show H i i = 1 by simp [hh]]
      have q := sign_sq hh i j
      grind only
    have aff (x : Fin n) : H i x * (H j x * H k x) =
        1 - 2 * (A i x + A j x + A k x) +
        4 * (A i x * A j x + A i x * A k x + A j x * A k x) -
        8 * (A i x * (A j x * A k x)) := by
      simp only [e]
      grind only
    have ht := dense_triples hs ha hn hd hp st j k i h a b
    simp only [aff, total_add hs, total_sub hs, total_const hs, total_left hs, hd, hp,
      if_neg (Ne.symm a), if_neg (Ne.symm b), if_neg (Ne.symm h), n']
    rw [e, e, e, entry_symm ha i j, entry_symm ha i k]
    grind only

lemma dense_triangle (hs : ∀ f, S f = ((List.finRange n).map f).sum)
    (ha : ∀ x y, A x y = if G.Adj x y then 1 else 0)
    (hn : n = 256) (hd : ∀ x, S (A x) = 120)
    (hp : ∀ x y, S (fun i => A x i * A y i) =
      64 * (if y = x then 1 else 0) + 56) (st : Stable3WL G)
    (i j k : Fin n) (a : G.Adj i j) (b : G.Adj i k) (c : G.Adj j k) :
    S (fun x => A k x * (A i x * A j x)) = 28 := by
  have he := dense_triples hs ha hn hd hp st i j k a.ne (Ne.symm b.ne) (Ne.symm c.ne)
  rw [ha i j, ha i k, ha j k, if_pos a, if_pos b, if_pos c] at he
  omega

end DenseSigns

section CliqueMoments

open scoped Classical

variable {n : ℕ} {S : (Fin n → ℤ) → ℤ} {G : SimpleGraph (Fin n)}
  {A H : Fin n → Fin n → ℤ} {F T : Fin n → ℤ} {C : Finset (Fin n)}
  {R : Fin n → Finset (Fin n)}

lemma set_square (hf : ∀ x, F x = if x ∈ C then 1 else 0) (i : Fin n) : F i * F i = F i := by
  by_cases h : i ∈ C <;> simp [hf, h]

lemma set_restrict (S : (Fin n → ℤ) → ℤ)
    (hf : ∀ x, F x = if x ∈ C then 1 else 0)
    (f g : Fin n → ℤ) (he : ∀ x ∈ C, f x = g x) :
    S (fun x => F x * f x) = S (fun x => F x * g x) := by
  apply congrArg S
  funext x
  by_cases h : x ∈ C
  · rw [he x h]
  · simp [hf, h]

lemma set_constant (hs : ∀ f, S f = ((List.finRange n).map f).sum)
    (hf : ∀ x, F x = if x ∈ C then 1 else 0)
    (f : Fin n → ℤ) (z : ℤ) (he : ∀ x ∈ C, f x = z) :
    S (fun x => F x * f x) = (C.card : ℤ) * z := by
  rw [set_restrict S hf f (fun _ => z) he, total_right hs, total_indicator hs C F hf]

lemma set_single (hs : ∀ f, S f = ((List.finRange n).map f).sum)
    (hf : ∀ x, F x = if x ∈ C then 1 else 0) {i : Fin n} (hi : i ∈ C)
    (f : Fin n → ℤ) (he : ∀ x ∈ C, x ≠ i → f x = 0) :
    S (fun x => F x * f x) = f i := by
  refine Eq.trans ?_ (total_single hs i f)
  apply congrArg S
  funext x
  by_cases h : x = i
  · subst x
    simp [hf, hi]
  by_cases hc : x ∈ C
  · rw [he x hc h]; simp
  · simp [hf, hc, h]

lemma trace_indicator (hs : ∀ f, S f = ((List.finRange n).map f).sum)
    (ha : ∀ x y, A x y = if G.Adj x y then 1 else 0)
    (hf : ∀ x, F x = if x ∈ C then 1 else 0)
    (hr : ∀ x i, i ∈ R x ↔ i ∈ C ∧ G.Adj x i) (x : Fin n) :
    S (fun i => A x i * F i) = ((R x).card : ℤ) := by
  apply total_indicator hs (R x)
  intro i
  by_cases e : G.Adj x i <;> simp [hf, ha, hr, e]

lemma trace_size (hs : ∀ f, S f = ((List.finRange n).map f).sum)
    (ha : ∀ x y, A x y = if G.Adj x y then 1 else 0)
    (hn : n = 256) (hd : ∀ x, S (A x) = 120)
    (hp : ∀ x y, S (fun i => A x i * A y i) =
      64 * (if y = x then 1 else 0) + 56)
    (hf : ∀ x, F x = if x ∈ C then 1 else 0)
    (hc : C.card = 16) (hcl : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → G.Adj x y)
    (ht : ∀ x, T x = S (fun i => A x i * F i)) :
    ∀ x, T x = 7 + 8 * F x := by
  have m : S F = 16 := by rw [total_indicator hs C F hf, hc]; rfl
  have mem (x : Fin n) (hx : x ∈ C) : T x = 15 := by
    have e (i : Fin n) : A x i * F i = F i - (if i = x then 1 else 0) := by
      by_cases hi : i = x
      · subst i; simp [ha, hf, hx]
      by_cases g : i ∈ C
      · simp [ha, hcl x hx i g (Ne.symm hi), hi]
      · simp [hf, g, hi]
    rw [ht]
    simp only [e, total_sub hs, total_delta hs, m]
    omega
  obtain ⟨h1, _, h2⟩ := dense_moments hs ha hd hp ht (set_square hf)
  rw [m] at h1 h2
  let B := fun x => (T x - 7) ^ 2 - 64 * F x
  have hpos (x : Fin n) : 0 ≤ B x := by
    by_cases h : x ∈ C
    · simp [B, mem x h, hf, h]
    · simpa [B, hf, h] using Int.sq_nonneg (T x - 7)
  have hz : S B = 0 := by
    have e (x : Fin n) : (T x - 7) ^ 2 = T x ^ 2 - 14 * T x + 49 := by grind only
    have n' : (n : ℤ) = 256 := by omega
    simp only [B, e, total_sub hs, total_add hs, total_const hs, total_left hs, n', h1, h2, m]
    omega
  intro x
  by_cases h : x ∈ C
  · rw [mem x h, hf, if_pos h]; omega
  have h0 := total_vanish hs B hpos hz x
  simp only [B, hf, if_neg h, Int.mul_zero, Int.sub_zero, int_sq, Int.mul_eq_zero] at h0
  rw [hf, if_neg h]
  omega

lemma clique_eigen (hs : ∀ f, S f = ((List.finRange n).map f).sum)
    (ha : ∀ x y, A x y = if G.Adj x y then 1 else 0)
    (hh : ∀ x y, H x y = if G.Adj x y then -1 else 1)
    (hf : ∀ x, F x = if x ∈ C then 1 else 0) (hc : C.card = 16)
    (ht : ∀ x, S (fun i => A x i * F i) = 7 + 8 * F x) (x : Fin n) :
    S (fun i => F i * H i x) = 2 - 16 * F x := by
  have e (i : Fin n) : F i * H i x = F i - 2 * (A x i * F i) := by
    rw [sign_sym hh i x]
    by_cases h : G.Adj x i <;> simp [ha, hh, h]
    grind only
  simp only [e, total_sub hs, total_left hs, ht, total_indicator hs C F hf, hc]
  omega

lemma clique_correlation (hs : ∀ f, S f = ((List.finRange n).map f).sum)
    (ha : ∀ x y, A x y = if G.Adj x y then 1 else 0)
    (hh : ∀ x y, H x y = if G.Adj x y then -1 else 1)
    (hf : ∀ x, F x = if x ∈ C then 1 else 0) (hc : C.card = 16)
    (hr : ∀ x i, i ∈ R x ↔ i ∈ C ∧ G.Adj x i)
    (hsize : ∀ x, x ∉ C → (R x).card = 7)
    (x y : Fin n) (hx : x ∉ C) (hy : y ∉ C) :
    S (fun i => F i * (H x i * H y i)) = 4 * (((R x ∩ R y).card : ℤ) - 3) := by
  have h1 (u : Fin n) : S (fun i => A u i * F i) = ((R u).card : ℤ) :=
    trace_indicator hs ha hf hr u
  have h2 : S (fun i => A x i * (A y i * F i)) = ((R x ∩ R y).card : ℤ) := by
    apply total_indicator hs (R x ∩ R y)
    intro i
    by_cases g : G.Adj x i <;> by_cases h : G.Adj y i <;> simp [ha, hf, hr, g, h]
  have e (i : Fin n) : F i * (H x i * H y i) =
      F i - 2 * (A x i * F i) - 2 * (A y i * F i) + 4 * (A x i * (A y i * F i)) := by
    by_cases g : G.Adj x i <;> by_cases h : G.Adj y i <;>
      simp [ha, hh, g, h] <;> grind only
  simp only [e, total_add hs, total_sub hs, total_left hs, h1, h2,
    total_indicator hs C F hf, hc, hsize x hx, hsize y hy]
  omega

end CliqueMoments

section TraceMoments

open scoped Classical

variable {n : ℕ} {S : (Fin n → ℤ) → ℤ} {G : SimpleGraph (Fin n)}
  {A : Fin n → Fin n → ℤ} {D T : Fin n → ℤ} {X : Finset (Fin n)}

lemma on_seven (hs : ∀ f, S f = ((List.finRange n).map f).sum)
    (hD : ∀ x, D x = if x ∈ X then 1 else 0) (hX : X.card = 7)
    (f : Fin n → ℤ) (a : Fin n) (ha : a ∈ X)
    (u v : ℤ) (h0 : f a = u) (h1 : ∀ x ∈ X, x ≠ a → f x = v) :
    S (fun i => D i * f i) = u + 6 * v := by
  have e (i : Fin n) : D i * f i = v * D i + (u - v) * (if i = a then 1 else 0) := by
    by_cases hi : i = a
    · subst i; simp [hD, ha, h0]
    by_cases g : i ∈ X
    · simp [hi, h1 i g hi, hD, g]
    · simp [hi, hD, g]
  simp only [e, total_add hs, total_left hs, total_delta hs, total_indicator hs X D hD, hX]
  omega

lemma two_on_seven (hs : ∀ f, S f = ((List.finRange n).map f).sum)
    (hD : ∀ x, D x = if x ∈ X then 1 else 0) (hX : X.card = 7)
    (f : Fin n → ℤ) (a b : Fin n) (ha : a ∈ X) (hb : b ∈ X) (h : a ≠ b)
    (h0 : f a = 56) (h1 : f b = 56) (h2 : ∀ x ∈ X, x ≠ a → x ≠ b → f x = 28) :
    S (fun i => D i * f i) = 252 := by
  have e (i : Fin n) : D i * f i =
      28 * D i + 28 * (if i = a then 1 else 0) + 28 * (if i = b then 1 else 0) := by
    by_cases hi : i = a
    · subst i; simp [hD, ha, h0, h]
    by_cases hj : i = b
    · subst i; simp [hD, hb, h1, Ne.symm h]
    by_cases g : i ∈ X
    · simp [hi, hj, h2 i g hi hj, hD, g]
    · simp [hi, hj, hD, g]
  simp only [e, total_add hs, total_left hs, total_delta hs, total_indicator hs X D hD, hX]
  omega

lemma trace_third (hs : ∀ f, S f = ((List.finRange n).map f).sum)
    (ha : ∀ x y, A x y = if G.Adj x y then 1 else 0) (hn : n = 256)
    (hd : ∀ x, S (A x) = 120)
    (hp : ∀ x y, S (fun i => A x i * A y i) =
      64 * (if y = x then 1 else 0) + 56)
    (st : Stable3WL G)
    (hD : ∀ x, D x = if x ∈ X then 1 else 0) (hX : X.card = 7)
    (cl : ∀ i ∈ X, ∀ j ∈ X, i ≠ j → G.Adj i j)
    (ht : ∀ x, T x = S (fun i => A x i * D i)) :
    S (fun x => T x ^ 3) = 13776 := by
  have tr := sign_count_transfer hs ha ht
  have hp' (a b : Fin n) (h : a ≠ b) : S (fun i => A a i * A b i) = 56 := by
    rw [hp, if_neg (Ne.symm h)]
    omega
  have e1 (a b : Fin n) (ha' : a ∈ X) (hb : b ∈ X) (h : b ≠ a) :
      S (fun z => T z * (A a z * A b z)) = 252 := by
    rw [tr]
    apply two_on_seven hs hD hX _ a b ha' hb (Ne.symm h)
    · have e (i : Fin n) : A a i * (A a i * A b i) = A a i * A b i := by
        rcases entry_binary ha a i with f | f <;> simp [f]
      simp only [e, hp' a b (Ne.symm h)]
    · have e (i : Fin n) : A b i * (A a i * A b i) = A a i * A b i := by
        rcases entry_binary ha b i with f | f <;> simp [f]
      simp only [e, hp' a b (Ne.symm h)]
    · intro i hi e f
      exact dense_triangle hs ha hn hd hp st a b i (cl a ha' b hb (Ne.symm h))
        (cl a ha' i hi (Ne.symm e)) (cl b hb i hi (Ne.symm f))
  have e2 (a : Fin n) (ha' : a ∈ X) : S (fun z => T z * A a z) = 456 := by
    have hz := (dense_moments hs ha hd hp ht (set_square hD)).2.1 a
    rw [total_indicator hs X D hD, hX, hD a, if_pos ha'] at hz
    omega
  have e3 (a : Fin n) (ha' : a ∈ X) : S (fun z => A a z * (T z * T z)) = 1968 := by
    have w : S (fun z => A a z * (T z * T z)) = S (fun z => T z * (A a z * T z)) := by
      apply congrArg S
      funext z
      grind only
    rw [w, tr]
    have ex (b : Fin n) : S (fun z => A b z * (A a z * T z)) =
        S (fun z => T z * (A a z * A b z)) := by
      apply congrArg S
      funext z
      grind only
    simp only [ex]
    refine Eq.trans (on_seven hs hD hX _ a ha' 456 252 ?_ (fun b hb h => e1 a b ha' hb h)) ?_
    · have e (i : Fin n) : A a i * A a i = A a i := by
        rcases entry_binary ha a i with f | f <;> simp [f]
      simp only [e, e2 a ha']
    · omega
  have e (z : Fin n) : T z ^ 3 = T z * (T z * T z) := by grind only
  simp only [e]
  rw [tr, set_constant hs hD _ 1968 e3, hX]
  omega

end TraceMoments

section CliqueRelations

open scoped Classical

variable {n : ℕ} {S : (Fin n → ℤ) → ℤ} {G : SimpleGraph (Fin n)}
  {H : Fin n → Fin n → ℤ} {F : Fin n → ℤ} {C : Finset (Fin n)}

lemma clique_signed_sum (hs : ∀ f, S f = ((List.finRange n).map f).sum)
    (he : ∀ x, S (fun i => F i * H i x) = 2 - 16 * F x) (f : Fin n → ℤ) :
    S (fun i => F i * S (fun x => H i x * f x)) =
      2 * S f - 16 * S (fun x => F x * f x) := by
  have hw (i : Fin n) : F i * S (fun x => H i x * f x) =
      S (fun x => F i * H i x * f x) := by
    rw [← total_left hs]
    simp only [Int.mul_assoc]
  simp only [hw]
  rw [total_swap hs]
  have e (x : Fin n) : S (fun i => F i * H i x * f x) = 2 * f x - 16 * (F x * f x) := by
    rw [total_right hs, he]
    grind only
  simp only [e, total_sub hs, total_left hs]

lemma clique_pair (hs : ∀ f, S f = ((List.finRange n).map f).sum)
    (hh : ∀ i j, H i j = if G.Adj i j then -1 else 1)
    (ho : ∀ i j, i ≠ j → S (fun x => H i x * H j x) = 0)
    (ht : ∀ i j k, S (fun x => H i x * (H j x * H k x)) = 16 * H i j * H i k * H j k)
    (he : ∀ x, S (fun i => F i * H i x) = 2 - 16 * F x)
    (x y : Fin n) (hne : x ≠ y) (g : ¬G.Adj x y) :
    S (fun i => F i * (H x i * H y i)) = 0 := by
  have t := clique_signed_sum hs he (fun i => H x i * H y i)
  have e (i : Fin n) : F i * S (fun v => H i v * (H x v * H y v)) =
      16 * (F i * (H x i * H y i)) := by
    rw [ht, sign_sym hh i x, sign_sym hh i y, hh x y, if_neg g]
    grind only
  simp only [e, total_left hs, ho x y hne] at t
  omega

lemma multiply_on_clique (hs : ∀ f, S f = ((List.finRange n).map f).sum)
    (hh : ∀ i j, H i j = if G.Adj i j then -1 else 1)
    (hf : ∀ x, F x = if x ∈ C then 1 else 0)
    (hcl : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → G.Adj x y)
    (a : Fin n) (ha : a ∈ C) (g : Fin n → ℤ) :
    S (fun i => F i * (H a i * g i)) = 2 * g a - S (fun i => F i * g i) := by
  have e (i : Fin n) : F i * (H a i * g i) =
      2 * ((if i = a then 1 else 0) * g i) - F i * g i := by
    by_cases h : i = a
    · subst i; simp [hf, ha, hh]; omega
    by_cases hc : i ∈ C
    · simp [h, hf, hc, hh, hcl a ha i hc (Ne.symm h)]
    · simp [h, hf, hc]
  simp only [e, total_sub hs, total_left hs, total_single hs]

lemma four_clique_sum (hs : ∀ f, S f = ((List.finRange n).map f).sum)
    (hh : ∀ i j, H i j = if G.Adj i j then -1 else 1)
    (ht : ∀ i j k, S (fun x => H i x * (H j x * H k x)) = 16 * H i j * H i k * H j k)
    (he : ∀ x, S (fun i => F i * H i x) = 2 - 16 * F x)
    (hf : ∀ x, F x = if x ∈ C then 1 else 0)
    (hcl : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → G.Adj x y)
    (x y a : Fin n) (g : G.Adj x y) (ha : a ∈ C) :
    S (fun b => F b * S (fun z => H x z * H y z * (H a z * H b z))) =
      16 * (S (fun i => F i * (H x i * H y i)) - 4 * (H x a * H y a)) := by
  have e (b z : Fin n) :
      H x z * H y z * (H a z * H b z) = H b z * (H a z * (H x z * H y z)) := by
    grind only
  simp only [e]
  rw [clique_signed_sum hs he, ht, multiply_on_clique hs hh hf hcl a ha]
  rw [sign_sym hh a x, sign_sym hh a y, hh x y, if_pos g]
  grind only

lemma four_support (hs : ∀ f, S f = ((List.finRange n).map f).sum)
    (hh : ∀ i j, H i j = if G.Adj i j then -1 else 1)
    (ht : ∀ i j k, S (fun x => H i x * (H j x * H k x)) = 16 * H i j * H i k * H j k)
    (x y a b : Fin n) (h : S (fun z => H x z * H y z * (H a z * H b z)) ≠ 0) :
    (G.Adj x a ↔ G.Adj y b) ∧ (G.Adj y a ↔ G.Adj x b) := by
  have z := four_via_spin hs (sign_sym hh) (show (16 : ℤ) ≠ 0 by omega) ht
  constructor
  · apply sign_adj hh
    by_contra q
    apply h
    refine Eq.trans ?_ (z x a y b q)
    apply congrArg S
    funext i
    grind only
  · apply sign_adj hh
    by_contra q
    apply h
    refine Eq.trans ?_ (z y a x b q)
    apply congrArg S
    funext i
    grind only

lemma saturated_negative (hs : ∀ f, S f = ((List.finRange n).map f).sum) (hn : n = 256)
    (hh : ∀ i j, H i j = if G.Adj i j then -1 else 1) (x y a b : Fin n)
    (h : S (fun z => H x z * H y z * (H a z * H b z)) = -256) (z : Fin n) :
    H x z * H y z = -(H a z * H b z) := by
  let f := fun i => H x i * H y i * (H a i * H b i) + 1
  have sq (i : Fin n) : H x i * H y i * (H a i * H b i) = 1 ∨
      H x i * H y i * (H a i * H b i) = -1 := by
    simp only [hh]
    split_ifs <;> simp
  have pos (i : Fin n) : 0 ≤ f i := by
    have e := sq i
    dsimp only [f]; omega
  have zero : S f = 0 := by
    dsimp only [f]
    rw [total_add hs, h, total_const hs, Int.mul_one]
    omega
  have e := total_vanish hs f pos zero z
  dsimp only [f] at e
  have ha := sign_sq hh a z
  have hb := sign_sq hh b z
  have e' : H x z * H y z * (H a z * H b z) = -1 := by omega
  calc
    _ = (H x z * H y z * (H a z * H b z)) * (H a z * H b z) := by grind only
    _ = _ := by rw [e']; simp

end CliqueRelations

section MissingPairs

open scoped Classical

variable {n : ℕ} {S : (Fin n → ℤ) → ℤ} {G : SimpleGraph (Fin n)}
  {H : Fin n → Fin n → ℤ} {F : Fin n → ℤ} {C : Finset (Fin n)}
  {R : Fin n → Finset (Fin n)} {D : Fin n → Fin n → Fin n → Fin n → ℤ}

lemma nonzero_slot (hs : ∀ f, S f = ((List.finRange n).map f).sum)
    (hf : ∀ x, F x = if x ∈ C then 1 else 0) (f : Fin n → ℤ)
    (h : S (fun i => F i * f i) ≠ 0) : ∃ i ∈ C, f i ≠ 0 := by
  by_contra hbad
  have e (i : Fin n) (hi : i ∈ C) : f i = 0 := by
    by_contra hne
    exact hbad ⟨i, hi, hne⟩
  exact h ((set_constant hs hf f 0 e).trans (Int.mul_zero _))

lemma no_single_intersection (hs : ∀ f, S f = ((List.finRange n).map f).sum)
    (hh : ∀ i j, H i j = if G.Adj i j then -1 else 1)
    (hf : ∀ x, F x = if x ∈ C then 1 else 0)
    (hr : ∀ x i, i ∈ R x ↔ i ∈ C ∧ G.Adj x i)
    (h4 : ∀ x y a b, D x y a b ≠ 0 →
      (G.Adj x y ↔ G.Adj a b) ∧ (G.Adj x a ↔ G.Adj y b) ∧ (G.Adj y a ↔ G.Adj x b))
    (x y : Fin n) (g : G.Adj x y)
    (hval : ∀ a ∈ C, S (fun b => F b * D x y a b) =
      16 * (4 * (((R x ∩ R y).card : ℤ) - 3) - 4 * (H x a * H y a))) :
    (R x ∩ R y).card ≠ 1 := by
  intro h
  obtain ⟨a, hset⟩ := Finset.card_eq_one.mp h
  have ha : a ∈ R x ∩ R y := by simp [hset]
  obtain ⟨ax, ay⟩ := Finset.mem_inter.mp ha
  obtain ⟨ac, xa⟩ := (hr x a).mp ax
  have ya := ((hr y a).mp ay).2
  have nz : S (fun b => F b * D x y a b) ≠ 0 := by
    rw [hval a ac, h, hh, hh, if_pos xa, if_pos ya]
    omega
  obtain ⟨b, bc, hD⟩ := nonzero_slot hs hf (D x y a) nz
  obtain ⟨gb, e, f⟩ := h4 x y a b hD
  have hb : b ∈ R x ∩ R y := Finset.mem_inter.mpr
    ⟨(hr x b).mpr ⟨bc, f.mp ya⟩, (hr y b).mpr ⟨bc, e.mp xa⟩⟩
  rw [hset] at hb
  exact (gb.mp g).ne (Finset.mem_singleton.mp hb).symm

lemma missing_product (hs : ∀ f, S f = ((List.finRange n).map f).sum) (hn : n = 256)
    (hh : ∀ i j, H i j = if G.Adj i j then -1 else 1)
    (hf : ∀ x, F x = if x ∈ C then 1 else 0)
    (hr : ∀ x i, i ∈ R x ↔ i ∈ C ∧ G.Adj x i)
    (hD : ∀ x y a b, D x y a b = S (fun z => H x z * H y z * (H a z * H b z)))
    (h4 : ∀ x y a b, D x y a b ≠ 0 →
      (G.Adj x y ↔ G.Adj a b) ∧ (G.Adj x a ↔ G.Adj y b) ∧ (G.Adj y a ↔ G.Adj x b))
    (x y : Fin n) (g : G.Adj x y)
    (hval : ∀ a ∈ C, S (fun b => F b * D x y a b) =
      16 * (4 * (((R x ∩ R y).card : ℤ) - 3) - 4 * (H x a * H y a)))
    (h0 : (R x ∩ R y).card = 0) (a b : Fin n)
    (hpair : C \ (R x ∪ R y) = {a, b}) :
    ∀ z, H x z * H y z = -(H a z * H b z) := by
  have ha : a ∈ C \ (R x ∪ R y) := by simp [hpair]
  have hb : b ∈ C \ (R x ∪ R y) := by simp [hpair]
  obtain ⟨ac, na⟩ := Finset.mem_sdiff.mp ha
  have xa : ¬G.Adj x a := fun h => na (Finset.mem_union.mpr (.inl ((hr x a).mpr ⟨ac, h⟩)))
  have ya : ¬G.Adj y a := fun h => na (Finset.mem_union.mpr (.inr ((hr y a).mpr ⟨ac, h⟩)))
  have e (c : Fin n) (hc : c ∈ C) (ec : c ≠ b) : D x y a c = 0 := by
    by_contra h
    obtain ⟨gc, h1, h2⟩ := h4 x y a c h
    have he : c ∈ C \ (R x ∪ R y) := by
      refine Finset.mem_sdiff.mpr ⟨hc, ?_⟩
      intro hmem
      rcases Finset.mem_union.mp hmem with u | u
      · exact ya (h2.mpr ((hr x c).mp u).2)
      · exact xa (h1.mpr ((hr y c).mp u).2)
    rw [hpair] at he
    rcases Finset.mem_insert.mp he with v | v
    · exact (gc.mp g).ne v.symm
    · exact ec (Finset.mem_singleton.mp v)
  have eq := hval a ac
  rw [set_single hs hf (Finset.mem_sdiff.mp hb).1 _ e, hD, h0, hh x a, hh y a, if_neg xa,
    if_neg ya] at eq
  apply saturated_negative hs hn hh x y a b
  omega

lemma identical_row_products (hs : ∀ f, S f = ((List.finRange n).map f).sum) (hn : n = 256)
    (hh : ∀ i j, H i j = if G.Adj i j then -1 else 1)
    (ho : ∀ i j, i ≠ j → S (fun x => H i x * H j x) = 0)
    (x y z : Fin n) (he : ∀ i, H x i * H y i = H x i * H z i) : y = z := by
  by_contra hyz
  have eq (i : Fin n) : H y i * H z i = 1 := by
    have hne : H x i ≠ 0 := by
      have h := sign_sq hh x i
      intro t
      rw [t, Int.zero_mul] at h
      omega
    rw [Int.eq_of_mul_eq_mul_left hne (he i), sign_sq hh]
  have t := ho y z hyz
  simp only [eq, total_const hs, Int.mul_one] at t
  omega

lemma missing_cross (hs : ∀ f, S f = ((List.finRange n).map f).sum)
    (hD : ∀ x y a b, D x y a b = S (fun z => H x z * H y z * (H a z * H b z)))
    (x y a b : Fin n) (hp : ∀ z, H x z * H y z = -(H a z * H b z)) (c d : Fin n) :
    D a b c d ≠ 0 → D x y c d ≠ 0 := by
  have eq : D x y c d = -1 * D a b c d := by
    rw [hD, hD, ← total_left hs]
    apply congrArg S
    funext i
    rw [hp]
    grind only
  rw [eq, Int.neg_one_mul]
  omega

end MissingPairs

section TraceScores

open scoped Classical

variable {n : ℕ} {S : (Fin n → ℤ) → ℤ} {G : SimpleGraph (Fin n)}
  {A : Fin n → Fin n → ℤ} {C : Finset (Fin n)} {F T P Q : Fin n → ℤ}
  {R L : Fin n → Finset (Fin n)}

lemma total_compare (hs : ∀ f, S f = ((List.finRange n).map f).sum)
    (f g : Fin n → ℤ) (h : ∀ i, f i ≤ g i) : S f ≤ S g := by
  have e := total_nonneg hs (fun i => g i - f i) (fun i => Int.sub_nonneg_of_le (h i))
  rw [total_sub hs] at e
  omega

lemma total_tight (hs : ∀ f, S f = ((List.finRange n).map f).sum)
    (f g : Fin n → ℤ) (h : ∀ i, f i ≤ g i) (ht : S g ≤ S f) : ∀ i, f i = g i := by
  have e := total_compare hs f g h
  have z : S (fun i => g i - f i) = 0 := by rw [total_sub hs]; omega
  intro i
  have he := total_vanish hs _ (fun j => Int.sub_nonneg_of_le (h j)) z i
  omega

lemma polynomial_totals (hs : ∀ f, S f = ((List.finRange n).map f).sum) (hn : n = 256)
    (h1 : S T = 840) (h2 : S (fun i => T i ^ 2) = 3192)
    (h3 : S (fun i => T i ^ 3) = 13776)
    (hp : ∀ i, P i = (2 - T i) * (4 - T i) * (6 - T i))
    (hq : ∀ i, Q i = T i * (T i - 2) * (T i - 4)) :
    S P = -144 ∧ S Q = 1344 := by
  have ep (i : Fin n) : P i = 48 - 44 * T i + 12 * T i ^ 2 - T i ^ 3 := by
    rw [hp]
    grind only
  have eq (i : Fin n) : Q i = T i ^ 3 - 6 * T i ^ 2 + 8 * T i := by
    rw [hq]
    grind only
  have n' : (n : ℤ) = 256 := by omega
  rw [funext ep, funext eq]
  simp only [total_sub hs, total_add hs, total_left hs, total_const hs, n', h1, h2, h3]
  omega

lemma score_small (u : ℤ) (h0 : 0 ≤ u) (h1 : u ≠ 1) (h7 : u ≤ 7) :
    5 * ((2 - u) * (4 - u) * (6 - u)) - u * (u - 2) * (u - 4) ≤
        240 * (if u = 0 then 1 else 0) ∧
    (u ≠ 5 → (2 - u) * (4 - u) * (6 - u) ≤ 48 * (if u = 0 then 1 else 0)) ∧
    ((2 - u) * (4 - u) * (6 - u) = 48 * (if u = 0 then 1 else 0) →
      u = 0 ∨ u = 2 ∨ u = 4 ∨ u = 6) := by
  have hs : u = 0 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 := by omega
  rcases hs with h | h | h | h | h | h | h <;> subst u <;> simp

lemma score_totals (hs : ∀ f, S f = ((List.finRange n).map f).sum) (hn : n = 256)
    (hf : S F = 16) (x : Fin n) (hd : S (A x) = 120)
    (hc : S (fun i => A x i * F i) = 7)
    (hp : S P = -144) (hq : S Q = 1344) :
    S (fun i => P i + 3 - 3 * A x i + 12 * (if i = x then 1 else 0) + 12 * F i -
      12 * (A x i * F i)) = 384 ∧
    S (fun i => 5 * P i - Q i + 12 - 12 * A x i + 168 * (if i = x then 1 else 0) +
      168 * F i - 120 * (A x i * F i)) = 1584 := by
  have n' : (n : ℤ) = 256 := by omega
  simp only [total_sub hs, total_add hs, total_left hs, total_delta hs, total_const hs,
    n', hf, hd, hc, hp, hq]
  omega

lemma score_result (hs : ∀ f, S f = ((List.finRange n).map f).sum)
    (x : Fin n) (p q : Fin n → ℤ) (hp : S p = 384) (hq : S q = 1584)
    (hb : ∀ y, q y ≤ 240 * (if y ∈ L x then 1 else 0))
    (ha : ∀ y, y ∉ C → x ≠ y → G.Adj x y →
      (R x ∩ R y).card = 0 ∨ (R x ∩ R y).card = 2 ∨ (R x ∩ R y).card = 4 ∨
        (R x ∩ R y).card = 6 ∨ p y ≠ 48 * (if y ∈ L x then 1 else 0))
    (he : ∀ y, (y ∉ C → x ≠ y → (R x ∩ R y).card ≠ 5) →
      p y ≤ 48 * (if y ∈ L x then 1 else 0)) :
    7 ≤ (L x).card ∧
    ((L x).card ≤ 8 → (∀ y, y ∉ C → x ≠ y → (R x ∩ R y).card ≠ 5) →
      (L x).card = 8 ∧ ∀ y, y ∉ C → x ≠ y → G.Adj x y →
        (R x ∩ R y).card = 0 ∨ (R x ∩ R y).card = 2 ∨ (R x ∩ R y).card = 4 ∨
          (R x ∩ R y).card = 6) := by
  have lo := total_compare hs q _ hb
  rw [total_left hs, total_set hs, hq] at lo
  refine ⟨by omega, ?_⟩
  intro le no5
  have h := fun y => he y (no5 y)
  have hi := total_compare hs p _ h
  rw [total_left hs, total_set hs, hp] at hi
  refine ⟨by omega, ?_⟩
  have ht := total_tight hs p _ h (by rw [total_left hs, total_set hs, hp]; omega)
  intro y hy ne g
  have ey := ha y hy ne g
  exact ey.imp id (fun t => t.imp id (fun u => u.imp id (fun v => v.resolve_right
    (not_not.mpr (ht y)))))

end TraceScores

section TraceBounds

open scoped Classical

variable {n : ℕ} {S : (Fin n → ℤ) → ℤ} {G : SimpleGraph (Fin n)}
  {A : Fin n → Fin n → ℤ} {C : Finset (Fin n)} {F : Fin n → ℤ}
  {R L : Fin n → Finset (Fin n)}

lemma trace_inside (hr : ∀ x i, i ∈ R x ↔ i ∈ C ∧ G.Adj x i)
    (cl : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → G.Adj i j)
    (x : Fin n) (sz : (R x).card = 7)
    (y : Fin n) (hy : y ∈ C) :
    (R x ∩ R y).card = if G.Adj x y then 6 else 7 := by
  have e : R x ∩ R y = (R x).erase y := by
    ext i
    rw [Finset.mem_inter, Finset.mem_erase]
    constructor
    · intro h
      exact ⟨Ne.symm ((hr y i).mp h.2).2.ne, h.1⟩
    · intro h
      have hi := ((hr x i).mp h.2).1
      exact ⟨h.2, (hr y i).mpr ⟨hi, cl y hy i hi (Ne.symm h.1)⟩⟩
  rw [e]
  by_cases g : G.Adj x y
  · rw [if_pos g, Finset.card_erase_of_mem ((hr x y).mpr ⟨hy, g⟩), sz]
  · have h : y ∉ R x := fun h => g ((hr x y).mp h).2
    rw [if_neg g, Finset.erase_eq_of_notMem h, sz]

lemma trace_scores (hs : ∀ f, S f = ((List.finRange n).map f).sum)
    (ha : ∀ x y, A x y = if G.Adj x y then 1 else 0)
    (hn : n = 256) (hd : ∀ x, S (A x) = 120)
    (hp : ∀ x y, S (fun i => A x i * A y i) =
      64 * (if y = x then 1 else 0) + 56)
    (st : Stable3WL G) (hf : ∀ i, F i = if i ∈ C then 1 else 0)
    (hc : C.card = 16) (cl : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → G.Adj i j)
    (hr : ∀ x i, i ∈ R x ↔ i ∈ C ∧ G.Adj x i)
    (x : Fin n) (hx : x ∉ C) (sz : (R x).card = 7)
    (hl : ∀ y, y ∈ L x ↔ y ∉ C ∧ (R x ∩ R y).card = 0)
    (non : ∀ y, y ∉ C → x ≠ y → ¬G.Adj x y → (R x ∩ R y).card = 3)
    (no1 : ∀ y, y ∉ C → x ≠ y → (R x ∩ R y).card ≠ 1) :
    7 ≤ (L x).card ∧
    ((L x).card ≤ 8 → (∀ y, y ∉ C → x ≠ y → (R x ∩ R y).card ≠ 5) →
      (L x).card = 8 ∧ ∀ y, y ∉ C → x ≠ y → G.Adj x y →
        (R x ∩ R y).card = 0 ∨ (R x ∩ R y).card = 2 ∨ (R x ∩ R y).card = 4 ∨
          (R x ∩ R y).card = 6) := by
  let D := fun i => if i ∈ R x then (1 : ℤ) else 0
  let T := fun i => ((R x ∩ R i).card : ℤ)
  let P := fun i => (2 - T i) * (4 - T i) * (6 - T i)
  let Q := fun i => T i * (T i - 2) * (T i - 4)
  have hD : ∀ i, D i = if i ∈ R x then 1 else 0 := fun _ => rfl
  have ht (z : Fin n) : T z = S (fun i => A z i * D i) := by
    symm
    apply total_indicator hs (R x ∩ R z)
    intro i
    by_cases a : G.Adj x i <;> by_cases b : G.Adj z i <;> simp [D, ha, hr, a, b]
  have hw : S D = 7 := by rw [total_indicator hs _ _ hD, sz]; rfl
  have hw' : S F = 16 := by rw [total_indicator hs _ _ hf, hc]; rfl
  have hcl (i : Fin n) (hi : i ∈ R x) (j : Fin n) (hj : j ∈ R x) (ne : i ≠ j) :
      G.Adj i j := cl i ((hr x i).mp hi).1 j ((hr x j).mp hj).1 ne
  obtain ⟨h1, _, h2⟩ := dense_moments hs ha hd hp ht (set_square hD)
  rw [hw] at h1 h2
  have h3 := trace_third hs ha hn hd hp st hD sz hcl ht
  obtain ⟨sumP, sumQ⟩ := polynomial_totals (P := P) (Q := Q) hs hn h1 h2 h3
    (fun _ => rfl) (fun _ => rfl)
  have hfx : S (fun i => A x i * F i) = 7 := by rw [trace_indicator hs ha hf hr, sz]; rfl
  let p := fun i => P i + 3 - 3 * A x i + 12 * (if i = x then 1 else 0) + 12 * F i -
    12 * (A x i * F i)
  let q := fun i => 5 * P i - Q i + 12 - 12 * A x i + 168 * (if i = x then 1 else 0) +
    168 * F i - 120 * (A x i * F i)
  obtain ⟨sp, sq⟩ := score_totals hs hn hw' x (hd x) hfx sumP sumQ
  have ext (y : Fin n) (hy : y ∉ C) (h : x ≠ y) (g : G.Adj x y) :
      p y = P y ∧ q y = 5 * P y - Q y := by
    simp [p, q, ha, hf, hy, Ne.symm h, g]
  have out (y : Fin n) (hy : ¬(y ∉ C ∧ x ≠ y ∧ G.Adj x y)) :
      p y = 0 ∧ q y = 0 := by
    by_cases e : y = x
    · subst y
      simp [p, q, P, Q, T, sz, ha, hf, hx]
    by_cases g : y ∈ C
    · have h := trace_inside hr cl x sz y g
      by_cases w : G.Adj x y <;> simp [p, q, P, Q, T, h, ha, hf, g, e, w]
    · have w : ¬G.Adj x y := fun a => hy ⟨g, Ne.symm e, a⟩
      simp [p, q, P, Q, T, non y g (Ne.symm e) w, ha, hf, g, e, w]
  have sc (y : Fin n) (hy : y ∉ C) (ne : x ≠ y) :=
    score_small (T y) (by dsimp [T]; omega) (by
      have h := no1 y hy ne
      dsimp [T]; omega) (by
      have h := Finset.card_le_card (Finset.inter_subset_left (s₁ := R x) (s₂ := R y))
      dsimp [T]; omega)
  have mem (y : Fin n) (hy : y ∉ C) : y ∈ L x ↔ T y = 0 := by simp [hl, hy, T]
  apply score_result hs x p q sp sq
  · intro y
    by_cases h : y ∉ C ∧ x ≠ y ∧ G.Adj x y
    · rw [(ext y h.1 h.2.1 h.2.2).2]
      simpa only [mem y h.1] using (sc y h.1 h.2.1).1
    · rw [(out y h).2]
      split <;> omega
  · intro y hy ne g
    by_cases h : p y = 48 * (if y ∈ L x then 1 else 0)
    · rw [(ext y hy ne g).1] at h
      have v := (sc y hy ne).2.2 (by simpa only [mem y hy] using h)
      dsimp only [T] at v
      omega
    · exact .inr (.inr (.inr (.inr h)))
  · intro y h
    by_cases e : y ∉ C ∧ x ≠ y ∧ G.Adj x y
    · rw [(ext y e.1 e.2.1 e.2.2).1]
      have no : T y ≠ 5 := by
        have v := h e.1 e.2.1
        dsimp [T]; omega
      simpa only [mem y e.1] using (sc y e.1 e.2.1).2.1 no
    · rw [(out y e).1]
      split <;> omega

end TraceBounds

section Stars

variable {V : Type} [DecidableEq V] {L J : Finset V} {E : V → Finset V}

lemma disjoint_capacity (L : Finset V) (W : V → Finset V) (J : Finset V) (k : ℕ)
    (hs : ∀ y ∈ L, W y ⊆ J) (hw : ∀ y ∈ L, (W y).card = k)
    (hd : ∀ y ∈ L, ∀ z ∈ L, y ≠ z → Disjoint (W y) (W z)) :
    k * L.card ≤ J.card := by
  induction L using Finset.induction_on generalizing J with
  | empty => simp
  | @insert a L ha ih =>
    have h (x : V) (hx : x ∈ L) : x ∈ insert a L := Finset.mem_insert.mpr (.inr hx)
    have hm := Finset.mem_insert_self a L
    have e (y : V) (hy : y ∈ L) : W y ⊆ J \ W a := by
      intro i hi
      have ne : y ≠ a := fun q => ha (q ▸ hy)
      exact Finset.mem_sdiff.mpr ⟨hs y (h y hy) hi,
        Finset.disjoint_left.mp (hd y (h y hy) a hm ne) hi⟩
    have g := ih _ e (fun y hy => hw y (h y hy))
      (fun y hy z hz => hd y (h y hy) z (h z hz))
    have le := Finset.card_le_card (hs a hm)
    rw [Finset.card_sdiff_of_subset (hs a hm), hw a hm] at g
    rw [hw a hm] at le
    rw [Finset.card_insert_of_notMem ha, Nat.mul_add, Nat.mul_one]
    omega

lemma pair_from_member (T : Finset V) (ht : T.card = 2) {a : V} (ha : a ∈ T) :
    ∃ b, a ≠ b ∧ T = {a, b} := by
  obtain ⟨i, j, hij, he⟩ := Finset.card_eq_two.mp ht
  rw [he] at ha
  rcases Finset.mem_insert.mp ha with e | e
  · exact ⟨j, e.symm ▸ hij, by rw [e, he]⟩
  · have h := Finset.mem_singleton.mp e
    exact ⟨i, h.symm ▸ Ne.symm hij, by rw [h, he, Finset.pair_comm]⟩

lemma erase_star_disjoint (x : V)
    (hs : ∀ y ∈ L, x ∈ E y) (hw : ∀ y ∈ L, (E y).card = 2)
    (hinj : ∀ i ∈ L, ∀ j ∈ L, E i = E j → i = j)
    (y : V) (hy : y ∈ L) (z : V) (hz : z ∈ L) (h : y ≠ z) :
    Disjoint ((E y).erase x) ((E z).erase x) := by
  apply Finset.disjoint_left.mpr
  intro u hu hv
  obtain ⟨a, hat⟩ := Finset.mem_erase.mp hu
  have sub (i : V) (hi : i ∈ L) (hg : u ∈ E i) : ({u,x} : Finset V) = E i := by
    apply Finset.eq_of_subset_of_card_le
    · intro j hj
      rcases Finset.mem_insert.mp hj with t | t
      · exact t.symm ▸ hg
      · exact (Finset.mem_singleton.mp t).symm ▸ hs i hi
    · simp [hw i hi, a]
  exact h (hinj y hy z hz ((sub y hy hat).symm.trans (sub z hz (Finset.mem_erase.mp hv).2)))

lemma star_capacity (x : V)
    (hs : ∀ y ∈ L, x ∈ E y) (hw : ∀ y ∈ L, (E y).card = 2)
    (hinj : ∀ i ∈ L, ∀ j ∈ L, E i = E j → i = j)
    (K : Finset V) (he : ∀ i ∈ L, (E i).erase x ⊆ K) : L.card ≤ K.card := by
  have h (i : V) (hi : i ∈ L) : ((E i).erase x).card = 1 := by
    rw [Finset.card_erase_of_mem (hs i hi), hw i hi]
  simpa only [Nat.one_mul] using disjoint_capacity L (fun i => (E i).erase x) K 1 he h
    (erase_star_disjoint x hs hw hinj)

lemma meet_vertex {A B : Finset V} (h : ¬Disjoint A B) : ∃ x, x ∈ A ∧ x ∈ B := by
  by_contra bad
  exact h (Finset.disjoint_left.mpr (fun {x} a b => bad ⟨x,a,b⟩))

lemma many_edges_meet (hL : 7 ≤ L.card) (hJ : J.card = 9)
    (hs : ∀ y ∈ L, E y ⊆ J) (hw : ∀ y ∈ L, (E y).card = 2) :
    ∃ y ∈ L, ∃ z ∈ L, y ≠ z ∧ ¬Disjoint (E y) (E z) := by
  by_contra bad
  have h := disjoint_capacity L E J 2 hs hw
    (fun y hy z hz ne => Classical.byContradiction (fun d => bad ⟨y,hy,z,hz,ne,d⟩))
  omega

lemma hit_triangle (a b c : V) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (U : Finset V) (hw : U.card = 2)
    (e : ¬Disjoint U {a,b}) (f : ¬Disjoint U {a,c}) (g : ¬Disjoint U {b,c}) :
    U = {a,b} ∨ U = {a,c} ∨ U = {b,c} := by
  obtain ⟨i, j, h, hij⟩ := Finset.card_eq_two.mp hw
  obtain ⟨u, hu, eu⟩ := meet_vertex e
  obtain ⟨v, hv, ev⟩ := meet_vertex f
  obtain ⟨w, hw', ew⟩ := meet_vertex g
  have eq := Finset.pair_comm i j
  subst U
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv hw' eu ev ew
  grind only

lemma intersecting_star (hL : 7 ≤ L.card) (hJ : J.card = 9)
    (hs : ∀ y ∈ L, E y ⊆ J) (hw : ∀ y ∈ L, (E y).card = 2)
    (hinj : ∀ i ∈ L, ∀ j ∈ L, E i = E j → i = j)
    (meet : ∀ i ∈ L, ∀ j ∈ L, i ≠ j → ¬Disjoint (E i) (E j)) :
    ∃ a ∈ J, ∀ i ∈ L, a ∈ E i := by
  obtain ⟨i, hi, j, hj, ne, h⟩ := many_edges_meet hL hJ hs hw
  obtain ⟨a, u, v⟩ := meet_vertex h
  obtain ⟨b, ab, eb⟩ := pair_from_member (E i) (hw i hi) u
  obtain ⟨c, ac, ec⟩ := pair_from_member (E j) (hw j hj) v
  have bc : b ≠ c := by
    intro e
    apply ne
    apply hinj i hi j hj
    rw [eb, ec, e]
  have allmeet (t : V) (ht : t ∈ L) (w : V) (hw' : w ∈ L) : ¬Disjoint (E t) (E w) := by
    by_cases e : t = w
    · subst w
      intro d
      have h0 : (E t).card = 0 := by
        rw [Finset.card_eq_zero]
        simpa using Finset.disjoint_iff_inter_eq_empty.mp d
      rw [hw t ht] at h0
      omega
    exact meet t ht w hw' e
  refine ⟨a, hs i hi u, ?_⟩
  intro k hk
  by_contra nka
  have ek : E k = {b,c} := by
    obtain ⟨y, hy, hy'⟩ := meet_vertex (allmeet k hk i hi)
    obtain ⟨z, hz, hz'⟩ := meet_vertex (allmeet k hk j hj)
    rw [eb, Finset.mem_insert, Finset.mem_singleton] at hy'
    rw [ec, Finset.mem_insert, Finset.mem_singleton] at hz'
    have yb := hy'.resolve_left (fun e => nka (e ▸ hy))
    have zc := hz'.resolve_left (fun e => nka (e ▸ hz))
    subst y; subst z
    apply Eq.symm
    apply Finset.eq_of_subset_of_card_le
    · intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with e | e <;> subst t <;> assumption
    · simp [hw k hk, bc]
  have bound : L ⊆ ({i,j,k} : Finset V) := by
    intro t ht
    have e := allmeet t ht i hi
    have f := allmeet t ht j hj
    have g := allmeet t ht k hk
    rw [eb] at e
    rw [ec] at f
    rw [ek] at g
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hit_triangle a b c ab ac bc _ (hw t ht) e f g with z | z | z
    · exact .inl (hinj _ ht _ hi (z.trans eb.symm))
    · exact .inr (.inl (hinj _ ht _ hj (z.trans ec.symm)))
    · exact .inr (.inr (hinj _ ht _ hk (z.trans ek.symm)))
  have le := Finset.card_le_card bound
  have ki : k ≠ i := by intro e; subst k; exact nka u
  have kj : k ≠ j := by intro e; subst k; exact nka v
  simp [ne, Ne.symm ki, Ne.symm kj] at le
  omega

end Stars

section StarSizes

variable {V : Type} [DecidableEq V] {L J : Finset V} {E : V → Finset V}

lemma star_le_eight (hJ : J.card = 9) (hs : ∀ y ∈ L, E y ⊆ J)
    (hw : ∀ y ∈ L, (E y).card = 2)
    (hinj : ∀ i ∈ L, ∀ j ∈ L, E i = E j → i = j)
    {a : V} (ha : a ∈ J) (h : ∀ i ∈ L, a ∈ E i) : L.card ≤ 8 := by
  have le := star_capacity a h hw hinj (J.erase a) (by
    intro i hi x hx
    obtain ⟨e,g⟩ := Finset.mem_erase.mp hx
    exact Finset.mem_erase.mpr ⟨e,hs i hi g⟩)
  rw [Finset.card_erase_of_mem ha, hJ] at le
  exact le

lemma star_hits_all (hJ : J.card = 9) (hl : L.card = 8) (hs : ∀ y ∈ L, E y ⊆ J)
    (hw : ∀ y ∈ L, (E y).card = 2)
    (hinj : ∀ i ∈ L, ∀ j ∈ L, E i = E j → i = j)
    {a : V} (ha : a ∈ J) (h : ∀ i ∈ L, a ∈ E i)
    (b : V) (hb : b ∈ J) (eb : b ≠ a) : ∃ i ∈ L, E i = {a,b} := by
  by_contra bad
  have le := star_capacity a h hw hinj ((J.erase a).erase b) (by
    intro i hi x hx
    obtain ⟨e,g⟩ := Finset.mem_erase.mp hx
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨e,hs i hi g⟩⟩
    intro q
    subst x
    apply bad
    refine ⟨i,hi,Eq.symm (Finset.eq_of_subset_of_card_le ?_ ?_)⟩
    · intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with f | f <;> subst t
      · exact h _ hi
      · exact g
    · simp [hw i hi, Ne.symm eb])
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨eb,hb⟩), Finset.card_erase_of_mem ha,
    hJ, hl] at le
  omega

lemma two_or_none (B K : Finset V) (h1 : B.card = 2) (h2 : K.card = 2)
    (h : (K \ B).card ≠ 1) : B = K ∨ Disjoint K B := by
  have eq := Finset.card_sdiff_add_card_inter K B
  by_cases he : (K ∩ B).card = 0
  · exact .inr (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp he))
  have hK := Finset.eq_of_subset_of_card_le
    (Finset.inter_subset_left (s₁ := K) (s₂ := B)) (by omega)
  have hB := Finset.eq_of_subset_of_card_le
    (Finset.inter_subset_right (s₁ := K) (s₂ := B)) (by omega)
  exact .inl (hB.symm.trans hK)

lemma star_forbids_two (hJ : J.card = 9) (hl : 7 ≤ L.card) (hs : ∀ y ∈ L, E y ⊆ J)
    (hw : ∀ y ∈ L, (E y).card = 2)
    (hinj : ∀ i ∈ L, ∀ j ∈ L, E i = E j → i = j)
    {a : V} (ha : a ∈ J) (h : ∀ i ∈ L, a ∈ E i)
    (K : Finset V) (hk : K ⊆ J) (sz : K.card = 2)
    (hd : ∀ i ∈ L, (K \ E i).card ≠ 1) : False := by
  have alts (i : V) (hi : i ∈ L) := two_or_none (E i) K (hw i hi) sz (hd i hi)
  by_cases e : a ∈ K
  · have he (i : V) (hi : i ∈ L) : E i = K :=
      (alts i hi).resolve_right (fun d => Finset.disjoint_left.mp d e (h i hi))
    have bound : L.card ≤ 1 :=
      Finset.card_le_one.mpr (fun i hi j hj => hinj i hi j hj ((he i hi).trans (he j hj).symm))
    omega
  · have kh : K ⊆ J.erase a := by
      intro x hx
      exact Finset.mem_erase.mpr ⟨fun t => e (t ▸ hx), hk hx⟩
    have le := star_capacity a h hw hinj (J.erase a \ K) (by
      intro i hi x hx
      obtain ⟨ne,he⟩ := Finset.mem_erase.mp hx
      have d := (alts i hi).resolve_left (fun q => e (q ▸ h i hi))
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨ne, hs i hi he⟩,
        fun q => Finset.disjoint_left.mp d q he⟩)
    rw [Finset.card_sdiff_of_subset kh, Finset.card_erase_of_mem ha, hJ, sz] at le
    omega

lemma complementary_edges (J A B : Finset V) (hj : J.card = 9)
    (ha : A ⊆ J) (hb : B ⊆ J) (sa : A.card = 7) (sb : B.card = 7) :
    (A ∩ B).card = 5 + ((J \ A) ∩ (J \ B)).card := by
  have he : (J \ A) ∩ (J \ B) = J \ (A ∪ B) := by
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union]
    grind only
  have sub : A ∪ B ⊆ J :=
    fun x hx => (Finset.mem_union.mp hx).elim (fun h => ha h) (fun h => hb h)
  have h1 := Finset.card_inter_add_card_union A B
  have h2 := Finset.card_le_card sub
  rw [he, Finset.card_sdiff_of_subset sub]
  omega

lemma two_overlap (X Y : Finset V) (hx : X.card = 2) (hy : Y.card = 2)
    (ne : X ≠ Y) (meet : ¬Disjoint X Y) : (X ∩ Y).card = 1 := by
  have hpos : (X ∩ Y).card ≠ 0 :=
    fun e => meet (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp e))
  by_contra h
  have ha := Finset.eq_of_subset_of_card_le
    (Finset.inter_subset_left (s₁ := X) (s₂ := Y)) (by omega)
  have hb := Finset.eq_of_subset_of_card_le
    (Finset.inter_subset_right (s₁ := X) (s₂ := Y)) (by omega)
  exact ne (ha.symm.trans hb)

end StarSizes

section TraceStars

variable {V : Type} [DecidableEq V] {C : Finset V} {R L : V → Finset V}

lemma trace_complement {J X Y : Finset V} (hy : Y ⊆ J) (h : (X ∩ Y).card = 0) :
    J \ (X ∪ Y) = (J \ X) \ Y ∧ Y ⊆ J \ X := by
  have d := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp h)
  constructor
  · ext i
    simp only [Finset.mem_sdiff, Finset.mem_union]
    grind only
  · intro i hi
    exact Finset.mem_sdiff.mpr ⟨hy hi, fun e => Finset.disjoint_left.mp d e hi⟩

lemma trace_extras {J X Y Z : Finset V} (hz : Z ⊆ J) (h : (X ∩ Y).card = 0) :
    (Z \ X) \ (J \ (X ∪ Y)) = Z ∩ Y := by
  have d := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp h)
  ext i
  have v : i ∈ Z → i ∈ J := fun e => hz e
  have w : i ∈ X → i ∉ Y := fun e => Finset.disjoint_left.mp d e
  simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
  grind only

lemma missing_pair_size (hc : C.card = 16)
    (sub : ∀ x, R x ⊆ C) (sz : ∀ x, x ∉ C → (R x).card = 7)
    (hl : ∀ x y, y ∈ L x ↔ y ∉ C ∧ (R x ∩ R y).card = 0)
    (x : V) (hx : x ∉ C) (y : V) (hy : y ∈ L x) :
    (C \ (R x ∪ R y)).card = 2 := by
  obtain ⟨h, he⟩ := (hl x y).mp hy
  obtain ⟨e, s⟩ := trace_complement (sub y) he
  rw [e, Finset.card_sdiff_of_subset s, Finset.card_sdiff_of_subset (sub x), hc, sz x hx, sz y h]

lemma missing_pair_subset (C X Y : Finset V) : C \ (X ∪ Y) ⊆ C \ X := by
  intro i hi
  obtain ⟨h, e⟩ := Finset.mem_sdiff.mp hi
  exact Finset.mem_sdiff.mpr ⟨h, fun x => e (Finset.mem_union.mpr (.inl x))⟩

lemma center_from_six (sub : ∀ x, R x ⊆ C) (sz : ∀ x, x ∉ C → (R x).card = 7)
    (hl : ∀ x y, y ∈ L x ↔ y ∉ C ∧ (R x ∩ R y).card = 0)
    (no1 : ∀ x, x ∉ C → ∀ y, y ∉ C → (R x ∩ R y).card ≠ 1)
    (x z : V) (hz : z ∉ C) (he : (R x ∩ R z).card = 6) :
    ∃ a ∈ C \ R x, ∀ y ∈ L x, a ∈ C \ (R x ∪ R y) := by
  have eq := Finset.card_sdiff_add_card_inter (R z) (R x)
  rw [Finset.inter_comm, he, sz z hz] at eq
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (show (R z \ R x).card = 1 by omega)
  have u : a ∈ R z \ R x := by simp [ha]
  obtain ⟨h, h'⟩ := Finset.mem_sdiff.mp u
  refine ⟨a, Finset.mem_sdiff.mpr ⟨sub z h, h'⟩, ?_⟩
  intro y hy
  obtain ⟨hny, d⟩ := (hl x y).mp hy
  by_contra bad
  apply no1 z hz y hny
  rw [← trace_extras (sub z) d, ha]
  have e : ({a} : Finset V) \ (C \ (R x ∪ R y)) = {a} := by
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_singleton] at bad ⊢
    grind only
  rw [e, Finset.card_singleton]

lemma no_five_at_center (hc : C.card = 16)
    (sub : ∀ x, R x ⊆ C) (sz : ∀ x, x ∉ C → (R x).card = 7)
    (hl : ∀ x y, y ∈ L x ↔ y ∉ C ∧ (R x ∩ R y).card = 0)
    (no1 : ∀ x, x ∉ C → ∀ y, y ∉ C → (R x ∩ R y).card ≠ 1)
    (x : V) (hx : x ∉ C) (lo : 7 ≤ (L x).card)
    (inj : ∀ i ∈ L x, ∀ j ∈ L x, C \ (R x ∪ R i) = C \ (R x ∪ R j) → i = j)
    (a : V) (ha : a ∈ C \ R x) (h : ∀ i ∈ L x, a ∈ C \ (R x ∪ R i))
    (z : V) (hz : z ∉ C) : (R x ∩ R z).card ≠ 5 := by
  intro e
  have hj : (C \ R x).card = 9 := by rw [Finset.card_sdiff_of_subset (sub x), hc, sz x hx]
  have hk : R z \ R x ⊆ C \ R x := by
    intro v hv
    exact Finset.mem_sdiff.mpr ⟨sub z (Finset.mem_sdiff.mp hv).1, (Finset.mem_sdiff.mp hv).2⟩
  have eq := Finset.card_sdiff_add_card_inter (R z) (R x)
  rw [Finset.inter_comm, e, sz z hz] at eq
  apply star_forbids_two (E := fun y => C \ (R x ∪ R y)) hj lo
    (fun i _ => missing_pair_subset C (R x) (R i)) (missing_pair_size hc sub sz hl x hx)
    inj ha h (R z \ R x) hk (by omega)
  intro i hi
  obtain ⟨hni,d⟩ := (hl x i).mp hi
  rw [trace_extras (sub z) d]
  exact no1 z hz i hni

lemma traces_form_star (hc : C.card = 16)
    (sub : ∀ x, R x ⊆ C) (sz : ∀ x, x ∉ C → (R x).card = 7)
    (hl : ∀ x y, y ∈ L x ↔ y ∉ C ∧ (R x ∩ R y).card = 0)
    (no1 : ∀ x, x ∉ C → ∀ y, y ∉ C → (R x ∩ R y).card ≠ 1)
    (lo : ∀ x, x ∉ C → 7 ≤ (L x).card)
    (inj : ∀ x, x ∉ C → ∀ i ∈ L x, ∀ j ∈ L x, C \ (R x ∪ R i) = C \ (R x ∪ R j) → i = j)
    (x : V) (hx : x ∉ C) :
    ∃ a ∈ C \ R x, ∀ i ∈ L x, a ∈ C \ (R x ∪ R i) := by
  have hj : (C \ R x).card = 9 := by rw [Finset.card_sdiff_of_subset (sub x), hc, sz x hx]
  let E := fun i => C \ (R x ∪ R i)
  have subE (i : V) (_ : i ∈ L x) : E i ⊆ C \ R x := missing_pair_subset C _ _
  have w := missing_pair_size hc sub sz hl x hx
  have count (i : V) (hi : i ∈ L x) (j : V) (hj' : j ∈ L x) :
      (R i ∩ R j).card = 5 + (E i ∩ E j).card := by
    obtain ⟨iout, ie⟩ := (hl x i).mp hi
    obtain ⟨jout, je⟩ := (hl x j).mp hj'
    obtain ⟨ei, si⟩ := trace_complement (sub i) ie
    obtain ⟨ej, sj⟩ := trace_complement (sub j) je
    dsimp only [E]
    rw [ei, ej]
    exact complementary_edges _ _ _ hj si sj (sz i iout) (sz j jout)
  have spread (i : V) (hi : i ∈ L x) (j : V) (hj' : j ∈ L x)
      (ne : i ≠ j) (m : ¬Disjoint (E i) (E j)) :
      ∀ k ∈ L x, ¬Disjoint (E i) (E k) := by
    have iout := ((hl x i).mp hi).1
    have jout := ((hl x j).mp hj').1
    have hne : E i ≠ E j := fun e => ne (inj x hx i hi j hj' e)
    have e := count i hi j hj'
    rw [two_overlap _ _ (w i hi) (w j hj') hne m] at e
    obtain ⟨a,ha,h⟩ := center_from_six sub sz hl no1 i j jout e
    intro k hk ek
    have he := count i hi k hk
    rw [Finset.disjoint_iff_inter_eq_empty.mp ek, Finset.card_empty] at he
    exact no_five_at_center hc sub sz hl no1 i iout (lo i iout) (inj i iout)
      a ha h k ((hl x k).mp hk).1 he
  obtain ⟨u,hu,v,hv,ne,hit⟩ := many_edges_meet (lo x hx) hj subE w
  have h := spread u hu v hv ne hit
  apply intersecting_star (lo x hx) hj subE w (inj x hx)
  intro i hi j hj' _
  by_cases e : i = u
  · subst i
    exact h j hj'
  · exact spread i hi u hu e (fun t => h i hi t.symm) j hj'

end TraceStars

section TraceHalves

variable {V : Type} [DecidableEq V] {C : Finset V} {R L B : V → Finset V} {p : V → V}

lemma star_leaf (hc : C.card = 16)
    (sub : ∀ x, R x ⊆ C) (sz : ∀ x, x ∉ C → (R x).card = 7)
    (hl : ∀ x y, y ∈ L x ↔ y ∉ C ∧ (R x ∩ R y).card = 0)
    (deg : ∀ x, x ∉ C → (L x).card = 8)
    (inj : ∀ x, x ∉ C → ∀ i ∈ L x, ∀ j ∈ L x, C \ (R x ∪ R i) = C \ (R x ∪ R j) → i = j)
    (cp : ∀ x, x ∉ C → p x ∈ C \ R x)
    (star : ∀ x, x ∉ C → ∀ i ∈ L x, p x ∈ C \ (R x ∪ R i))
    (x : V) (hx : x ∉ C) (b : V) (hb : b ∈ C \ R x) (ne : b ≠ p x) :
    ∃ y ∈ L x, C \ (R x ∪ R y) = {p x, b} := by
  have hJ : (C \ R x).card = 9 := by rw [Finset.card_sdiff_of_subset (sub x), hc, sz x hx]
  exact star_hits_all (E := fun y => C \ (R x ∪ R y)) hJ (deg x hx)
    (fun i _ => missing_pair_subset C (R x) (R i)) (missing_pair_size hc sub sz hl x hx)
    (inj x hx) (cp x hx) (star x hx) _ hb ne

lemma separate_centers
    (sub : ∀ x, R x ⊆ C) (sz : ∀ x, x ∉ C → (R x).card = 7)
    (hl : ∀ x y, y ∈ L x ↔ y ∉ C ∧ (R x ∩ R y).card = 0)
    (no1 : ∀ x, x ∉ C → ∀ y, y ∉ C → (R x ∩ R y).card ≠ 1)
    (leaf : ∀ x, x ∉ C → ∀ b ∈ C \ R x, b ≠ p x →
      ∃ y ∈ L x, C \ (R x ∪ R y) = {p x, b})
    (x y b : V) (hx : x ∉ C) (hy : y ∈ L x)
    (ne : p x ≠ b) (e : C \ (R x ∪ R y) = {p x,b}) : p y ≠ p x := by
  intro q
  obtain ⟨ey, zy⟩ := (hl x y).mp hy
  have ec : p x ∈ C \ (R x ∪ R y) := by simp [e]
  have eb : b ∈ C \ (R x ∪ R y) := by simp [e]
  have ep := Finset.mem_sdiff.mp ec
  have ep' := Finset.mem_sdiff.mp eb
  have dyx : (R y ∩ R x).card = 0 := by rw [Finset.inter_comm, zy]
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < (R y).card by rw [sz y ey]; omega)
  obtain ⟨d,hd⟩ := Finset.card_pos.mp (show 0 < (R x).card by rw [sz x hx]; omega)
  obtain ⟨z,hz,ez⟩ := leaf x hx a ((trace_complement (sub y) zy).2 ha)
    (by intro t; exact ep.2 (Finset.mem_union.mpr (.inr (t ▸ ha))))
  obtain ⟨w,hw,ew⟩ := leaf y ey d ((trace_complement (sub x) dyx).2 hd)
    (by rw [q]; intro t; exact ep.2 (Finset.mem_union.mpr (.inl (t ▸ hd))))
  rw [q] at ew
  obtain ⟨nz,gz⟩ := (hl x z).mp hz
  obtain ⟨nw,gw⟩ := (hl y w).mp hw
  apply no1 z nz w nw
  have eq : R z ∩ R w = {b} := by
    ext i
    rw [Finset.mem_inter, Finset.mem_singleton]
    constructor
    · rintro ⟨iz,iw⟩
      have eu : i ∈ C \ (R x ∪ R y) := by
        have dx := (Finset.mem_sdiff.mp ((trace_complement (sub z) gz).2 iz)).2
        have dy := (Finset.mem_sdiff.mp ((trace_complement (sub w) gw).2 iw)).2
        exact Finset.mem_sdiff.mpr ⟨sub z iz,by simp [dx,dy]⟩
      rw [e, Finset.mem_insert, Finset.mem_singleton] at eu
      rcases eu with eg | eg
      · subst i
        have pz : p x ∈ C \ (R x ∪ R z) := by simp [ez]
        exact ((Finset.mem_sdiff.mp pz).2 (Finset.mem_union.mpr (.inr iz))).elim
      · exact eg
    · intro ib
      subst i
      have na : b ≠ a := fun t => ep'.2 (Finset.mem_union.mpr (.inr (t.symm ▸ ha)))
      have nd : b ≠ d := fun t => ep'.2 (Finset.mem_union.mpr (.inl (t.symm ▸ hd)))
      have ebx : b ∉ R x := fun g => ep'.2 (Finset.mem_union.mpr (.inl g))
      have eby : b ∉ R y := fun g => ep'.2 (Finset.mem_union.mpr (.inr g))
      constructor
      · by_contra g
        have t : b ∈ C \ (R x ∪ R z) := Finset.mem_sdiff.mpr ⟨ep'.1,by simp [ebx,g]⟩
        simp [ez, Ne.symm ne, na] at t
      · by_contra g
        have t : b ∈ C \ (R y ∪ R w) := Finset.mem_sdiff.mpr ⟨ep'.1,by simp [eby,g]⟩
        simp [ew, Ne.symm ne, nd] at t
  rw [eq, Finset.card_singleton]

lemma opposite_halves (hc : C.card = 16)
    (sub : ∀ x, R x ⊆ C) (sz : ∀ x, x ∉ C → (R x).card = 7)
    (hl : ∀ x y, y ∈ L x ↔ y ∉ C ∧ (R x ∩ R y).card = 0)
    (no1 : ∀ x, x ∉ C → ∀ y, y ∉ C → (R x ∩ R y).card ≠ 1)
    (cp : ∀ x, x ∉ C → p x ∈ C \ R x)
    (star : ∀ x, x ∉ C → ∀ i ∈ L x, p x ∈ C \ (R x ∪ R i))
    (leaf : ∀ x, x ∉ C → ∀ b ∈ C \ R x, b ≠ p x →
      ∃ y ∈ L x, C \ (R x ∪ R y) = {p x, b})
    (hB : ∀ x, B x = insert (p x) (R x))
    (x y : V) (hx : x ∉ C) (hy : y ∈ L x) :
    B y = C \ B x ∧ C \ (R x ∪ R y) = {p x,p y} := by
  obtain ⟨ey, zy⟩ := (hl x y).mp hy
  have hx' : x ∈ L y := (hl y x).mpr ⟨hx, by rw [Finset.inter_comm, zy]⟩
  have hm := star y ey x hx'
  rw [Finset.union_comm] at hm
  obtain ⟨b,ne,e⟩ := pair_from_member _ (missing_pair_size hc sub sz hl x hx y hy) (star x hx y hy)
  have he := separate_centers sub sz hl no1 leaf x y b hx hy ne e
  rw [e, Finset.mem_insert, Finset.mem_singleton] at hm
  have eq := hm.resolve_left he
  rw [← eq] at e
  refine ⟨?_,e⟩
  ext i
  have ep := Finset.mem_sdiff.mp (cp x hx)
  have ed := Finset.mem_sdiff.mp (cp y ey)
  have g : i ∈ C \ (R x ∪ R y) ↔ i ∈ ({p x,p y} : Finset V) := by rw [e]
  have u : i ∈ R y → i ∈ C \ R x := fun h => (trace_complement (sub y) zy).2 h
  have t := Finset.mem_sdiff.mp (star x hx y hy)
  simp only [hB, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_union] at g u t ⊢
  grind only

end TraceHalves

section HalfLifts

variable {V : Type} [DecidableEq V] {C : Finset V} {R L B : V → Finset V} {p : V → V}

lemma half_subset (sub : ∀ x, R x ⊆ C)
    (cp : ∀ x, x ∉ C → p x ∈ C \ R x)
    (hB : ∀ x, B x = insert (p x) (R x)) (x : V) (hx : x ∉ C) : B x ⊆ C := by
  intro i hi
  rw [hB, Finset.mem_insert] at hi
  rcases hi with e | e
  · subst i
    exact (Finset.mem_sdiff.mp (cp x hx)).1
  exact sub x e

lemma erase_center (cp : ∀ x, x ∉ C → p x ∈ C \ R x)
    (hB : ∀ x, B x = insert (p x) (R x)) (x : V) (hx : x ∉ C) :
    (B x).erase (p x) = R x := by
  rw [hB, Finset.erase_insert (Finset.mem_sdiff.mp (cp x hx)).2]

lemma lift_opposite
    (hl : ∀ x y, y ∈ L x ↔ y ∉ C ∧ (R x ∩ R y).card = 0)
    (hB : ∀ x, B x = insert (p x) (R x))
    (leaf : ∀ x, x ∉ C → ∀ b ∈ C \ R x, b ≠ p x →
      ∃ y ∈ L x, C \ (R x ∪ R y) = {p x, b})
    (opp : ∀ x y, x ∉ C → y ∈ L x → B y = C \ B x ∧ C \ (R x ∪ R y) = {p x,p y})
    (x i : V) (hx : x ∉ C) (hi : i ∈ C \ B x) :
    ∃ z, z ∉ C ∧ p z = i ∧ B z = C \ B x := by
  have hm := hi
  simp only [Finset.mem_sdiff, hB, Finset.mem_insert, not_or] at hm
  obtain ⟨hc,ne,hn⟩ := hm
  obtain ⟨z,hz,e⟩ := leaf x hx i (Finset.mem_sdiff.mpr ⟨hc,hn⟩) ne
  obtain ⟨he,hp⟩ := opp x z hx hz
  have h : i ∈ ({p x,p z} : Finset V) := by rw [← hp,e]; simp
  rw [Finset.mem_insert, Finset.mem_singleton] at h
  exact ⟨z, ((hl x z).mp hz).1, (h.resolve_left ne).symm, he⟩

lemma lift_same
    (sub : ∀ x, x ∉ C → B x ⊆ C)
    (hl : ∀ x y, y ∈ L x ↔ y ∉ C ∧ (R x ∩ R y).card = 0)
    (lo : ∀ x, x ∉ C → 7 ≤ (L x).card)
    (opp : ∀ x y, x ∉ C → y ∈ L x → B y = C \ B x ∧ C \ (R x ∪ R y) = {p x,p y})
    (liftO : ∀ x i, x ∉ C → i ∈ C \ B x → ∃ z, z ∉ C ∧ p z = i ∧ B z = C \ B x)
    (x i : V) (hx : x ∉ C) (hi : i ∈ B x) :
    ∃ z, z ∉ C ∧ p z = i ∧ B z = B x := by
  have h := lo x hx
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < (L x).card by omega)
  have e : C \ B y = B x := by
    rw [(opp x y hx hy).1, Finset.sdiff_sdiff_eq_self (sub x hx)]
  have hny := ((hl x y).mp hy).1
  obtain ⟨z,hz,f,g⟩ := liftO y i hny (e.symm ▸ hi)
  exact ⟨z,hz,f,g.trans e⟩

lemma remove_another {X : Finset V} (sz : X.card = 7) (i : V) :
    ∃ j ∈ X, j ≠ i := by
  obtain ⟨a,ha,b,hb,h⟩ := Finset.one_lt_card.mp (show 1 < X.card by omega)
  by_cases e : a = i
  · exact ⟨b,hb,by rw [← e]; exact Ne.symm h⟩
  exact ⟨a,ha,e⟩

lemma halves_separate
    (sz : ∀ x, x ∉ C → (R x).card = 7)
    (hB : ∀ x, B x = insert (p x) (R x))
    (erase : ∀ x, x ∉ C → (B x).erase (p x) = R x)
    (inj : ∀ x, x ∉ C → ∀ y, y ∉ C → R x = R y → x = y)
    (liftS : ∀ x i, x ∉ C → i ∈ B x → ∃ z, z ∉ C ∧ p z = i ∧ B z = B x)
    (i j : V) (A D : Finset V)
    (ha : ∀ x, x ∈ A ↔ x ∉ C ∧ i ∈ R x) (hd : ∀ x, x ∈ D ↔ x ∈ A ∧ j ∈ R x)
    (le : D.card < (A \ D).card)
    (same : ∀ x, x ∉ C → (i ∈ B x ↔ j ∈ B x)) : False := by
  have properties (x : V) (hx : x ∈ A \ D) : x ∉ C ∧ i ∈ R x ∧ j ∉ R x ∧ p x = j := by
    obtain ⟨a,d⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨out,ix⟩ := (ha x).mp a
    have nj : j ∉ R x := fun hj => d ((hd x).mpr ⟨a,hj⟩)
    have jb := (same x out).mp (show i ∈ B x by rw [hB]; simp [ix])
    rw [hB, Finset.mem_insert] at jb
    exact ⟨out,ix,nj,(jb.resolve_right nj).symm⟩
  have possible (x : V) : ∃ y, x ∈ A \ D → y ∈ D ∧ B y = B x := by
    by_cases h : x ∈ A \ D
    · obtain ⟨out,ix,nj,q⟩ := properties x h
      obtain ⟨r,hr,ne⟩ := remove_another (sz x out) i
      have e : j ≠ r := fun eq => nj (eq.symm ▸ hr)
      obtain ⟨y,hy,ey,by'⟩ := liftS x r out (by rw [hB]; simp [hr])
      have eq : R y = (B x).erase r := by rw [← erase y hy, by', ey]
      have iy : i ∈ R y := by rw [eq, hB]; simp [ix, Ne.symm ne]
      have jy : j ∈ R y := by rw [eq, hB, q]; simp [e]
      exact ⟨y, fun _ => ⟨(hd y).mpr ⟨(ha y).mpr ⟨hy,iy⟩,jy⟩, by'⟩⟩
    exact ⟨x, fun hx => (h hx).elim⟩
  let f := fun x => Classical.choose (possible x)
  have hf (x : V) := Classical.choose_spec (possible x)
  obtain ⟨x,hx,y,hy,ne,e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (f := f) le (fun _ h => (hf _ h).1)
  have eq : B x = B y :=
    ((hf x hx).2.symm.trans (congrArg B e)).trans (hf y hy).2
  obtain ⟨ox,_,_,px⟩ := properties x hx
  obtain ⟨oy,_,_,py⟩ := properties y hy
  apply ne
  apply inj x ox y oy
  rw [← erase x ox, ← erase y oy, px, py, eq]

end HalfLifts

section HalfActions

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {C : Finset V}
  {R B : V → Finset V} {p : V → V} {D : V → V → V → V → ℤ}

lemma flip_half (hr : ∀ x i, i ∈ R x ↔ i ∈ C ∧ G.Adj x i)
    (sz : ∀ x, x ∉ C → (R x).card = 7)
    (h4 : ∀ x y a b, D x y a b ≠ 0 →
      (G.Adj x y ↔ G.Adj a b) ∧ (G.Adj x a ↔ G.Adj y b) ∧ (G.Adj y a ↔ G.Adj x b))
    (flip : ∀ x y, x ∉ C → y ∉ C → x ≠ y → (R x ∩ R y).card = 0 →
      ∀ a b, C \ (R x ∪ R y) = {a,b} → ∀ i j, D a b i j ≠ 0 → D x y i j ≠ 0)
    (a b i j : V) (hb : b ∈ C) (hi : i ∈ C) (hj : j ∈ C)
    (ne : i ≠ a) (ne' : j ≠ b) (d : D a b i j ≠ 0)
    (P : Finset V) (sub : P ⊆ C) (ha : a ∈ P) (hnb : b ∉ P)
    (one : ∃ x, x ∉ C ∧ R x = P.erase a)
    (two : ∃ y, y ∉ C ∧ R y = (C \ P).erase b) :
    ¬(i ∈ P ↔ j ∈ P) := by
  obtain ⟨x,hx,ex⟩ := one
  obtain ⟨y,hy,ey⟩ := two
  have zero : (R x ∩ R y).card = 0 := by
    apply Finset.card_eq_zero.mpr
    ext v
    simp only [ex, ey, Finset.mem_inter, Finset.mem_erase, Finset.mem_sdiff, Finset.notMem_empty]
    grind only
  have hxy : x ≠ y := by
    intro h
    rw [← h, Finset.inter_self, sz x hx] at zero
    omega
  have eq : C \ (R x ∪ R y) = {a,b} := by
    ext v
    have ca := sub ha
    simp only [ex, ey, Finset.mem_sdiff, Finset.mem_union, Finset.mem_erase,
      Finset.mem_insert, Finset.mem_singleton]
    grind only
  have e := (h4 x y i j (flip x y hx hy hxy zero a b eq i j d)).2.1
  have f := (hr x i).trans (and_iff_right hi)
  have g := (hr y j).trans (and_iff_right hj)
  have z := (f.trans e).trans g.symm
  simp only [ex, ey, Finset.mem_erase, Finset.mem_sdiff, hj, true_and] at z
  intro he
  by_cases w : j ∈ P
  · exact (z.mp ⟨ne,he.mpr w⟩).2 w
  · exact w (he.mp (z.mpr ⟨ne',w⟩).2)

lemma half_transport
    (hr : ∀ x i, i ∈ R x ↔ i ∈ C ∧ G.Adj x i)
    (sz : ∀ x, x ∉ C → (R x).card = 7)
    (h4 : ∀ x y a b, D x y a b ≠ 0 →
      (G.Adj x y ↔ G.Adj a b) ∧ (G.Adj x a ↔ G.Adj y b) ∧ (G.Adj y a ↔ G.Adj x b))
    (flip : ∀ x y, x ∉ C → y ∉ C → x ≠ y → (R x ∩ R y).card = 0 →
      ∀ a b, C \ (R x ∪ R y) = {a,b} → ∀ i j, D a b i j ≠ 0 → D x y i j ≠ 0)
    (sub : ∀ x, x ∉ C → B x ⊆ C)
    (erase : ∀ x, x ∉ C → (B x).erase (p x) = R x)
    (left : ∀ x i, x ∉ C → i ∈ B x → ∃ z, z ∉ C ∧ p z = i ∧ B z = B x)
    (right : ∀ x i, x ∉ C → i ∈ C \ B x → ∃ z, z ∉ C ∧ p z = i ∧ B z = C \ B x)
    (a b i j : V) (ha : a ∈ C) (hb : b ∈ C) (hi : i ∈ C) (hj : j ∈ C)
    (ne : i ≠ a) (ne' : j ≠ b) (d : D a b i j ≠ 0)
    (x : V) (hx : x ∉ C) (h : i ∈ B x ↔ j ∈ B x) :
    a ∈ B x ↔ b ∈ B x := by
  have sy (u : V) (hu : u ∈ B x) : ∃ y, y ∉ C ∧ R y = (B x).erase u := by
    obtain ⟨y,hy,q,t⟩ := left x u hx hu
    exact ⟨y,hy,by rw [← erase y hy, t, q]⟩
  have ty (u : V) (hu : u ∈ C \ B x) : ∃ y, y ∉ C ∧ R y = (C \ B x).erase u := by
    obtain ⟨y,hy,q,t⟩ := right x u hx hu
    exact ⟨y,hy,by rw [← erase y hy, t, q]⟩
  constructor
  · intro ea
    by_contra eb
    exact flip_half hr sz h4 flip a b i j hb hi hj ne ne' d (B x) (sub x hx) ea eb
      (sy a ea) (ty b (Finset.mem_sdiff.mpr ⟨hb,eb⟩)) h
  · intro eb
    by_contra ea
    have a' : a ∈ C \ B x := Finset.mem_sdiff.mpr ⟨ha,ea⟩
    have b' : b ∉ C \ B x := fun q => (Finset.mem_sdiff.mp q).2 eb
    have eq : C \ (C \ B x) = B x := Finset.sdiff_sdiff_eq_self (sub x hx)
    have h' : i ∈ C \ B x ↔ j ∈ C \ B x := by simp [hi,hj,h]
    exact flip_half hr sz h4 flip a b i j hb hi hj ne ne' d (C \ B x)
      (fun _ v => (Finset.mem_sdiff.mp v).1) a' b' (ty a a') (by rw [eq]; exact sy b eb) h'

lemma select_mate
    (hcl : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → G.Adj x y)
    (h4 : ∀ x y a b, D x y a b ≠ 0 →
      (G.Adj x y ↔ G.Adj a b) ∧ (G.Adj x a ↔ G.Adj y b) ∧ (G.Adj y a ↔ G.Adj x b))
    (sym : ∀ a b i j, D a b i j = D i j a b)
    (trans : ∀ a b i j, a ∈ C → b ∈ C → i ∈ C → j ∈ C → i ≠ a → j ≠ b →
      D a b i j ≠ 0 → ∀ x, x ∉ C → (i ∈ B x ↔ j ∈ B x) → (a ∈ B x ↔ b ∈ B x))
    (a b : V) (ha : a ∈ C) (hb : b ∈ C) (ne : a ≠ b)
    (ex : ∀ i ∈ C, i ≠ a → i ≠ b → ∃ j ∈ C, D a b i j ≠ 0) :
    ∀ i, ∃ j, i ∈ C → j ∈ C ∧ (i = a → j = b) ∧
      ∀ x, x ∉ C → ((i ∈ B x ↔ j ∈ B x) ↔ (a ∈ B x ↔ b ∈ B x)) := by
  intro i
  by_cases g : i ∈ C
  · by_cases h : i = a
    · subst i
      exact ⟨b,fun _ => ⟨hb, fun _ => rfl, fun _ _ => Iff.rfl⟩⟩
    by_cases e : i = b
    · subst i
      exact ⟨a, fun _ => ⟨ha,fun f => (ne f.symm).elim, fun _ _ => iff_comm⟩⟩
    obtain ⟨j,hj,d⟩ := ex i g h e
    have ej : j ≠ b := Ne.symm ((h4 a b i j d).2.1.mp (hcl a ha i g (Ne.symm h))).ne
    refine ⟨j, fun _ => ⟨hj, fun f => (h f).elim, ?_⟩⟩
    intro x hx
    exact ⟨trans a b i j ha hb g hj h ej d x hx,
      trans i j a b g hj ha hb (Ne.symm h) (Ne.symm ej) (by rw [sym]; exact d) x hx⟩
  · exact ⟨i, fun h => (g h).elim⟩

end HalfActions

section TraceAutomorphism

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {C : Finset V}
  {R B : V → Finset V} {p σ : V → V}

lemma mate_injective (a b : V)
    (prop : ∀ i ∈ C, ∀ x, x ∉ C → ((i ∈ B x ↔ σ i ∈ B x) ↔ (a ∈ B x ↔ b ∈ B x)))
    (sep : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → (∀ x, x ∉ C → (i ∈ B x ↔ j ∈ B x)) → False) :
    ∀ i ∈ C, ∀ j ∈ C, σ i = σ j → i = j := by
  intro i hi j hj e
  by_contra ne
  apply sep i hi j hj ne
  intro x hx
  have u := prop i hi x hx
  have v := prop j hj x hx
  rw [e] at u
  by_cases h : σ j ∈ B x <;> simp [h] at u v <;> grind only

lemma mate_surjective (maps : ∀ i ∈ C, σ i ∈ C)
    (inj : ∀ i ∈ C, ∀ j ∈ C, σ i = σ j → i = j) :
    ∀ j ∈ C, ∃ i ∈ C, σ i = j := by
  have he : C.image σ = C := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
      exact maps _ hx
    · exact (Finset.card_image_of_injOn
        (f := σ) (s := C) (fun _ hi _ hj e => inj _ hi _ hj e)).symm.le
  intro j hj
  exact Finset.mem_image.mp (show j ∈ C.image σ by rw [he]; exact hj)

lemma extend_mate
    (a b : V) (maps : ∀ i ∈ C, σ i ∈ C)
    (prop : ∀ i ∈ C, ∀ x, x ∉ C → ((i ∈ B x ↔ σ i ∈ B x) ↔ (a ∈ B x ↔ b ∈ B x)))
    (inj : ∀ i ∈ C, ∀ j ∈ C, σ i = σ j → i = j)
    (cp : ∀ x, x ∉ C → p x ∈ C \ R x)
    (hb : ∀ x, p x ∈ B x)
    (erase : ∀ x, x ∉ C → (B x).erase (p x) = R x)
    (left : ∀ x i, x ∉ C → i ∈ B x → ∃ z, z ∉ C ∧ p z = i ∧ B z = B x)
    (right : ∀ x i, x ∉ C → i ∈ C \ B x → ∃ z, z ∉ C ∧ p z = i ∧ B z = C \ B x)
    (x : V) (hx : x ∉ C) :
    ∃ y, y ∉ C ∧ ∀ i ∈ C, (i ∈ R x ↔ σ i ∈ R y) := by
  have pc := (Finset.mem_sdiff.mp (cp x hx)).1
  have h : ∃ y, y ∉ C ∧ p y = σ (p x) ∧ ∀ i ∈ C, (i ∈ B x ↔ σ i ∈ B y) := by
    by_cases e : a ∈ B x ↔ b ∈ B x
    · obtain ⟨y,out,f,g⟩ := left x (σ (p x)) hx ((prop _ pc x hx).mpr e |>.mp (hb x))
      exact ⟨y,out,f, fun i hi => by rw [g]; exact (prop _ hi x hx).mpr e⟩
    · have u (i : V) (hi : i ∈ C) : ¬(i ∈ B x ↔ σ i ∈ B x) := mt (prop i hi x hx).mp e
      have v : σ (p x) ∈ C \ B x :=
        Finset.mem_sdiff.mpr ⟨maps _ pc, fun h => u _ pc ⟨fun _ => h, fun _ => hb x⟩⟩
      obtain ⟨y,out,f,g⟩ := right x (σ (p x)) hx v
      refine ⟨y,out,f,?_⟩
      intro i hi
      rw [g, Finset.mem_sdiff, and_iff_right (maps _ hi)]
      have ui := u i hi
      grind only
  obtain ⟨y,out,f,g⟩ := h
  refine ⟨y,out,?_⟩
  intro i hi
  have ne : i ≠ p x ↔ σ i ≠ σ (p x) := ⟨fun d e => d (inj i hi _ pc e), fun d e => d (congrArg σ e)⟩
  rw [← erase x hx, ← erase y out, Finset.mem_erase, Finset.mem_erase, f, g i hi, ne]

lemma lift_to_vertices [Fintype V]
    (sub : ∀ x, R x ⊆ C)
    (hr : ∀ x i, i ∈ R x ↔ i ∈ C ∧ G.Adj x i)
    (hcl : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → G.Adj x y)
    (fidelity : ∀ x, x ∉ C → ∀ y, y ∉ C → R x = R y → x = y)
    (edges : ∀ x, x ∉ C → ∀ y, y ∉ C → x ≠ y →
      (G.Adj x y ↔ (R x ∩ R y).card ≠ 3))
    (maps : ∀ i ∈ C, σ i ∈ C)
    (inj : ∀ i ∈ C, ∀ j ∈ C, σ i = σ j → i = j)
    (lifts : ∀ x, x ∉ C → ∃ y, y ∉ C ∧ ∀ i ∈ C, (i ∈ R x ↔ σ i ∈ R y)) :
    ∃ f : G ≃g G, ∀ i ∈ C, f i = σ i := by
  have h (x : V) : ∃ y, (x ∈ C → y = σ x) ∧
      (x ∉ C → y ∉ C ∧ ∀ i ∈ C, (i ∈ R x ↔ σ i ∈ R y)) := by
    by_cases g : x ∈ C
    · exact ⟨σ x, fun _ => rfl, fun hn => (hn g).elim⟩
    · obtain ⟨y,hy⟩ := lifts _ g
      exact ⟨y,fun hx => (g hx).elim,fun _ => hy⟩
  let f := fun x => Classical.choose (h x)
  have data (x : V) : (x ∈ C → f x = σ x) ∧
      (x ∉ C → f x ∉ C ∧ ∀ i ∈ C, (i ∈ R x ↔ σ i ∈ R (f x))) :=
    Classical.choose_spec (h x)
  have fin (x : V) (hx : x ∈ C) : f x ∈ C := by rw [(data x).1 hx]; exact maps _ hx
  have hf : Function.Injective f := by
    intro x y e
    by_cases hx : x ∈ C
    · by_cases hy : y ∈ C
      · exact inj _ hx _ hy (by rw [← (data x).1 hx, ← (data y).1 hy]; exact e)
      · exact (((data y).2 hy).1 (e ▸ fin x hx)).elim
    by_cases hy : y ∈ C
    · exact (((data x).2 hx).1 (e.symm ▸ fin y hy)).elim
    apply fidelity _ hx _ hy
    ext i
    by_cases g : i ∈ C
    · rw [((data x).2 hx).2 i g, ((data y).2 hy).2 i g, e]
    · exact iff_of_false (fun u => g (sub x u)) (fun u => g (sub y u))
  have same (x y : V) (hx : x ∉ C) (hy : y ∉ C) :
      (R x ∩ R y).card = (R (f x) ∩ R (f y)).card := by
    apply Finset.card_bij (fun i _ => σ i)
    · intro i hi
      obtain ⟨ix,iy⟩ := Finset.mem_inter.mp hi
      exact Finset.mem_inter.mpr ⟨(((data x).2 hx).2 i (sub x ix)).mp ix,
        (((data y).2 hy).2 i (sub y iy)).mp iy⟩
    · intro i hi j hj e
      exact inj _ (sub x (Finset.mem_inter.mp hi).1) _ (sub x (Finset.mem_inter.mp hj).1) e
    · intro j hj
      obtain ⟨jx,jy⟩ := Finset.mem_inter.mp hj
      obtain ⟨i,hi,q⟩ := mate_surjective maps inj j (sub (f x) jx)
      subst j
      exact ⟨i,Finset.mem_inter.mpr ⟨(((data x).2 hx).2 i hi).mpr jx,
        (((data y).2 hy).2 i hi).mpr jy⟩, rfl⟩
  have cross (x i : V) (hx : x ∉ C) (hi : i ∈ C) : G.Adj (f x) (f i) ↔ G.Adj x i := by
    have e := ((data x).2 hx).2 i hi
    rw [hr, hr, and_iff_right hi, and_iff_right (maps _ hi), ← (data i).1 hi] at e
    exact e.symm
  have iso (x y : V) : G.Adj (f x) (f y) ↔ G.Adj x y := by
    by_cases e : x = y
    · subst y; simp
    by_cases hx : x ∈ C
    · by_cases hy : y ∈ C
      · exact iff_of_true (hcl _ (fin _ hx) _ (fin _ hy) (hf.ne e)) (hcl _ hx _ hy e)
      · rw [G.adj_comm (f x), G.adj_comm x y, cross y x hy hx]
    by_cases hy : y ∈ C
    · exact cross x y hx hy
    rw [edges _ ((data x).2 hx).1 _ ((data y).2 hy).1 (hf.ne e), edges _ hx _ hy e,
      same x y hx hy]
  have bij := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,rfl⟩
  exact ⟨RelIso.mk (Equiv.ofBijective f bij) (fun {i j} => iso i j), fun i hi => (data i).1 hi⟩

end TraceAutomorphism

section TraceCriterion

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} {C : Finset V}
  {R L : V → Finset V} {D : V → V → V → V → ℤ}

lemma trace_criterion
    (hc : C.card = 16)
    (hr : ∀ x i, i ∈ R x ↔ i ∈ C ∧ G.Adj x i)
    (hcl : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → G.Adj x y)
    (sz : ∀ x, x ∉ C → (R x).card = 7)
    (hl : ∀ x y, y ∈ L x ↔ y ∉ C ∧ (R x ∩ R y).card = 0)
    (no1 : ∀ x, x ∉ C → ∀ y, y ∉ C → (R x ∩ R y).card ≠ 1)
    (non : ∀ x, x ∉ C → ∀ y, y ∉ C → x ≠ y → ¬G.Adj x y → (R x ∩ R y).card = 3)
    (lo : ∀ x, x ∉ C → 7 ≤ (L x).card)
    (score : ∀ x, x ∉ C → (L x).card ≤ 8 →
      (∀ y, y ∉ C → x ≠ y → (R x ∩ R y).card ≠ 5) →
      (L x).card = 8 ∧ ∀ y, y ∉ C → x ≠ y → G.Adj x y →
        (R x ∩ R y).card = 0 ∨ (R x ∩ R y).card = 2 ∨ (R x ∩ R y).card = 4 ∨
          (R x ∩ R y).card = 6)
    (inj : ∀ x, x ∉ C → ∀ i ∈ L x, ∀ j ∈ L x, C \ (R x ∪ R i) = C \ (R x ∪ R j) → i = j)
    (h4 : ∀ x y a b, D x y a b ≠ 0 →
      (G.Adj x y ↔ G.Adj a b) ∧ (G.Adj x a ↔ G.Adj y b) ∧ (G.Adj y a ↔ G.Adj x b))
    (sym : ∀ a b i j, D a b i j = D i j a b)
    (flip : ∀ x y, x ∉ C → y ∉ C → x ≠ y → (R x ∩ R y).card = 0 →
      ∀ a b, C \ (R x ∪ R y) = {a,b} → ∀ i j, D a b i j ≠ 0 → D x y i j ≠ 0)
    (ex : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → ∀ i ∈ C, i ≠ a → i ≠ b → ∃ j ∈ C, D a b i j ≠ 0)
    (cnt : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → ∃ A B : Finset V,
      (∀ x, x ∈ A ↔ x ∉ C ∧ i ∈ R x) ∧ (∀ x, x ∈ B ↔ x ∈ A ∧ j ∈ R x) ∧
        B.card < (A \ B).card) :
    ∃ f : G ≃g G, ∃ i, f i ≠ i := by
  classical
  have sub (x : V) : R x ⊆ C := fun i hi => ((hr x i).mp hi).1
  have centers (x : V) : ∃ a, x ∉ C → a ∈ C \ R x ∧ ∀ i ∈ L x, a ∈ C \ (R x ∪ R i) := by
    by_cases h : x ∈ C
    · exact ⟨x, fun e => (e h).elim⟩
    obtain ⟨a,ha,hg⟩ := traces_form_star hc sub sz hl no1 lo inj x h
    exact ⟨a,fun _ => ⟨ha,hg⟩⟩
  let p := fun x => Classical.choose (centers x)
  have cp (x : V) (hx : x ∉ C) : p x ∈ C \ R x := (Classical.choose_spec (centers x) hx).1
  have star (x : V) (hx : x ∉ C) : ∀ i ∈ L x, p x ∈ C \ (R x ∪ R i) :=
    (Classical.choose_spec (centers x) hx).2
  have hi (x : V) (hx : x ∉ C) : (L x).card ≤ 8 := by
    have hj : (C \ R x).card = 9 := by rw [Finset.card_sdiff_of_subset (sub x), hc, sz x hx]
    exact star_le_eight (E := fun i => C \ (R x ∪ R i)) hj
      (fun _ _ => missing_pair_subset _ _ _) (missing_pair_size hc sub sz hl x hx)
      (inj x hx) (cp x hx) (star x hx)
  have scores (x : V) (hx : x ∉ C) :=
    score x hx (hi x hx) (fun y hy _ =>
      no_five_at_center hc sub sz hl no1 x hx (lo x hx) (inj x hx) _ (cp x hx) (star x hx) y hy)
  have deg (x : V) (hx : x ∉ C) := (scores x hx).1
  have edge (x : V) (hx : x ∉ C) (y : V) (hy : y ∉ C) (ne : x ≠ y) :
      G.Adj x y ↔ (R x ∩ R y).card ≠ 3 := by
    constructor
    · intro e
      have even := (scores x hx).2 y hy ne e
      omega
    · exact fun h => Classical.byContradiction (fun g => h (non x hx y hy ne g))
  have fidelity (x : V) (hx : x ∉ C) (y : V) (hy : y ∉ C) (e : R x = R y) : x = y := by
    by_contra ne
    have seven : (R x ∩ R y).card = 7 := by rw [e,Finset.inter_self,sz y hy]
    have even := (scores x hx).2 y hy ne ((edge x hx y hy ne).mpr (by omega))
    omega
  let B := fun x => insert (p x) (R x)
  have hb : ∀ x, B x = insert (p x) (R x) := fun _ => rfl
  have leaf := star_leaf hc sub sz hl deg inj cp star
  have opp := opposite_halves hc sub sz hl no1 cp star leaf hb
  have erase := erase_center cp hb
  have right := lift_opposite hl hb leaf opp
  have left := lift_same (half_subset sub cp hb) hl lo opp right
  have sep (i : V) (hi : i ∈ C) (j : V) (hj : j ∈ C) (ne : i ≠ j) :
      (∀ x, x ∉ C → (i ∈ B x ↔ j ∈ B x)) → False := by
    obtain ⟨U,W,hu,hw,le⟩ := cnt i hi j hj ne
    exact halves_separate sz hb erase fidelity left i j U W hu hw le
  obtain ⟨a,ha,b,hb',ne⟩ := Finset.one_lt_card.mp (show 1 < C.card by omega)
  have tr := half_transport hr sz h4 flip (half_subset sub cp hb) erase left right
  have sel := select_mate hcl h4 sym tr a b ha hb' ne (ex a ha b hb' ne)
  let σ := fun i => Classical.choose (sel i)
  have maps (i : V) (h : i ∈ C) : σ i ∈ C := (Classical.choose_spec (sel i) h).1
  have prop (i : V) (h : i ∈ C) : ∀ x, x ∉ C →
      ((i ∈ B x ↔ σ i ∈ B x) ↔ (a ∈ B x ↔ b ∈ B x)) := (Classical.choose_spec (sel i) h).2.2
  have sinj := mate_injective a b prop sep
  have lifts := extend_mate a b maps prop sinj cp (fun x => Finset.mem_insert_self _ _) erase left right
  obtain ⟨f,hf⟩ := lift_to_vertices sub hr hcl fidelity edge maps sinj lifts
  have sab : σ a = b := (Classical.choose_spec (sel a) ha).2.1 rfl
  exact ⟨f,a,by rw [hf a ha, sab]; exact Ne.symm ne⟩

end TraceCriterion

section CountOnClique

open scoped Classical

variable {n : ℕ} {S : (Fin n → ℤ) → ℤ} {G : SimpleGraph (Fin n)}
  {A H : Fin n → Fin n → ℤ} {F : Fin n → ℤ} {C : Finset (Fin n)}
  {R : Fin n → Finset (Fin n)}

lemma clique_exterior_counts (hs : ∀ f, S f = ((List.finRange n).map f).sum)
    (ha : ∀ x y, A x y = if G.Adj x y then 1 else 0)
    (hd : ∀ x, S (A x) = 120)
    (hp : ∀ x y, S (fun i => A x i * A y i) =
      64 * (if y = x then 1 else 0) + 56)
    (hf : ∀ x, F x = if x ∈ C then 1 else 0)
    (hc : C.card = 16) (hcl : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → G.Adj x y)
    (hr : ∀ x i, i ∈ R x ↔ i ∈ C ∧ G.Adj x i)
    (i : Fin n) (hi : i ∈ C) (j : Fin n) (hj : j ∈ C) (ne : i ≠ j) :
    ∃ U W : Finset (Fin n), (∀ x, x ∈ U ↔ x ∉ C ∧ i ∈ R x) ∧
      (∀ x, x ∈ W ↔ x ∈ U ∧ j ∈ R x) ∧ W.card < (U \ W).card := by
  let U := (Finset.univ : Finset (Fin n)).filter (fun x => x ∉ C ∧ i ∈ R x)
  let W := U.filter (fun x => j ∈ R x)
  have hu (x : Fin n) : x ∈ U ↔ x ∉ C ∧ i ∈ R x := by simp [U]
  have hw (x : Fin n) : x ∈ W ↔ x ∈ U ∧ j ∈ R x := Finset.mem_filter
  have m : S F = 16 := by rw [total_indicator hs C F hf, hc]; rfl
  have eu (x : Fin n) : (if x ∈ U then (1 : ℤ) else 0) =
      A i x - F x + (if x = i then 1 else 0) := by
    by_cases g : x ∈ C
    · by_cases e : x = i
      · subst x; simp [hu,hi,ha,hf]
      · simp [hu,g,ha,hf,hcl i hi x g (Ne.symm e),e]
    · have e : x ≠ i := fun t => g (t.symm ▸ hi)
      simp [hu,hr,ha,hf,g,hi,G.adj_comm x i,e]
  have ew (x : Fin n) : (if x ∈ W then (1 : ℤ) else 0) =
      A i x * A j x - F x + (if x = i then 1 else 0) + (if x = j then 1 else 0) := by
    by_cases g : x ∈ C
    · by_cases e : x = i
      · subst x; simp [hw,hu,hi,ha,hf,ne]
      by_cases f : x = j
      · subst x; simp [hw,hu,hj,ha,hf,Ne.symm ne]
      simp [hw,hu,g,ha,hf,hcl i hi x g (Ne.symm e),hcl j hj x g (Ne.symm f),e,f]
    · have e : x ≠ i := fun t => g (t.symm ▸ hi)
      have f : x ≠ j := fun t => g (t.symm ▸ hj)
      by_cases a : G.Adj i x <;>
        simp [hw,hu,hr,ha,hf,g,hi,hj,G.adj_comm x i,G.adj_comm x j,e,f,a]
  have u := total_set hs U
  have w := total_set hs W
  simp only [eu, total_add hs, total_sub hs, total_delta hs, hd, m] at u
  simp only [ew, total_add hs, total_sub hs, total_delta hs, hp, if_neg (Ne.symm ne), m] at w
  refine ⟨U,W,hu,hw,?_⟩
  have hsub : W ⊆ U := fun x hx => ((hw x).mp hx).1
  rw [Finset.card_sdiff_of_subset hsub]
  omega

lemma clique_mate_exists (hs : ∀ f, S f = ((List.finRange n).map f).sum)
    (hh : ∀ i j, H i j = if G.Adj i j then -1 else 1)
    (ht : ∀ i j k, S (fun x => H i x * (H j x * H k x)) = 16 * H i j * H i k * H j k)
    (he : ∀ x, S (fun i => F i * H i x) = 2 - 16 * F x)
    (hf : ∀ x, F x = if x ∈ C then 1 else 0)
    (hcl : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → G.Adj x y)
    (a : Fin n) (ha : a ∈ C) (b : Fin n) (hb : b ∈ C) (ne : a ≠ b)
    (i : Fin n) (hi : i ∈ C) (e : i ≠ a) (f : i ≠ b) :
    ∃ j ∈ C, S (fun z => H a z * H b z * (H i z * H j z)) ≠ 0 := by
  have h := four_clique_sum hs hh ht he hf hcl a b i (hcl a ha b hb ne) hi
  have eb : S (fun u => F u * H b u) = 2 - 16 * F b := by
    refine Eq.trans ?_ (he b)
    apply congrArg S
    funext u
    rw [sign_sym hh b u]
  rw [multiply_on_clique hs hh hf hcl a ha (H b), eb, hf b, if_pos hb, hh b a, hh a i, hh b i,
    if_pos (hcl b hb a ha (Ne.symm ne)), if_pos (hcl a ha i hi (Ne.symm e)),
    if_pos (hcl b hb i hi (Ne.symm f))] at h
  apply nonzero_slot hs hf (fun j => S (fun z => H a z * H b z * (H i z * H j z)))
  rw [h]
  omega

end CountOnClique

section DenseExclusion

open scoped Classical

variable {n : ℕ} {S : (Fin n → ℤ) → ℤ} {G : SimpleGraph (Fin n)}
  {A H : Fin n → Fin n → ℤ} {C : Finset (Fin n)}

set_option maxHeartbeats 1200000 in
lemma no_rigid_clique_aux (hs : ∀ f, S f = ((List.finRange n).map f).sum)
    (ha : ∀ x y, A x y = if G.Adj x y then 1 else 0)
    (hh : ∀ i j, H i j = if G.Adj i j then -1 else 1)
    (hn : n = 256) (hd : ∀ x, S (A x) = 120)
    (hp : ∀ x y, S (fun i => A x i * A y i) =
      64 * (if y = x then 1 else 0) + 56) (st : Stable3WL G)
    (hc : C.card = 16) (hcl : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → G.Adj x y) :
    ∃ f : G ≃g G, ∃ i, f i ≠ i := by
  let F := fun i => if i ∈ C then (1 : ℤ) else 0
  let R := fun x => C.filter (G.Adj x)
  let L := fun x => (Finset.univ : Finset (Fin n)).filter
    (fun y => y ∉ C ∧ (R x ∩ R y).card = 0)
  let D := fun x y a b => S (fun z => H x z * H y z * (H a z * H b z))
  have hf : ∀ i, F i = if i ∈ C then 1 else 0 := fun _ => rfl
  have hr : ∀ x i, i ∈ R x ↔ i ∈ C ∧ G.Adj x i := fun _ _ => Finset.mem_filter
  have hl (x y : Fin n) : y ∈ L x ↔ y ∉ C ∧ (R x ∩ R y).card = 0 := by simp [L]
  have hD : ∀ x y a b, D x y a b =
      S (fun z => H x z * H y z * (H a z * H b z)) := fun _ _ _ _ => rfl
  have sub (x : Fin n) : R x ⊆ C := fun i hi => ((hr x i).mp hi).1
  have hsize := trace_size hs ha hn hd hp hf hc hcl (T := fun x => S (fun i => A x i * F i))
    (fun _ => rfl)
  have sz (x : Fin n) (hx : x ∉ C) : (R x).card = 7 := by
    have g := hsize x
    rw [trace_indicator hs ha hf hr x, hf x, if_neg hx] at g
    omega
  obtain ⟨_,ho,ht⟩ := dense_signs hs ha hh hn hd hp st
  have he := clique_eigen hs ha hh hf hc hsize
  have corr := clique_correlation hs ha hh hf hc hr sz
  have non (x : Fin n) (hx : x ∉ C) (y : Fin n) (hy : y ∉ C) (ne : x ≠ y)
      (g : ¬G.Adj x y) : (R x ∩ R y).card = 3 := by
    have eq := clique_pair hs hh ho ht he x y ne g
    rw [corr x y hx hy] at eq
    omega
  have h4 (x y a b : Fin n) (h : D x y a b ≠ 0) :
      (G.Adj x y ↔ G.Adj a b) ∧ (G.Adj x a ↔ G.Adj y b) ∧ (G.Adj y a ↔ G.Adj x b) := by
    refine ⟨?_,four_support hs hh ht x y a b h⟩
    apply sign_adj hh
    by_contra q
    exact h (four_via_spin hs (sign_sym hh) (by omega) ht _ _ _ _ q)
  have score (x y : Fin n) (hx : x ∉ C) (hy : y ∉ C) (g : G.Adj x y)
      (a : Fin n) (ha' : a ∈ C) :
      S (fun b => F b * D x y a b) =
        16 * (4 * (((R x ∩ R y).card : ℤ) - 3) - 4 * (H x a * H y a)) := by
    rw [← corr x y hx hy]
    exact four_clique_sum hs hh ht he hf hcl _ _ _ g ha'
  have no1 (x : Fin n) (hx : x ∉ C) (y : Fin n) (hy : y ∉ C) :
      (R x ∩ R y).card ≠ 1 := by
    by_cases e : x = y
    · subst y
      rw [Finset.inter_self, sz x hx]
      omega
    by_cases g : G.Adj x y
    · exact no_single_intersection hs hh hf hr h4 x y g (score x y hx hy g)
    rw [non x hx y hy e g]
    omega
  have nonempty (x : Fin n) (hx : x ∉ C) (i : Fin n) (hi : i ∈ L x) : x ≠ i := by
    intro eq
    subst i
    have h := ((hl x x).mp hi).2
    rw [Finset.inter_self, sz x hx] at h
    omega
  have neg (x y : Fin n) (hx : x ∉ C) (hy : y ∉ C) (ne : x ≠ y)
      (e : (R x ∩ R y).card = 0) (a b : Fin n) (m : C \ (R x ∪ R y) = {a,b}) :
      ∀ z, H x z * H y z = -(H a z * H b z) := by
    have g : G.Adj x y := by
      by_contra h
      have v := non x hx y hy ne h
      omega
    exact missing_product hs hn hh hf hr hD h4 x y g (score x y hx hy g) e a b m
  have inj (x : Fin n) (hx : x ∉ C) (i : Fin n) (hi : i ∈ L x)
      (j : Fin n) (hj : j ∈ L x) (e : C \ (R x ∪ R i) = C \ (R x ∪ R j)) :
      i = j := by
    obtain ⟨a,b,_,m⟩ := Finset.card_eq_two.mp (missing_pair_size hc sub sz hl x hx i hi)
    obtain ⟨oi,vi⟩ := (hl x i).mp hi
    obtain ⟨oj,vj⟩ := (hl x j).mp hj
    apply identical_row_products hs hn hh ho x i j
    intro z
    rw [neg x i hx oi (nonempty x hx i hi) vi a b m z,
      neg x j hx oj (nonempty x hx j hj) vj a b (e.symm.trans m) z]
  have bounds (x : Fin n) (hx : x ∉ C) :=
    trace_scores hs ha hn hd hp st hf hc hcl hr x hx (sz x hx) (hl x) (non x hx)
      (fun y hy _ => no1 x hx y hy)
  apply trace_criterion hc hr hcl sz hl no1 non (fun x hx => (bounds x hx).1)
    (fun x hx => (bounds x hx).2) inj h4
  · intro a b i j
    dsimp only [D]
    apply congrArg S
    funext z
    exact Int.mul_comm _ _
  · intro x y hx hy ne e a b m
    exact missing_cross hs hD x y a b (neg x y hx hy ne e a b m)
  · exact clique_mate_exists hs hh ht he hf hcl
  · exact clique_exterior_counts hs ha hd hp hf hc hcl hr

/-- An unconditional obstruction in the nonvanishing Krein branch.
A stable graph with parameters (256,120,56,56) and a clique of size 16
has a nonidentity automorphism. -/
theorem no_rigid_256_clique (G : SimpleGraph (Fin 256))
    (hdeg : ∀ x, (Finset.univ : Finset (Fin 256)).val.countP (G.Adj x) = 120)
    (hcn : ∀ x y, x ≠ y →
      (Finset.univ : Finset (Fin 256)).val.countP (fun i => G.Adj x i ∧ G.Adj y i) = 56)
    (st : Stable3WL G) (C : Finset (Fin 256)) (hc : C.card = 16)
    (hcl : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → G.Adj x y) :
    ∃ f : G ≃g G, ∃ i, f i ≠ i := by
  let S := fun f : Fin 256 → ℤ => ((List.finRange 256).map f).sum
  let A := fun x y => if G.Adj x y then (1 : ℤ) else 0
  let H := fun x y => if G.Adj x y then (-1 : ℤ) else 1
  have hs : ∀ f, S f = ((List.finRange 256).map f).sum := fun _ => rfl
  have ha : ∀ x y, A x y = if G.Adj x y then 1 else 0 := fun _ _ => rfl
  have hd (x : Fin 256) : S (A x) = 120 := by
    change S (fun i => if G.Adj x i then 1 else 0) = 120
    rw [count_total hs, hdeg]
    rfl
  have hp (x y : Fin 256) := matrix_entry (l := 56) (μ := 56) hs ha hd
    (fun i j ne => by rw [hcn i j ne]; simp) x y
  apply no_rigid_clique_aux (H := H) hs ha (fun _ _ => rfl) rfl hd _ st hc hcl
  intro i j
  rw [hp]
  simp

end DenseExclusion


section Rigidity

open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)} {k l μ : ℤ}

lemma transport_neighbors (h : Stable3WL G) {a b : Triple n}
    (e : initialColor G a = initialColor G b) (x : Fin n) :
    ∃ y, ∀ i, G.Adj (a i) x ↔ G.Adj (b i) y := by
  have hmem : (fun i => initialColor G (Function.update a i x)) ∈ replacementColors G b := by
    rw [← h a b e]
    exact Multiset.mem_map.mpr ⟨x, Finset.mem_univ x, rfl⟩
  obtain ⟨y, _, hy⟩ := Multiset.mem_map.mp hmem
  refine ⟨y, fun i => ?_⟩
  have ht (j : Fin 3) (hne : i ≠ j) : G.Adj (a i) x ↔ G.Adj (b i) y := by
    have eq : initialColor G (Function.update a j x) =
        initialColor G (Function.update b j y) := (congrFun hy j).symm
    simpa only [Function.update_self, Function.update_of_ne hne] using (pair_tables eq i j).2
  by_cases hi : i = 0
  · exact ht 1 (by omega)
  · exact ht 0 hi

lemma independent_transport (h : Stable3WL G) (p y w z r : Fin n)
    (pw : p ≠ w) (yw : y ≠ w) (pz : p ≠ z) (yz : y ≠ z)
    (gpw : ¬G.Adj p w) (gyw : ¬G.Adj y w)
    (gpz : ¬G.Adj p z) (gyz : ¬G.Adj y z)
    (gpr : G.Adj p r) (gyr : G.Adj y r) (gwr : ¬G.Adj w r) :
    ∃ t, G.Adj p t ∧ G.Adj y t ∧ ¬G.Adj z t := by
  let T := fun (x : Fin n) (i : Fin 3) => if i = 0 then p else if i = 1 then y else x
  have same : initialColor G (T w) = initialColor G (T z) := by
    funext i j
    have ci (u : Fin 3) : u = 0 ∨ u = 1 ∨ u = 2 := by omega
    rcases ci i with hi | hi | hi <;> rcases ci j with hj | hj | hj <;>
      subst i <;> subst j <;>
      simp [T, initialColor, pw, yw, pz, yz, Ne.symm pw, Ne.symm yw, Ne.symm pz, Ne.symm yz,
        gpw, gyw, gpz, gyz, mt (G.adj_comm w p).mp gpw, mt (G.adj_comm w y).mp gyw,
        mt (G.adj_comm z p).mp gpz, mt (G.adj_comm z y).mp gyz]
  obtain ⟨t, ht⟩ := transport_neighbors h same r
  exact ⟨t, (ht 0).mp gpr, (ht 1).mp gyr, mt (ht 2).mpr gwr⟩

lemma outside_three (G : SimpleGraph (Fin n)) (hn : 3 * k < (n : ℤ))
    (hd : ∀ x, ((Finset.univ : Finset (Fin n)).val.countP (G.Adj x) : ℤ) = k)
    (p y r : Fin n) : ∃ w, ¬G.Adj p w ∧ ¬G.Adj y w ∧ ¬G.Adj r w := by
  let S := fun f : Fin n → ℤ => ((List.finRange n).map f).sum
  have hs : ∀ f, S f = ((List.finRange n).map f).sum := fun _ => rfl
  let A := fun x i => if G.Adj x i then (1 : ℤ) else 0
  have hk (x : Fin n) : S (A x) = k := (count_total hs (G.Adj x)).trans (hd x)
  by_contra hc
  have h := total_nonneg hs (fun i => A p i + A y i + A r i - 1) (by
    intro i
    have no := fun (hp : ¬G.Adj p i) (hy : ¬G.Adj y i) (hr : ¬G.Adj r i) =>
      hc ⟨i, hp, hy, hr⟩
    dsimp only [A]
    split_ifs <;> first | omega | contradiction | exact (no (by assumption)
      (by assumption) (by assumption)).elim)
  rw [total_sub hs, total_add hs, total_add hs, hk, hk, hk, total_const hs] at h
  omega

lemma count_mono (P Q : Fin n → Prop) [DecidablePred P] [DecidablePred Q]
    (hp : ∀ i, P i → Q i) :
    (Finset.univ : Finset (Fin n)).val.countP P ≤ (Finset.univ : Finset (Fin n)).val.countP Q := by
  rw [Multiset.countP_eq_card_filter, Multiset.countP_eq_card_filter]
  apply Multiset.card_le_card
  exact Multiset.le_filter.mpr
    ⟨Multiset.filter_le _ _, fun i hi => hp i (Multiset.mem_filter.mp hi).2⟩

/-- The lines of the incidence table through a vertex separate all
outside vertices under a simple sparsity bound. -/
lemma separate_outside (G : SimpleGraph (Fin n)) (h : Stable3WL G)
    (hn : 3 * k < (n : ℤ)) (hm : 0 < μ) (hl : l < μ)
    (hd : ∀ x, ((Finset.univ : Finset (Fin n)).val.countP (G.Adj x) : ℤ) = k)
    (hcn : ∀ x y, x ≠ y →
      ((Finset.univ : Finset (Fin n)).val.countP (fun i => G.Adj x i ∧ G.Adj y i) : ℤ) =
      if G.Adj x y then l else μ)
    (p y z : Fin n) (py : p ≠ y) (pz : p ≠ z) (gpy : ¬G.Adj p y) (gpz : ¬G.Adj p z)
    (he : ∀ t, G.Adj p t → G.Adj y t → G.Adj z t) : y = z := by
  by_contra yz
  have hp := hcn p y py
  rw [if_neg gpy] at hp
  have gyz : ¬G.Adj y z := by
    intro gy
    have hq := hcn y z yz
    rw [if_pos gy] at hq
    have ht := count_mono (fun i => G.Adj p i ∧ G.Adj y i)
      (fun i => G.Adj y i ∧ G.Adj z i) (fun i hi => ⟨hi.2, he i hi.1 hi.2⟩)
    omega
  have hp' : 0 < (Finset.univ : Finset (Fin n)).val.countP (fun i => G.Adj p i ∧ G.Adj y i) :=
    by omega
  obtain ⟨r, _, pr, yr⟩ := Multiset.countP_pos.mp hp'
  obtain ⟨w, pw, yw, rw'⟩ := outside_three G hn hd p y r
  have ep : p ≠ w := fun e => rw' (e ▸ pr.symm)
  have ey : y ≠ w := fun e => rw' (e ▸ yr.symm)
  obtain ⟨t, pt, yt, zt⟩ := independent_transport h p y w z r ep ey pz yz
    pw yw gpz gyz pr yr (mt (G.adj_comm w r).mp rw')
  exact zt (he t pt yt)

end Rigidity

open scoped Classical

/-- The construction problem. Only incidence rows at one closed
neighborhood have to distinguish their row labels under relabeling.
An injection in this condition need not preserve any other rows. -/
def H1 : Prop :=
  ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (p : Fin n) (k l μ : ℤ),
    2 ≤ n ∧ 3 * k < (n : ℤ) ∧ 0 < μ ∧ μ < k ∧ l < μ ∧
    (∀ x, ((Finset.univ : Finset (Fin n)).val.countP (G.Adj x) : ℤ) = k) ∧
    (∀ x y, x ≠ y →
      ((Finset.univ : Finset (Fin n)).val.countP (fun i => G.Adj x i ∧ G.Adj y i) : ℤ) =
      if G.Adj x y then l else μ) ∧
    (let u := l ^ 2 - l * k - μ ^ 2 + 2 * μ * k - μ - k ^ 2 + k
     let v := -l * k - l + μ * k - 2 * μ
     u ^ 2 + (l - μ) * u * v + (μ - k) * v ^ 2 = 0) ∧
    ∀ σ : Fin n → Fin n, Function.Injective σ →
      (∀ i j, i = p ∨ G.Adj p i → (G.Adj i j ↔ G.Adj (σ i) (σ j))) →
      ∀ i, i = p ∨ G.Adj p i → σ i = i

/-- The pointwise stabilizer of the closed neighborhood is trivial.
This geometric step works without any spectral equality. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (k l μ : ℤ),
    3 * k < (n : ℤ) → 0 < μ → l < μ →
    (∀ x, ((Finset.univ : Finset (Fin n)).val.countP (G.Adj x) : ℤ) = k) →
    (∀ x y, x ≠ y →
      ((Finset.univ : Finset (Fin n)).val.countP (fun i => G.Adj x i ∧ G.Adj y i) : ℤ) =
      if G.Adj x y then l else μ) →
    Stable3WL G → ∀ (p : Fin n) (f : G ≃g G),
      (∀ i, i = p ∨ G.Adj p i → f i = i) → ∀ y, f y = y

theorem neighborhood_base : H2 := by
  intro n G k l μ hn hm hl hd hcn h p f hf y
  by_cases e : y = p ∨ G.Adj p y
  · exact hf y e
  have hp : f p = p := hf p (Or.inl rfl)
  have py : p ≠ y := fun he => e (.inl he.symm)
  have gpy : ¬G.Adj p y := fun hpy => e (.inr hpy)
  have pz : p ≠ f y := fun he => py (f.injective (hp.trans he))
  have gpz : ¬G.Adj p (f y) := by rw [← hp, f.map_adj_iff]; exact gpy
  apply Eq.symm
  apply separate_outside G h hn hm hl hd hcn p y (f y) py pz gpy gpz
  intro t pt yt
  have ht := f.map_adj_iff.mpr yt
  rw [hf t (.inr pt)] at ht
  exact ht

theorem main : H1 → H2 → type_of% @OMA.S_mo_336798.main := by
  rintro ⟨n, G, p, k, l, μ, hn, hs, hm, hk, hl, hd, hc, hq, hlocal⟩ hbase
  have h := KreinZeroSRG G k l μ (by omega) hm hk hd hc hq
  refine ⟨n, G, hn, ?_, h⟩
  intro f
  apply hbase n G k l μ hs hm hl hd hc h p f
  exact hlocal f f.injective (fun _ _ _ => f.map_adj_iff.symm)

theorem from_incidence : H1 → type_of% @OMA.S_mo_336798.main :=
  fun h => main h neighborhood_base

section Grid

open scoped Classical

variable {V : Type} {G : SimpleGraph V}

lemma grid_comm (x y : V) : (x = y ∨ G.Adj x y) ↔ (y = x ∨ G.Adj y x) :=
  or_congr eq_comm (G.adj_comm x y)

lemma grid_size [DecidableEq V] (P X Y Z : Finset V)
    (p : P.card = 30) (x : X.card = 15) (y : Y.card = 15) (z : Z.card = 15)
    (u : X ∪ Y ∪ Z ⊆ P)
    (xy : (X ∩ Y).card ≤ 1) (xz : (X ∩ Z).card ≤ 1) (yz : (Y ∩ Z).card ≤ 1) : False := by
  have h := Finset.card_le_card u
  have a := Finset.card_inter_add_card_union X Y
  have b := Finset.card_inter_add_card_union (X ∪ Y) Z
  have c : (X ∪ Y) ∩ Z ⊆ X ∩ Z ∪ Y ∩ Z := by
    intro i
    simp only [Finset.mem_union, Finset.mem_inter]
    grind
  have d := Finset.card_le_card c
  have e := Finset.card_inter_add_card_union (X ∩ Z) (Y ∩ Z)
  omega

lemma grid_partition [DecidableEq V] (N : V → Finset V) (hn : ∀ x y, y ∈ N x ↔ G.Adj x y)
    (hd : ∀ x, (N x).card = 30)
    (hc : ∀ x y, x ≠ y → (N x ∩ N y).card = if G.Adj x y then 14 else 2) :
    (∀ p x y, G.Adj p x → G.Adj p y → ¬(x = y ∨ G.Adj x y) →
    ∀ z, G.Adj p z → (x = z ∨ G.Adj x z ↔ ¬(y = z ∨ G.Adj y z))) := by
  intro p x y px py nxy
  let F := fun a => insert a (N p ∩ N a)
  have mem (a : V) (pa : G.Adj p a) (u : V) :
      u ∈ F a ↔ G.Adj p u ∧ (a = u ∨ G.Adj a u) := by
    simp only [F, Finset.mem_insert, Finset.mem_inter, hn]
    grind
  have sz (a : V) (pa : G.Adj p a) : (F a).card = 15 := by
    have h : a ∉ N p ∩ N a := fun h => ((hn _ _).mp (Finset.mem_inter.mp h).2).ne rfl
    simp only [F, Finset.card_insert_of_notMem h, hc _ _ pa.ne, if_pos pa]
  have small (a b : V) (pa : G.Adj p a) (pb : G.Adj p b) (ab : ¬(a = b ∨ G.Adj a b)) :
      (F a ∩ F b).card ≤ 1 := by
    have sub : F a ∩ F b ⊆ (N a ∩ N b).erase p := by
      intro t ht
      simp only [Finset.mem_inter, mem a pa, mem b pb, Finset.mem_erase, hn] at ht ⊢
      have ba := G.adj_comm a b
      have ne := ht.1.1.ne
      grind
    have m : p ∈ N a ∩ N b := Finset.mem_inter.mpr ⟨(hn _ _).mpr pa.symm, (hn _ _).mpr pb.symm⟩
    have le := Finset.card_le_card sub
    rw [Finset.card_erase_of_mem m, hc a b (fun e => ab (.inl e)),
      if_neg (fun e => ab (.inr e))] at le
    exact le
  have incl (a : V) (pa : G.Adj p a) : F a ⊆ N p :=
    fun _ h => (hn _ _).mpr ((mem a pa _).mp h).1
  have cover : N p ⊆ F x ∪ F y := by
    intro z hz
    have pz := (hn _ _).mp hz
    simp only [Finset.mem_union, mem x px, mem y py, pz, true_and]
    by_contra e
    exact grid_size _ _ _ _ (hd p) (sz x px) (sz y py) (sz z pz)
      (Finset.union_subset (Finset.union_subset (incl x px) (incl y py)) (incl z pz))
      (small x y px py nxy) (small x z px pz fun h => e (.inl h))
      (small y z py pz fun h => e (.inr h))
  have disj : (F x ∩ F y).card = 0 := by
    have h := Finset.card_le_card cover
    have e := Finset.card_inter_add_card_union (F x) (F y)
    rw [sz x px, sz y py] at e
    rw [hd] at h
    omega
  intro z pz
  have h := cover ((hn _ _).mpr pz)
  have t : z ∉ F x ∩ F y := by rw [Finset.card_eq_zero.mp disj]; simp
  simp only [Finset.mem_union, Finset.mem_inter, mem x px, mem y py, pz, true_and] at h t
  grind

lemma grid_disjoint {a b x : V} (e : G.Adj a b) (h : (x = a ∨ (G.Adj a x ∧ ¬(b = x ∨ G.Adj b x)))) :
    ¬(x = b ∨ (G.Adj b x ∧ ¬(a = x ∨ G.Adj a x))) := by
  have f := e.symm
  have n := e.ne
  grind

lemma grid_line_complete (part : (∀ p x y, G.Adj p x → G.Adj p y → ¬(x = y ∨ G.Adj x y) →
    ∀ z, G.Adj p z → (x = z ∨ G.Adj x z ↔ ¬(y = z ∨ G.Adj y z)))) {a b x y : V} (e : G.Adj a b)
    (hx : (x = a ∨ (G.Adj a x ∧ ¬(b = x ∨ G.Adj b x)))) (hy : (y = a ∨ (G.Adj a y ∧ ¬(b = y ∨ G.Adj b y)))) (ne : x ≠ y) : G.Adj x y := by
  rcases hx with rfl | ⟨ax,bx⟩
  · exact hy.resolve_left (Ne.symm ne) |>.1
  rcases hy with rfl | ⟨ay,by'⟩
  · exact ax.symm
  exact ((part a b x e ax bx y ay).not.mp by' |> not_not.mp).resolve_left ne

lemma grid_match [DecidableEq V] (part : (∀ p x y, G.Adj p x → G.Adj p y → ¬(x = y ∨ G.Adj x y) →
    ∀ z, G.Adj p z → (x = z ∨ G.Adj x z ↔ ¬(y = z ∨ G.Adj y z))))
    (N : V → Finset V) (hn : ∀ x y, y ∈ N x ↔ G.Adj x y)
    (hc : ∀ x y, x ≠ y → (N x ∩ N y).card = if G.Adj x y then 14 else 2)
    {a b x : V} (e : G.Adj a b) (hx : (x = a ∨ (G.Adj a x ∧ ¬(b = x ∨ G.Adj b x)))) :
    ∃ y, ((y = b ∨ (G.Adj b y ∧ ¬(a = y ∨ G.Adj a y))) ∧ G.Adj x y) ∧
      ∀ z, (z = b ∨ (G.Adj b z ∧ ¬(a = z ∨ G.Adj a z))) → G.Adj x z → z = y := by
  rcases hx with rfl | ⟨ax,bx⟩
  · refine ⟨b, ⟨Or.inl rfl,e⟩, ?_⟩
    intro z hz xz
    exact hz.resolve_right fun h => h.2 (.inr xz)
  have h := hc b x (fun t => bx (.inl t))
  rw [if_neg (fun t => bx (.inr t))] at h
  have ha : a ∈ N b ∩ N x := Finset.mem_inter.mpr ⟨(hn _ _).mpr e.symm, (hn _ _).mpr ax.symm⟩
  have one : ((N b ∩ N x).erase a).card = 1 := by
    rw [Finset.card_erase_of_mem ha, h]
  obtain ⟨y,ey⟩ := Finset.card_eq_one.mp one
  have iff (z : V) : z ≠ a ∧ G.Adj b z ∧ G.Adj x z ↔ z = y := by
    simpa only [Finset.mem_erase, Finset.mem_inter, hn, Finset.mem_singleton]
      using (show z ∈ (N b ∩ N x).erase a ↔ z ∈ ({y} : Finset V) by rw [ey])
  obtain ⟨ya,vy,xy⟩ := (iff y).mpr rfl
  have ny : ¬(a = y ∨ G.Adj a y) := by
    rintro (t | t)
    · exact ya t.symm
    · exact (part a b x e ax bx y t).mp (.inr vy) (.inr xy)
  refine ⟨y, ⟨Or.inr ⟨vy,ny⟩,xy⟩, ?_⟩
  intro z hz xz
  rcases hz with rfl | ⟨bz,az⟩
  · exact False.elim (bx (.inr xz.symm))
  · exact (iff z).mp ⟨fun t => az (.inl t.symm),bz,xz⟩

lemma grid_outside (part : (∀ p x y, G.Adj p x → G.Adj p y → ¬(x = y ∨ G.Adj x y) →
    ∀ z, G.Adj p z → (x = z ∨ G.Adj x z ↔ ¬(y = z ∨ G.Adj y z)))) {a b x y z : V} (e : G.Adj a b)
    (hx : (x = a ∨ (G.Adj a x ∧ ¬(b = x ∨ G.Adj b x)))) (hy : (y = b ∨ (G.Adj b y ∧ ¬(a = y ∨ G.Adj a y)))) (xy : G.Adj x y)
    (hz : ¬(z = a ∨ (G.Adj a z ∧ ¬(b = z ∨ G.Adj b z)))) (hz' : ¬(z = b ∨ (G.Adj b z ∧ ¬(a = z ∨ G.Adj a z))))
    (xz : G.Adj x z) : G.Adj y z := by
  have za : z ≠ a := fun t => hz (.inl t)
  have zb : z ≠ b := fun t => hz' (.inl t)
  have yz : y ≠ z := fun t => hz' (t ▸ hy)
  rcases hx with rfl | ⟨ax,bx⟩
  · have yb : y = b := hy.resolve_right fun h => h.2 (.inr xy)
    rw [yb]
    exact (Classical.byContradiction fun h => hz (.inr ⟨xz, h⟩) :
      (b = z ∨ G.Adj b z)).resolve_left (Ne.symm zb)
  have ay : ¬(a = y ∨ G.Adj a y) := (hy.resolve_left (fun t => bx (.inr (t ▸ xy.symm)))).2
  have az : ¬(a = z ∨ G.Adj a z) := by
    rintro (t | t)
    · exact za t.symm
    · exact hz (.inr ⟨t,(part a b x e ax bx z t).not.mpr (not_not.mpr (.inr xz))⟩)
  exact ((part x a y ax.symm xy ay z xz).not.mp az |> not_not.mp).resolve_left yz

lemma matched_cliques (G : SimpleGraph V) (L R : V → Prop)
    (hl : ∀ x y, L x → L y → x ≠ y → G.Adj x y)
    (hr : ∀ x y, R x → R y → x ≠ y → G.Adj x y)
    (lr : ∀ x, L x → ¬R x) (l : ∃ x, L x)
    (ml : ∀ x, L x → ∃ y, (R y ∧ G.Adj x y) ∧ ∀ z, R z → G.Adj x z → z = y)
    (mr : ∀ x, R x → ∃ y, (L y ∧ G.Adj x y) ∧ ∀ z, L z → G.Adj x z → z = y)
    (o : ∀ x y z, L x → R y → G.Adj x y → ¬L z → ¬R z → (G.Adj x z ↔ G.Adj y z)) :
    ∃ f : G ≃g G, ∃ v, f v ≠ v := by
  let P := fun x y => (L x ∧ R y ∧ G.Adj x y) ∨ (R x ∧ L y ∧ G.Adj x y) ∨
    (¬L x ∧ ¬R x ∧ x = y)
  have ex (x : V) : ∃ y, P x y ∧ ∀ z, P x z → z = y := by
    by_cases a : L x
    · obtain ⟨y,⟨h,g⟩,e⟩ := ml x a
      refine ⟨y,.inl ⟨a,h,g⟩,?_⟩
      have t := lr x a
      intro z hz
      obtain ⟨_,r,f⟩ := hz.resolve_right (by grind)
      exact e z r f
    by_cases b : R x
    · obtain ⟨y,⟨h,g⟩,e⟩ := mr x b
      refine ⟨y,.inr (.inl ⟨b,h,g⟩),?_⟩
      intro z hz
      obtain ⟨_,r,f⟩ := (hz.resolve_left (by grind)).resolve_right (by grind)
      exact e z r f
    exact ⟨x,.inr (.inr ⟨a,b,rfl⟩),fun z hz => by unfold P at hz; grind⟩
  let f := fun x => Classical.choose (ex x)
  have spec (x : V) : P x (f x) ∧ ∀ z, P x z → z = f x := Classical.choose_spec (ex x)
  have inv (x : V) : f (f x) = x := by
    symm
    apply (spec (f x)).2
    rcases (spec x).1 with ⟨a,b,h⟩ | ⟨a,b,h⟩ | ⟨a,b,h⟩
    · exact .inr (.inl ⟨b,a,h.symm⟩)
    · exact .inl ⟨b,a,h.symm⟩
    · rw [← h]
      exact .inr (.inr ⟨a,b,rfl⟩)
  have ne (x y : V) (h : G.Adj x y) : f x ≠ f y :=
    fun t => h.ne ((inv x).symm.trans ((congrArg f t).trans (inv y)))
  have adj (x y : V) (xy : G.Adj x y) : G.Adj (f x) (f y) := by
    rcases (spec x).1 with ⟨a,b,h⟩ | ⟨a,b,h⟩ | ⟨a,b,h⟩ <;>
      rcases (spec y).1 with ⟨c,d,g⟩ | ⟨c,d,g⟩ | ⟨c,d,g⟩
    · exact hr _ _ b d (ne x y xy)
    · rw [← (spec x).2 y (.inl ⟨a,c,xy⟩)]
      exact g
    · rw [← g]
      exact (o _ _ _ a b h c d).mp xy
    · rw [← (spec x).2 y (.inr (.inl ⟨a,c,xy⟩))]
      exact g
    · exact hl _ _ b d (ne x y xy)
    · rw [← g]
      exact (o _ _ _ b a h.symm c d).mpr xy
    · rw [← h]
      exact ((o _ _ _ c d g a b).mp xy.symm).symm
    · rw [← h]
      exact ((o _ _ _ d c g.symm a b).mpr xy.symm).symm
    · rw [← h, ← g]
      exact xy
  have iff (x y : V) : G.Adj (f x) (f y) ↔ G.Adj x y :=
    ⟨fun h => by simpa only [inv] using adj _ _ h, adj x y⟩
  obtain ⟨x,hx⟩ := l
  refine ⟨RelIso.mk ⟨f,f,inv,inv⟩ (fun {x y} => iff x y),x,?_⟩
  change f x ≠ x
  intro e
  have p := (spec x).1
  rw [e] at p
  unfold P at p
  have hn := lr x hx
  grind

theorem no_rigid_grid [Fintype V] [Nonempty V] [DecidableEq V] (G : SimpleGraph V)
    (hd : ∀ x, (Finset.univ : Finset V).val.countP (G.Adj x) = 30)
    (hc : ∀ x y, x ≠ y → (Finset.univ : Finset V).val.countP
      (fun i => G.Adj x i ∧ G.Adj y i) = if G.Adj x y then 14 else 2) :
    ∃ f : G ≃g G, ∃ v, f v ≠ v := by
  let N := fun a => Finset.univ.filter (G.Adj a)
  have hn (x y : V) : y ∈ N x ↔ G.Adj x y := by simp [N]
  have h (x : V) : (N x).card = 30 := by
    have t := hd x
    rw [Multiset.countP_eq_card_filter, ← Finset.filter_val] at t
    exact t
  have c (x y : V) (ne : x ≠ y) :
      (N x ∩ N y).card = if G.Adj x y then 14 else 2 := by
    have t := hc x y ne
    rw [Multiset.countP_eq_card_filter, ← Finset.filter_val] at t
    rw [show N x ∩ N y = Finset.univ.filter (fun i => G.Adj x i ∧ G.Adj y i) by
      ext i; simp [hn]]
    exact t
  have p := grid_partition N hn h c
  obtain ⟨a⟩ := ‹Nonempty V›
  obtain ⟨b,hb⟩ := Finset.card_pos.mp (show 0 < (N a).card by rw [h]; decide)
  have e := (hn a b).mp hb
  refine matched_cliques G (fun z => z = a ∨ (G.Adj a z ∧ ¬(b = z ∨ G.Adj b z))) (fun z => z = b ∨ (G.Adj b z ∧ ¬(a = z ∨ G.Adj a z)))
    (fun _ _ => grid_line_complete p e) (fun _ _ => grid_line_complete p e.symm)
    (fun _ => grid_disjoint e) ⟨a,.inl rfl⟩ (fun _ => grid_match p N hn c e)
    (fun _ => grid_match p N hn c e.symm) ?_
  exact fun _ _ _ hx hy xy u v => ⟨grid_outside p e hx hy xy u v,
    grid_outside p e.symm hy hx xy.symm v u⟩

end Grid

section IntegerSums

variable {n : ℕ} {zs : Finset (Fin n) → (Fin n → ℤ) → ℤ}
  (z₀ : zs = fun C f => ((List.finRange n).map fun i => if i ∈ C then f i else 0).sum)

variable {C D : Finset (Fin n)}

include z₀ in
lemma zu (f : Fin n → ℤ) :
    zs Finset.univ f = ((List.finRange n).map f).sum := by simp [z₀]

include z₀ in
lemma zext {f g : Fin n → ℤ} (h : ∀ i ∈ C, f i = g i) : zs C f = zs C g := by
  have e (x : Fin n) : (if x ∈ C then f x else 0) = if x ∈ C then g x else 0 := by
    split <;> grind
  simp only [z₀, e]

include z₀ in
lemma zadd (C : Finset (Fin n)) (f g : Fin n → ℤ) :
    zs C (fun i => f i + g i) = zs C f + zs C g := by
  have e (i : Fin n) : (if i ∈ C then f i + g i else 0) =
      (if i ∈ C then f i else 0) + (if i ∈ C then g i else 0) := by split <;> simp
  simp only [z₀, e, List.sum_map_add]

include z₀ in
lemma zl (C : Finset (Fin n)) (a : ℤ) (f : Fin n → ℤ) :
    zs C (fun i => a * f i) = a * zs C f := by
  have e (i : Fin n) : (if i ∈ C then a * f i else 0) =
      a * (if i ∈ C then f i else 0) := by split <;> simp
  simp only [z₀, e, list_scale]

include z₀ in
lemma zr (C : Finset (Fin n)) (f : Fin n → ℤ) (a : ℤ) :
    zs C (fun i => f i * a) = zs C f * a := by
  simp only [Int.mul_comm _ a, (zl z₀)]

include z₀ in
lemma zsub (C : Finset (Fin n)) (f g : Fin n → ℤ) :
    zs C (fun i => f i - g i) = zs C f - zs C g := by
  simp only [Int.sub_eq_add_neg, ← Int.neg_one_mul (g _), (zadd z₀), (zl z₀)]
  simp

include z₀ in
lemma zconst (C : Finset (Fin n)) (a : ℤ) :
    zs C (fun _ => a) = (C.card : ℤ) * a := by
  have e (i : Fin n) : (if i ∈ C then a else 0) =
      (if i ∈ C then 1 else 0) * a := by split <;> simp
  have g : zs Finset.univ (fun i => if i ∈ C then 1 else 0) = (C.card : ℤ) :=
    total_set (zu z₀) C
  rw [(zu z₀)] at g
  simp only [z₀,e,Int.mul_comm _ a,list_scale,g]

include z₀ in
lemma zval (f : Fin n → ℤ) (a : ℤ) (h : ∀ i ∈ C, f i = a) :
    zs C f = (C.card : ℤ) * a :=
  (zext z₀ (g := fun _ => a) h).trans ((zconst z₀) C a)

include z₀ in
lemma zswap (C D : Finset (Fin n)) (f : Fin n → Fin n → ℤ) :
    zs C (fun i => zs D (fun j => f i j)) = zs D (fun j => zs C (fun i => f i j)) := by
  have put (a : Fin n) (E F : Finset (Fin n)) (g : Fin n → ℤ) :
      (if a ∈ E then zs F g else 0) =
      zs Finset.univ (fun i => if a ∈ E ∧ i ∈ F then g i else 0) := by
    by_cases ha : a ∈ E
    · simp [z₀,ha]
    · simp [ha,(zconst z₀)]
  have cv (E : Finset (Fin n)) (g : Fin n → ℤ) :
      zs E g = zs Finset.univ (fun i => if i ∈ E then g i else 0) := by simp [z₀]
  rw [cv C, cv D (fun j => zs C (fun i => f i j))]
  simp only [put]
  rw [total_swap (zu z₀)]
  simp only [and_comm]

include z₀ in
lemma zcut (C : Finset (Fin n)) (f : Fin n → ℤ) :
    zs Finset.univ (fun i => (if i ∈ C then 1 else 0) * f i) = zs C f := by
  simp [z₀]

include z₀ in
lemma zfilter (C : Finset (Fin n)) (p : Fin n → Prop) [DecidablePred p] (f : Fin n → ℤ) :
    zs C (fun i => (if p i then 1 else 0) * f i) = zs (C.filter p) f := by
  rw [z₀]
  apply congrArg List.sum
  apply congrArg (fun l : Fin n → ℤ => (List.finRange n).map l)
  funext i
  by_cases h : p i <;> by_cases m : i ∈ C <;> simp [m,h]

include z₀ in
lemma zcard (C : Finset (Fin n)) (p : Fin n → Prop) [DecidablePred p] :
    zs C (fun i => if p i then 1 else 0) = ((C.filter p).card : ℤ) := by
  simpa only [Int.mul_one, (zconst z₀)] using (zfilter z₀) C p (fun _ => 1)

include z₀ in
lemma zpos (f : Fin n → ℤ) (h : ∀ i ∈ C, 0 ≤ f i) : 0 ≤ zs C f := by
  rw [← (zcut z₀)]
  apply total_nonneg (zu z₀)
  intro i
  split
  · rw [Int.one_mul]; exact h i ‹_›
  · simp

include z₀ in
lemma zle {f g : Fin n → ℤ} (h : ∀ i ∈ C, f i ≤ g i) : zs C f ≤ zs C g := by
  have t := zpos z₀ (C := C) (fun i => g i - f i) (fun i hi => Int.sub_nonneg.mpr (h i hi))
  rw [(zsub z₀)] at t
  omega

include z₀ in
lemma ztight (f : Fin n → ℤ) (h : ∀ i ∈ C, 0 ≤ f i) (hz : zs C f = 0) (i : Fin n)
    (hi : i ∈ C) : f i = 0 := by
  rw [← (zcut z₀)] at hz
  have he := total_vanish (zu z₀) _ (by
    intro j
    split
    · rw [Int.one_mul]; exact h j ‹_›
    · simp) hz i
  simpa [hi] using he

include z₀ in
lemma zany (f : Fin n → ℤ) (h : zs C f ≠ 0) : ∃ i ∈ C, f i ≠ 0 := by
  by_contra e
  have eq := zval z₀ (C := C) f 0 (fun i hi => Classical.byContradiction fun t => e ⟨i,hi,t⟩)
  apply h
  simpa using eq

include z₀ in
lemma zprod (C D : Finset (Fin n)) (f g : Fin n → ℤ) :
    zs C f * zs D g = zs C (fun i => zs D (fun j => f i * g j)) := by
  simp only [(zl z₀), (zr z₀)]

end IntegerSums

section SpinFrames

variable {n : ℕ} {zs : Finset (Fin n) → (Fin n → ℤ) → ℤ}
  (z₀ : zs = fun C f => ((List.finRange n).map fun i => if i ∈ C then f i else 0).sum)

variable {H : Fin n → Fin n → ℤ} {s : ℤ} {C D : Finset (Fin n)}

lemma spin_diag (h : (n = 256 ∧ s ≠ 0 ∧ (∀ i, H i i = 1) ∧ (∀ i j, H i j = H j i) ∧
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧
  (∀ i j, i ≠ j → zs Finset.univ (fun x => H i x * H j x) = 0) ∧
  (∀ i j k, zs Finset.univ (fun x => H i x * (H j x * H k x)) =
      s * H i j * H i k * H j k))) (i : Fin n) : H i i = 1 := h.2.2.1 i

lemma spin_sym (h : (n = 256 ∧ s ≠ 0 ∧ (∀ i, H i i = 1) ∧ (∀ i j, H i j = H j i) ∧
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧
  (∀ i j, i ≠ j → zs Finset.univ (fun x => H i x * H j x) = 0) ∧
  (∀ i j k, zs Finset.univ (fun x => H i x * (H j x * H k x)) =
      s * H i j * H i k * H j k))) (i j : Fin n) : H i j = H j i := h.2.2.2.1 i j

lemma spin_sign (h : (n = 256 ∧ s ≠ 0 ∧ (∀ i, H i i = 1) ∧ (∀ i j, H i j = H j i) ∧
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧
  (∀ i j, i ≠ j → zs Finset.univ (fun x => H i x * H j x) = 0) ∧
  (∀ i j k, zs Finset.univ (fun x => H i x * (H j x * H k x)) =
      s * H i j * H i k * H j k))) (i j : Fin n) :
    H i j = 1 ∨ H i j = -1 := h.2.2.2.2.1 i j

lemma spin_sq (h : (n = 256 ∧ s ≠ 0 ∧ (∀ i, H i i = 1) ∧ (∀ i j, H i j = H j i) ∧
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧
  (∀ i j, i ≠ j → zs Finset.univ (fun x => H i x * H j x) = 0) ∧
  (∀ i j k, zs Finset.univ (fun x => H i x * (H j x * H k x)) =
      s * H i j * H i k * H j k))) (i j : Fin n) : H i j * H i j = 1 := by
  rcases (spin_sign (zs := zs)) h i j with e | e <;> rw [e] <;> decide

lemma spin_orth (h : (n = 256 ∧ s ≠ 0 ∧ (∀ i, H i i = 1) ∧ (∀ i j, H i j = H j i) ∧
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧
  (∀ i j, i ≠ j → zs Finset.univ (fun x => H i x * H j x) = 0) ∧
  (∀ i j k, zs Finset.univ (fun x => H i x * (H j x * H k x)) =
      s * H i j * H i k * H j k))) (i j : Fin n) (e : i ≠ j) :
    zs Finset.univ (fun x => H i x * H j x) = 0 := h.2.2.2.2.2.1 i j e

lemma spin_tri (h : (n = 256 ∧ s ≠ 0 ∧ (∀ i, H i i = 1) ∧ (∀ i j, H i j = H j i) ∧
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧
  (∀ i j, i ≠ j → zs Finset.univ (fun x => H i x * H j x) = 0) ∧
  (∀ i j k, zs Finset.univ (fun x => H i x * (H j x * H k x)) =
      s * H i j * H i k * H j k))) (i j k : Fin n) :
    zs Finset.univ (fun x => H i x * (H j x * H k x)) =
      s * H i j * H i k * H j k := h.2.2.2.2.2.2 i j k

lemma spin_sum (h : (n = 256 ∧ s ≠ 0 ∧ (∀ i, H i i = 1) ∧ (∀ i j, H i j = H j i) ∧
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧
  (∀ i j, i ≠ j → zs Finset.univ (fun x => H i x * H j x) = 0) ∧
  (∀ i j k, zs Finset.univ (fun x => H i x * (H j x * H k x)) =
      s * H i j * H i k * H j k))) (i : Fin n) : zs Finset.univ (H i) = s := by
  simpa only [(spin_sq (zs := zs)) h, (spin_diag (zs := zs)) h, Int.mul_one] using (spin_tri (zs := zs)) h i i i

lemma spin_n (h : (n = 256 ∧ s ≠ 0 ∧ (∀ i, H i i = 1) ∧ (∀ i j, H i j = H j i) ∧
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧
  (∀ i j, i ≠ j → zs Finset.univ (fun x => H i x * H j x) = 0) ∧
  (∀ i j k, zs Finset.univ (fun x => H i x * (H j x * H k x)) =
      s * H i j * H i k * H j k))) :
    ((Finset.univ : Finset (Fin n)).card : ℤ) = 256 := by
  rw [Finset.card_univ, Fintype.card_fin, h.1]; rfl

include z₀ in
lemma spin_four (h : (n = 256 ∧ s ≠ 0 ∧ (∀ i, H i i = 1) ∧ (∀ i j, H i j = H j i) ∧
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧
  (∀ i j, i ≠ j → zs Finset.univ (fun x => H i x * H j x) = 0) ∧
  (∀ i j k, zs Finset.univ (fun x => H i x * (H j x * H k x)) =
      s * H i j * H i k * H j k))) (i j a b : Fin n) (e : (zs Finset.univ (fun u₀ => H i u₀ * H j u₀ * (H a u₀ * H b u₀))) ≠ 0) :
    H i j = H a b ∧ H i a = H j b ∧ H i b = H j a := by
  have r := four_via_spin (zu z₀) ((spin_sym (zs := zs)) h) h.2.1 ((spin_tri (zs := zs)) h)
  refine ⟨Classical.byContradiction fun t => e (r i j a b t),?_,?_⟩
  · by_contra t
    apply e
    refine Eq.trans ?_ (r i a j b t)
    apply (zext z₀)
    intro x _
    grind only
  · by_contra t
    apply e
    refine Eq.trans ?_ (r i b j a t)
    apply (zext z₀)
    intro x _
    grind only

include z₀ in
lemma spin_gram (h : (n = 256 ∧ s ≠ 0 ∧ (∀ i, H i i = 1) ∧ (∀ i j, H i j = H j i) ∧
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧
  (∀ i j, i ≠ j → zs Finset.univ (fun x => H i x * H j x) = 0) ∧
  (∀ i j k, zs Finset.univ (fun x => H i x * (H j x * H k x)) =
      s * H i j * H i k * H j k))) (i j : Fin n) :
    zs Finset.univ (fun x => H i x * H j x) = 256 * (if j = i then 1 else 0) := by
  by_cases e : j = i
  · subst j
    simp only [(spin_sq (zs := zs)) h,(zconst z₀),(spin_n (zs := zs)) h,if_true]
  · simp [(spin_orth (zs := zs)) h i j (Ne.symm e),e]

include z₀ in
lemma spin_linear (h : (n = 256 ∧ s ≠ 0 ∧ (∀ i, H i i = 1) ∧ (∀ i j, H i j = H j i) ∧
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧
  (∀ i j, i ≠ j → zs Finset.univ (fun x => H i x * H j x) = 0) ∧
  (∀ i j k, zs Finset.univ (fun x => H i x * (H j x * H k x)) =
      s * H i j * H i k * H j k))) (C : Finset (Fin n)) (f : Fin n → ℤ) :
    zs Finset.univ (fun y => zs C (fun i => f i * H y i)) = zs C f * s := by
  rw [(zswap z₀)]
  have e (i : Fin n) : zs Finset.univ (fun y => H y i) = s := by
    simp only [(spin_sym (zs := zs)) h _ i,(spin_sum (zs := zs)) h]
  simp only [(zl z₀),e,(zr z₀)]

include z₀ in
lemma spin_pair (h : (n = 256 ∧ s ≠ 0 ∧ (∀ i, H i i = 1) ∧ (∀ i j, H i j = H j i) ∧
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧
  (∀ i j, i ≠ j → zs Finset.univ (fun x => H i x * H j x) = 0) ∧
  (∀ i j k, zs Finset.univ (fun x => H i x * (H j x * H k x)) =
      s * H i j * H i k * H j k))) (C D : Finset (Fin n)) (f g : Fin n → ℤ) :
    zs Finset.univ (fun y => zs C (fun i => f i * H y i) * zs D (fun j => g j * H y j)) =
      256 * zs (C ∩ D) (fun i => f i * g i) := by
  have p (i j : Fin n) : zs Finset.univ (fun y => f i * H y i * (g j * H y j)) =
      (f i * g j) * (256 * (if j = i then 1 else 0)) := by
    rw [← (spin_gram z₀) h i j, ← (zl z₀)]
    apply (zext z₀)
    intro y _
    rw [(spin_sym (zs := zs)) h y i, (spin_sym (zs := zs)) h y j]
    grind only
  simp only [(zprod z₀)]
  rw [(zswap z₀)]
  have t (i : Fin n) :
      zs Finset.univ (fun y => zs D (fun j => f i * H y i * (g j * H y j))) =
        256 * ((if i ∈ D then 1 else 0) * (f i * g i)) := by
    rw [(zswap z₀)]
    simp only [p]
    rw [← (zcut z₀)]
    have b (j : Fin n) : (if j ∈ D then 1 else 0) *
        (f i * g j * (256 * (if j = i then 1 else 0))) =
        (if j = i then 1 else 0) * (256 * ((if i ∈ D then 1 else 0) * (f i * g i))) := by
      by_cases e : j = i
      · subst j; grind only
      · simp [e]
    simp only [b, total_single (zu z₀)]
  have cd : C.filter (fun i => i ∈ D) = C ∩ D := by ext; simp
  simp only [t]
  rw [(zl z₀),(zfilter z₀),cd]

include z₀ in
lemma spin_cubic (h : (n = 256 ∧ s ≠ 0 ∧ (∀ i, H i i = 1) ∧ (∀ i j, H i j = H j i) ∧
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧
  (∀ i j, i ≠ j → zs Finset.univ (fun x => H i x * H j x) = 0) ∧
  (∀ i j k, zs Finset.univ (fun x => H i x * (H j x * H k x)) =
      s * H i j * H i k * H j k))) (C : Finset (Fin n)) (f : Fin n → ℤ) :
    zs Finset.univ (fun y => (zs C (fun i => f i * H y i)) ^ 3) =
      zs C (fun i => zs C (fun j => zs C (fun k =>
        f i * f j * f k * (s * H i j * H i k * H j k)))) := by
  have t (z : ℤ) : z ^ 3 = z * (z * z) := by grind only
  simp only [t, (zprod z₀)]
  simp only [← (zl z₀)]
  rw [(zswap z₀)]
  apply (zext z₀)
  intro i _
  rw [(zswap z₀)]
  apply (zext z₀)
  intro j _
  rw [(zswap z₀)]
  apply (zext z₀)
  intro k _
  rw [← (spin_tri (zs := zs)) h i j k, ← (zl z₀)]
  apply (zext z₀)
  intro y _
  rw [(spin_sym (zs := zs)) h y i,(spin_sym (zs := zs)) h y j,(spin_sym (zs := zs)) h y k]
  grind only

include z₀ in
lemma wave_moments (h : (n = 256 ∧ s ≠ 0 ∧ (∀ i, H i i = 1) ∧ (∀ i j, H i j = H j i) ∧
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧
  (∀ i j, i ≠ j → zs Finset.univ (fun x => H i x * H j x) = 0) ∧
  (∀ i j k, zs Finset.univ (fun x => H i x * (H j x * H k x)) =
      s * H i j * H i k * H j k))) (C : Finset (Fin n)) :
    zs Finset.univ ((fun u₁ => zs C (H u₁))) = (C.card : ℤ) * s ∧
    zs Finset.univ (fun i => (zs C (H i)) ^ 2) = 256 * (C.card : ℤ) ∧
    zs Finset.univ (fun i => (zs C (H i)) ^ 3) =
      zs C (fun i => zs C (fun j => zs C (fun k => s * H i j * H i k * H j k))) := by
  refine ⟨?_,?_,?_⟩
  · simpa only [Int.one_mul, (zconst z₀), Int.mul_one] using (spin_linear z₀) h C (fun _ => 1)
  · simpa only [ int_sq, Int.one_mul, Finset.inter_self, (zconst z₀), Int.mul_one] using
      (spin_pair z₀) h C C (fun _ => 1) (fun _ => 1)
  · simpa only [ Int.one_mul] using (spin_cubic z₀) h C (fun _ => 1)

include z₀ in
lemma corr_moments (h : (n = 256 ∧ s ≠ 0 ∧ (∀ i, H i i = 1) ∧ (∀ i j, H i j = H j i) ∧
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧
  (∀ i j, i ≠ j → zs Finset.univ (fun x => H i x * H j x) = 0) ∧
  (∀ i j k, zs Finset.univ (fun x => H i x * (H j x * H k x)) =
      s * H i j * H i k * H j k))) (C : Finset (Fin n)) (x : Fin n) :
    zs Finset.univ ((fun u₁ => zs C (fun u₀ => H x u₀ * H u₁ u₀))) = (zs C (H x)) * s ∧
    zs Finset.univ (fun i => (zs C (fun u₀ => H x u₀ * H i u₀)) ^ 2) = 256 * (C.card : ℤ) := by
  refine ⟨(spin_linear z₀) h C (H x),?_⟩
  simpa only [int_sq,(spin_sq (zs := zs)) h,Finset.inter_self,(zconst z₀),Int.mul_one] using
    (spin_pair z₀) h C C (H x) (H x)

end SpinFrames

section SaturatedSets

variable {n : ℕ} {zs : Finset (Fin n) → (Fin n → ℤ) → ℤ}
  (z₀ : zs = fun C f => ((List.finRange n).map fun i => if i ∈ C then f i else 0).sum)

variable {H : Fin n → Fin n → ℤ} {s : ℤ} {C B : Finset (Fin n)}

include z₀ in
lemma signed_bound (C : Finset (Fin n)) (f : Fin n → ℤ)
    (h : ∀ i, f i = 1 ∨ f i = -1) :
    -(C.card : ℤ) ≤ zs C f ∧ zs C f ≤ (C.card : ℤ) := by
  have lo := zle z₀ (C := C) (f := fun _ => -1) (g := f) (fun i _ => by have := h i; omega)
  have hi := zle z₀ (C := C) (f := f) (g := fun _ => 1) (fun i _ => by have := h i; omega)
  rw [(zconst z₀)] at lo hi
  omega

include z₀ in
lemma signed_full (C : Finset (Fin n)) (f : Fin n → ℤ)
    (h : ∀ i, f i = 1 ∨ f i = -1) {d : ℤ} (hd : d * d = 1)
    (he : zs C f = (C.card : ℤ) * d) : ∀ i ∈ C, f i = d := by
  have signs : d = 1 ∨ d = -1 := by
    have eq : (d - 1) * (d + 1) = 0 := by grind only
    rcases Int.mul_eq_zero.mp eq with e | e <;> omega
  have p (i : Fin n) (_ : i ∈ C) : 0 ≤ 1 - d * f i := by
    rcases signs with h1 | h1 <;> rw [h1] <;> have := h i <;> omega
  have e : zs C (fun i => 1 - d * f i) = 0 := by
    rw [(zsub z₀), (zconst z₀), (zl z₀), he]
    grind only
  intro i hi
  have m := (ztight z₀) _ p e i hi
  grind only

lemma signmul {x y : ℤ} (a : x = 1 ∨ x = -1) (b : y = 1 ∨ y = -1) :
    x * y = 1 ∨ x * y = -1 := by
  rcases a with rfl | rfl <;> rcases b with rfl | rfl <;> decide

include z₀ in
lemma corr_bound (h : (n = 256 ∧ s ≠ 0 ∧ (∀ i, H i i = 1) ∧ (∀ i j, H i j = H j i) ∧
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧
  (∀ i j, i ≠ j → zs Finset.univ (fun x => H i x * H j x) = 0) ∧
  (∀ i j k, zs Finset.univ (fun x => H i x * (H j x * H k x)) =
      s * H i j * H i k * H j k))) (C : Finset (Fin n)) (x y : Fin n) :
    -(C.card : ℤ) ≤ (zs C (fun u₀ => H x u₀ * H y u₀)) ∧ (zs C (fun u₀ => H x u₀ * H y u₀)) ≤ (C.card : ℤ) :=
  (signed_bound z₀) C _ (fun i => signmul ((spin_sign (zs := zs)) h x i) ((spin_sign (zs := zs)) h y i))

include z₀ in
lemma corr_full (h : (n = 256 ∧ s ≠ 0 ∧ (∀ i, H i i = 1) ∧ (∀ i j, H i j = H j i) ∧
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧
  (∀ i j, i ≠ j → zs Finset.univ (fun x => H i x * H j x) = 0) ∧
  (∀ i j k, zs Finset.univ (fun x => H i x * (H j x * H k x)) =
      s * H i j * H i k * H j k))) (C : Finset (Fin n)) (x y : Fin n)
    (e : (zs C (fun u₀ => H x u₀ * H y u₀)) = C.card ∨ (zs C (fun u₀ => H x u₀ * H y u₀)) = -(C.card : ℤ)) :
    ∃ d : ℤ, d*d=1 ∧ ∀ i ∈ C, H x i = d * H y i := by
  obtain ⟨d,hd,g⟩ : ∃ d : ℤ, d*d=1 ∧ (zs C (fun u₀ => H x u₀ * H y u₀)) = (C.card : ℤ) * d := by
    rcases e with e | e
    · exact ⟨1,by decide,by omega⟩
    · exact ⟨-1,by decide,by omega⟩
  refine ⟨d,hd,?_⟩
  intro i hi
  have t := (signed_full z₀) C _ (fun i => signmul ((spin_sign (zs := zs)) h x i) ((spin_sign (zs := zs)) h y i)) hd g i hi
  have := (spin_sq (zs := zs)) h y i
  grind only

include z₀ in
lemma corr_diag (h : (n = 256 ∧ s ≠ 0 ∧ (∀ i, H i i = 1) ∧ (∀ i j, H i j = H j i) ∧
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧
  (∀ i j, i ≠ j → zs Finset.univ (fun x => H i x * H j x) = 0) ∧
  (∀ i j k, zs Finset.univ (fun x => H i x * (H j x * H k x)) =
      s * H i j * H i k * H j k))) (C : Finset (Fin n)) (x : Fin n) :
    (zs C (fun u₀ => H x u₀ * H x u₀)) = C.card := by simp only [ (spin_sq (zs := zs)) h, (zconst z₀), Int.mul_one]

include z₀ in
lemma corr_sym (H : Fin n → Fin n → ℤ) (C : Finset (Fin n)) (x y : Fin n) :
    (zs C (fun u₀ => H x u₀ * H y u₀)) = (zs C (fun u₀ => H y u₀ * H x u₀)) := by
  exact (zext z₀) (fun i _ => Int.mul_comm _ _)

include z₀ in
lemma positive_eight (h : (n = 256 ∧ (-16) ≠ 0 ∧ (∀ i, H i i = 1) ∧ (∀ i j, H i j = H j i) ∧
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧
  (∀ i j, i ≠ j → zs Finset.univ (fun x => H i x * H j x) = 0) ∧
  (∀ i j k, zs Finset.univ (fun x => H i x * (H j x * H k x)) =
      (-16) * H i j * H i k * H j k))) (hc : C.card = 8)
    (hp : ∀ x ∈ C, ∀ y ∈ C, H x y = 1) :
    ∀ x, (x ∈ C → (zs C (H x)) = 8) ∧
         (x ∉ C → (zs C (H x)) = 0 ∨ (zs C (H x)) = -8) := by
  obtain ⟨_,m2,m3⟩ := (wave_moments z₀) h C
  have e (x : Fin n) (hx : x ∈ C) : (zs C (H x)) = 8 := by
    rw [(zval z₀) _ 1 (hp x hx), hc]; rfl
  have p3 : zs Finset.univ (fun x => (zs C (H x)) ^ 3) = 8 * (8 * (8 * (-16))) := by
    rw [m3, ← show (C.card : ℤ) = 8 by omega]
    apply (zval z₀)
    intro i hi
    apply (zval z₀)
    intro j hj
    apply (zval z₀)
    intro k hk
    rw [hp i hi j hj, hp i hi k hk, hp j hj k hk]
    decide
  let F := fun x => (zs C (H x)) ^ 3 + 8 * (zs C (H x)) ^ 2 -
    1024 * (if x ∈ C then 1 else 0)
  have p (x : Fin n) (_ : x ∈ Finset.univ) : 0 ≤ F x := by
    by_cases g : x ∈ C
    · simp [F,e x g,g]
    have b := ((signed_bound z₀) C (H x) ((spin_sign (zs := zs)) h x)).1
    change -(C.card : ℤ) ≤ (zs C (H x)) at b
    have a := Int.mul_nonneg (Int.sq_nonneg ((zs C (H x))))
      (show 0 ≤ (zs C (H x)) + 8 by omega)
    simp only [F,if_neg g,Int.mul_zero,Int.sub_zero]
    grind only
  have r : zs Finset.univ F = 0 := by
    simp only [F,(zsub z₀),(zadd z₀),(zl z₀),p3,m2,total_set (zu z₀),hc]
    decide
  intro x
  refine ⟨e x,?_⟩
  intro hx
  have g := (ztight z₀) F p r x (Finset.mem_univ _)
  simp only [F,if_neg hx,Int.mul_zero,Int.sub_zero] at g
  have w : (zs C (H x)) * (zs C (H x)) * ((zs C (H x)) + 8) = 0 := by grind only
  simp only [Int.mul_eq_zero] at w
  omega

lemma wave_mem (H : Fin n → Fin n → ℤ) (C : Finset (Fin n)) (i : Fin n) :
    i ∈ (Finset.univ.filter (fun u₁ => zs C (H u₁) ≠ 0)) ↔ (zs C (H i)) ≠ 0 := by simp

include z₀ in
lemma eight_block (h : (n = 256 ∧ (-16) ≠ 0 ∧ (∀ i, H i i = 1) ∧ (∀ i j, H i j = H j i) ∧
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧
  (∀ i j, i ≠ j → zs Finset.univ (fun x => H i x * H j x) = 0) ∧
  (∀ i j k, zs Finset.univ (fun x => H i x * (H j x * H k x)) =
      (-16) * H i j * H i k * H j k))) (hc : C.card = 8)
    (hp : ∀ x ∈ C, ∀ y ∈ C, H x y = 1)
    (eb : B = (Finset.univ.filter (fun u₁ => zs C (H u₁) ≠ 0))) :
    C ⊆ B ∧ B.card = 32 ∧
    (∀ x, (zs C (H x)) = 16 * (if x ∈ C then 1 else 0) - 8 * (if x ∈ B then 1 else 0)) ∧
    (∀ a ∈ C, ∀ x ∈ B, H a x = if x ∈ C then 1 else -1) := by
  have w := (positive_eight z₀) h hc hp
  have b (x : Fin n) : x ∈ B ↔ (zs C (H x)) ≠ 0 := by rw [eb,(wave_mem (zs := zs))]
  have sub : C ⊆ B := fun i hi => (b i).mpr (by rw [(w i).1 hi]; decide)
  have nw (x : Fin n) (hx : x ∈ B) (t : x ∉ C) : (zs C (H x)) = -8 :=
    ((w x).2 t).resolve_left ((b x).mp hx)
  have eq (x : Fin n) : (zs C (H x)) = 16 * (if x ∈ C then 1 else 0) -
      8 * (if x ∈ B then 1 else 0) := by
    by_cases p : x ∈ C
    · simp [p,sub p,(w x).1 p]
    by_cases q : x ∈ B
    · simp [p,q,nw x q p]
    · simp [p,q,not_not.mp ((b x).not.mp q)]
  have sz : B.card = 32 := by
    have t := ((wave_moments z₀) h C).1
    rw [funext eq,(zsub z₀),(zl z₀),(zl z₀),total_set (zu z₀),total_set (zu z₀)] at t
    omega
  refine ⟨sub,sz,eq,?_⟩
  intro a ha x hx
  by_cases p : x ∈ C
  · simp [p,hp a ha x p]
  rw [if_neg p,(spin_sym (zs := zs)) h]
  exact (signed_full z₀) C (H x) ((spin_sign (zs := zs)) h x) (by decide : (-1:ℤ)*(-1)=1)
    (by rw [nw x hx p,hc]; rfl) a ha

end SaturatedSets

section BlockCorrelations

variable {n : ℕ} {zs : Finset (Fin n) → (Fin n → ℤ) → ℤ}
  (z₀ : zs = fun C f => ((List.finRange n).map fun i => if i ∈ C then f i else 0).sum)

variable {H : Fin n → Fin n → ℤ} {C B : Finset (Fin n)}

include z₀ in
lemma frame_build (h : (n = 256 ∧ (-16) ≠ 0 ∧ (∀ i, H i i = 1) ∧ (∀ i j, H i j = H j i) ∧
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧
  (∀ i j, i ≠ j → zs Finset.univ (fun x => H i x * H j x) = 0) ∧
  (∀ i j k, zs Finset.univ (fun x => H i x * (H j x * H k x)) =
      (-16) * H i j * H i k * H j k))) (hc : C.card = 8)
    (hp : ∀ x ∈ C, ∀ y ∈ C, H x y = 1) : (C.card = 8 ∧ ((Finset.univ.filter (fun u₁ => zs C (H u₁) ≠ 0))).card = 32 ∧ C ⊆ ((Finset.univ.filter (fun u₁ => zs C (H u₁) ≠ 0))) ∧
  (∀ x, (zs C (H x)) = 16 * (if x ∈ C then 1 else 0) - 8 * (if x ∈ ((Finset.univ.filter (fun u₁ => zs C (H u₁) ≠ 0))) then 1 else 0)) ∧
  (∀ a ∈ C, ∀ x ∈ ((Finset.univ.filter (fun u₁ => zs C (H u₁) ≠ 0))), H a x = if x ∈ C then 1 else -1)) := by
  obtain ⟨sub,sz,e,a⟩ := (eight_block z₀) h hc hp rfl
  exact ⟨hc,sz,sub,e,a⟩

include z₀ in
lemma frame_corr (h : (n = 256 ∧ (-16) ≠ 0 ∧ (∀ i, H i i = 1) ∧ (∀ i j, H i j = H j i) ∧
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧
  (∀ i j, i ≠ j → zs Finset.univ (fun x => H i x * H j x) = 0) ∧
  (∀ i j k, zs Finset.univ (fun x => H i x * (H j x * H k x)) =
      (-16) * H i j * H i k * H j k))) (t : (C.card = 8 ∧ B.card = 32 ∧ C ⊆ B ∧
  (∀ x, (zs C (H x)) = 16 * (if x ∈ C then 1 else 0) - 8 * (if x ∈ B then 1 else 0)) ∧
  (∀ a ∈ C, ∀ x ∈ B, H a x = if x ∈ C then 1 else -1))) (x y : Fin n) :
    (zs B (fun u₀ => H x u₀ * H y u₀)) = 2 * (1 + H x y) * (zs C (fun u₀ => H x u₀ * H y u₀)) := by
  have sym := sign_symmetric_sum (zu z₀) ((spin_sym (zs := zs)) h)
    (fun i => if i ∈ C then 1 else 0) (fun z => H x z * H y z)
  have w (z : Fin n) : zs Finset.univ
      (fun i => H z i * (if i ∈ C then 1 else 0)) = (zs C (H z)) := by
    simp only [Int.mul_comm (H z _),(zcut z₀)]
  have e (z : Fin n) : H z x * H z y = H x z * H y z := by
    rw [(spin_sym (zs := zs)) h z x,(spin_sym (zs := zs)) h z y]
  have p (z : Fin n) : (zs C (H z)) * (H x z * H y z) =
      16 * ((if z ∈ C then 1 else 0) * (H x z * H y z)) -
      8 * ((if z ∈ B then 1 else 0) * (H x z * H y z)) := by
    rw [t.2.2.2.1]; grind only
  have r (z : Fin n) : -16 * H z x * H z y * H x y =
      (-16 * H x y) * (H x z * H y z) := by rw [(spin_sym (zs := zs)) h z x,(spin_sym (zs := zs)) h z y]; grind only
  simp only [w,p,(zsub z₀),(zl z₀),(zcut z₀),(spin_tri (zs := zs)) h,r] at sym
  grind only

include z₀ in
lemma frame_out (h : (n = 256 ∧ (-16) ≠ 0 ∧ (∀ i, H i i = 1) ∧ (∀ i j, H i j = H j i) ∧
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧
  (∀ i j, i ≠ j → zs Finset.univ (fun x => H i x * H j x) = 0) ∧
  (∀ i j k, zs Finset.univ (fun x => H i x * (H j x * H k x)) =
      (-16) * H i j * H i k * H j k))) (t : (C.card = 8 ∧ B.card = 32 ∧ C ⊆ B ∧
  (∀ x, (zs C (H x)) = 16 * (if x ∈ C then 1 else 0) - 8 * (if x ∈ B then 1 else 0)) ∧
  (∀ a ∈ C, ∀ x ∈ B, H a x = if x ∈ C then 1 else -1))) {x : Fin n} (hx : x ∉ B)
    {i : Fin n} (hi : i ∈ B) : (zs B (fun u₀ => H x u₀ * H i u₀)) = 0 := by
  have e := t.2.2.2.1 x
  have xc : x ∉ C := fun v => hx (t.2.2.1 v)
  simp only [if_neg hx,if_neg xc,Int.mul_zero,Int.sub_zero] at e
  have r : (zs C (fun u₀ => H x u₀ * H i u₀)) = (zs C (H x)) * (if i ∈ C then 1 else -1) := by
    rw [← (zr z₀)]
    exact (zext z₀) fun a ha => by rw [(spin_sym (zs := zs)) h i a,t.2.2.2.2 a ha i hi]
  rw [(frame_corr z₀) h t,r,e,Int.zero_mul,Int.mul_zero]

include z₀ in
lemma frame_balance (h : (n = 256 ∧ (-16) ≠ 0 ∧ (∀ i, H i i = 1) ∧ (∀ i j, H i j = H j i) ∧
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧
  (∀ i j, i ≠ j → zs Finset.univ (fun x => H i x * H j x) = 0) ∧
  (∀ i j k, zs Finset.univ (fun x => H i x * (H j x * H k x)) =
      (-16) * H i j * H i k * H j k))) (t : (C.card = 8 ∧ B.card = 32 ∧ C ⊆ B ∧
  (∀ x, (zs C (H x)) = 16 * (if x ∈ C then 1 else 0) - 8 * (if x ∈ B then 1 else 0)) ∧
  (∀ a ∈ C, ∀ x ∈ B, H a x = if x ∈ C then 1 else -1))) {x : Fin n}
    (hx : x ∉ B) : (zs B (H x)) = 0 := by
  have xc : x ∉ C := fun v => hx (t.2.2.1 v)
  have g := t.2.2.2.1 x
  simp only [if_neg hx,if_neg xc,Int.mul_zero,Int.sub_zero] at g
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < C.card by rw [t.1]; decide)
  have e := (frame_out z₀) h t hx (t.2.2.1 hi)
  have r : (zs B (fun u₀ => H x u₀ * H i u₀)) =
      zs B (fun j => 2 * ((if j ∈ C then 1 else 0) * H x j) - H x j) := by
    apply (zext z₀)
    intro j hj
    rw [t.2.2.2.2 i hi j hj]
    split <;> grind only
  have sub : B.filter (fun j => j ∈ C) = C := by
    ext j
    rw [Finset.mem_filter]
    exact ⟨fun v => v.2,fun v => ⟨t.2.2.1 v,v⟩⟩
  rw [r,(zsub z₀),(zl z₀),(zfilter z₀),sub] at e
  omega

include z₀ in
lemma frame_inner (h : (n = 256 ∧ (-16) ≠ 0 ∧ (∀ i, H i i = 1) ∧ (∀ i j, H i j = H j i) ∧
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧
  (∀ i j, i ≠ j → zs Finset.univ (fun x => H i x * H j x) = 0) ∧
  (∀ i j k, zs Finset.univ (fun x => H i x * (H j x * H k x)) =
      (-16) * H i j * H i k * H j k))) (t : (C.card = 8 ∧ B.card = 32 ∧ C ⊆ B ∧
  (∀ x, (zs C (H x)) = 16 * (if x ∈ C then 1 else 0) - 8 * (if x ∈ B then 1 else 0)) ∧
  (∀ a ∈ C, ∀ x ∈ B, H a x = if x ∈ C then 1 else -1)))
    {i j : Fin n} (hi : i ∈ B) (hj : j ∈ B) (a : H i j = 1) :
    (zs B (fun u₀ => H i u₀ * H j u₀)) = 32 := by
  have same : i ∈ C ↔ j ∈ C := by
    constructor
    · intro m
      rw [t.2.2.2.2 i m j hj] at a
      split at a <;> first | assumption | contradiction
    · intro m
      rw [(spin_sym (zs := zs)) h, t.2.2.2.2 j m i hi] at a
      split at a <;> first | assumption | contradiction
  have w : (zs C (fun u₀ => H i u₀ * H j u₀)) = 8 := by
    rw [(zval z₀) _ 1 ?_,t.1]
    · rfl
    intro z hz
    rw [(spin_sym (zs := zs)) h i z,(spin_sym (zs := zs)) h j z,t.2.2.2.2 z hz i hi,t.2.2.2.2 z hz j hj]
    simp only [same]
    split <;> decide
  rw [(frame_corr z₀) h t,a,w]; decide

include z₀ in
lemma frame_rows (h : (n = 256 ∧ (-16) ≠ 0 ∧ (∀ i, H i i = 1) ∧ (∀ i j, H i j = H j i) ∧
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧
  (∀ i j, i ≠ j → zs Finset.univ (fun x => H i x * H j x) = 0) ∧
  (∀ i j k, zs Finset.univ (fun x => H i x * (H j x * H k x)) =
      (-16) * H i j * H i k * H j k))) (t : (C.card = 8 ∧ B.card = 32 ∧ C ⊆ B ∧
  (∀ x, (zs C (H x)) = 16 * (if x ∈ C then 1 else 0) - 8 * (if x ∈ B then 1 else 0)) ∧
  (∀ a ∈ C, ∀ x ∈ B, H a x = if x ∈ C then 1 else -1)))
    {i j : Fin n} (hi : i ∈ B) (hj : j ∈ B) (a : H i j = 1) :
    ∀ z ∈ B, H i z = H j z := by
  have e := (signed_full z₀) B _ (fun v => signmul ((spin_sign (zs := zs)) h i v) ((spin_sign (zs := zs)) h j v))
    (by decide : (1:ℤ)*1=1) (by
      change (zs B (fun u₀ => H i u₀ * H j u₀)) = _
      rw [(frame_inner z₀) h t hi hj a,t.2.1]; rfl)
  intro v hv
  have p := e v hv
  have q := (spin_sq (zs := zs)) h j v
  grind only

include z₀ in
lemma frame_cube (h : (n = 256 ∧ (-16) ≠ 0 ∧ (∀ i, H i i = 1) ∧ (∀ i j, H i j = H j i) ∧
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧
  (∀ i j, i ≠ j → zs Finset.univ (fun x => H i x * H j x) = 0) ∧
  (∀ i j k, zs Finset.univ (fun x => H i x * (H j x * H k x)) =
      (-16) * H i j * H i k * H j k))) (t : (C.card = 8 ∧ B.card = 32 ∧ C ⊆ B ∧
  (∀ x, (zs C (H x)) = 16 * (if x ∈ C then 1 else 0) - 8 * (if x ∈ B then 1 else 0)) ∧
  (∀ a ∈ C, ∀ x ∈ B, H a x = if x ∈ C then 1 else -1)))
    {x : Fin n} (hx : x ∉ B) :
    zs Finset.univ (fun i => (zs B (fun u₀ => H x u₀ * H i u₀)) ^ 3) = 0 := by
  have z := (frame_balance z₀) h t hx
  have w (i : Fin n) (hi : i ∈ B) (j : Fin n) (hj : j ∈ B) :
      zs B (fun v => H x v * (H i v * H j v)) = 0 := by
    rcases (spin_sign (zs := zs)) h i j with p | p
    · refine Eq.trans ?_ z
      apply (zext z₀)
      intro v hv
      rw [(frame_rows z₀) h t hi hj p v hv,(spin_sq (zs := zs)) h,Int.mul_one]
    have q := (frame_out z₀) h t hx hi
    have r := (frame_out z₀) h t hx hj
    have g : zs B (fun v => 0 - H x v - H x v * H i v - H x v * H j v) = 0 := by
      rw [(zsub z₀),(zsub z₀),(zsub z₀),(zconst z₀),z,q,r]
      simp
    refine Eq.trans ?_ g
    apply (zext z₀)
    intro v hv
    have m : H i v = -1 ∨ H j v = -1 := by
      rcases (spin_sign (zs := zs)) h i v with b | b
      · right
        rw [(spin_sym (zs := zs)) h j v,← (frame_rows z₀) h t hi hv b j hj,p]
      · exact .inl b
    rcases m with m | m <;> rw [m] <;> grind only
  have a (i : Fin n) (hi : i ∈ B) (j : Fin n) (hj : j ∈ B) :
      zs B (fun k => H x i * H x j * H x k * (-16 * H i j * H i k * H j k)) = 0 := by
    have e (k : Fin n) : H x i * H x j * H x k * (-16 * H i j * H i k * H j k) =
        (H x i * H x j * (-16 * H i j)) * (H x k * (H i k * H j k)) := by grind only
    simp only [e,(zl z₀),w i hi j hj,Int.mul_zero]
  rw [(spin_cubic z₀) h B (H x)]
  rw [(zval z₀) _ 0 ?_, Int.mul_zero]
  intro i hi
  rw [(zval z₀) _ 0 (a i hi),Int.mul_zero]

end BlockCorrelations

section TraceQuantization

variable {n : ℕ} {zs : Finset (Fin n) → (Fin n → ℤ) → ℤ}
  (z₀ : zs = fun C f => ((List.finRange n).map fun i => if i ∈ C then f i else 0).sum)

variable {H : Fin n → Fin n → ℤ} {C B : Finset (Fin n)}

include z₀ in
lemma frame_four (h : (n = 256 ∧ (-16) ≠ 0 ∧ (∀ i, H i i = 1) ∧ (∀ i j, H i j = H j i) ∧
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧
  (∀ i j, i ≠ j → zs Finset.univ (fun x => H i x * H j x) = 0) ∧
  (∀ i j k, zs Finset.univ (fun x => H i x * (H j x * H k x)) =
      (-16) * H i j * H i k * H j k))) (t : (C.card = 8 ∧ B.card = 32 ∧ C ⊆ B ∧
  (∀ x, (zs C (H x)) = 16 * (if x ∈ C then 1 else 0) - 8 * (if x ∈ B then 1 else 0)) ∧
  (∀ a ∈ C, ∀ x ∈ B, H a x = if x ∈ C then 1 else -1)))
    (x y : Fin n) {a : Fin n} (ha : a ∈ C) :
    zs C (fun b => (zs Finset.univ (fun u₀ => H x u₀ * H y u₀ * (H a u₀ * H b u₀)))) = 8 * (zs B (fun u₀ => H x u₀ * H y u₀)) := by
  rw [(zswap z₀),← (zcut z₀) B,← (zl z₀)]
  apply (zext z₀)
  intro i _
  have m : zs C (fun b => H b i) = (zs C (H i)) := (zext z₀) (fun j _ => (spin_sym (zs := zs)) h j i)
  rw [(zl z₀),(zl z₀),m,t.2.2.2.1]
  by_cases hi : i ∈ B
  · rw [t.2.2.2.2 a ha i hi,if_pos hi]
    split <;> grind only
  · simp [hi,show i ∉ C from fun a => hi (t.2.2.1 a)]

include z₀ in
lemma frame_meet (h : (n = 256 ∧ (-16) ≠ 0 ∧ (∀ i, H i i = 1) ∧ (∀ i j, H i j = H j i) ∧
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧
  (∀ i j, i ≠ j → zs Finset.univ (fun x => H i x * H j x) = 0) ∧
  (∀ i j k, zs Finset.univ (fun x => H i x * (H j x * H k x)) =
      (-16) * H i j * H i k * H j k))) (t : (C.card = 8 ∧ B.card = 32 ∧ C ⊆ B ∧
  (∀ x, (zs C (H x)) = 16 * (if x ∈ C then 1 else 0) - 8 * (if x ∈ B then 1 else 0)) ∧
  (∀ a ∈ C, ∀ x ∈ B, H a x = if x ∈ C then 1 else -1)))
    {x y : Fin n} (hx : x ∉ B) (hy : y ∉ B) :
    (zs C (fun u₀ => H x u₀ * H y u₀)) + 8 =
      4 * ((C.filter (fun a => H x a = 1 ∧ H y a = 1)).card : ℤ) := by
  have z (v : Fin n) (hv : v ∉ B) : zs C (H v) = 0 := by
    rw [t.2.2.2.1,if_neg hv,if_neg (show v ∉ C from fun a => hv (t.2.2.1 a))]
    rfl
  have e (i : Fin n) : H x i * H y i + H x i + H y i + 1 =
      4 * (if H x i = 1 ∧ H y i = 1 then 1 else 0) := by
    rcases (spin_sign (zs := zs)) h x i with a | a <;> rcases (spin_sign (zs := zs)) h y i with b | b <;>
      rw [a,b] <;> decide
  have w := congrArg (zs C) (funext e)
  rw [(zadd z₀),(zadd z₀),(zadd z₀),z x hx,z y hy,(zconst z₀),t.1,(zl z₀),(zcard z₀)] at w
  omega

include z₀ in
lemma frame_no_minus (h : (n = 256 ∧ (-16) ≠ 0 ∧ (∀ i, H i i = 1) ∧ (∀ i j, H i j = H j i) ∧
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧
  (∀ i j, i ≠ j → zs Finset.univ (fun x => H i x * H j x) = 0) ∧
  (∀ i j k, zs Finset.univ (fun x => H i x * (H j x * H k x)) =
      (-16) * H i j * H i k * H j k))) (t : (C.card = 8 ∧ B.card = 32 ∧ C ⊆ B ∧
  (∀ x, (zs C (H x)) = 16 * (if x ∈ C then 1 else 0) - 8 * (if x ∈ B then 1 else 0)) ∧
  (∀ a ∈ C, ∀ x ∈ B, H a x = if x ∈ C then 1 else -1)))
    {x y : Fin n} (hx : x ∉ B) (hy : y ∉ B) (p : H x y = 1) :
    (zs C (fun u₀ => H x u₀ * H y u₀)) ≠ -4 := by
  intro eq
  have m := (frame_meet z₀) h t hx hy
  let T := C.filter (fun a => H x a = 1 ∧ H y a = 1)
  have mt (a : Fin n) : a ∈ T ↔ a ∈ C ∧ H x a = 1 ∧ H y a = 1 := Finset.mem_filter
  have card : T.card = 1 := by dsimp [T]; omega
  obtain ⟨a,ea⟩ := Finset.card_eq_one.mp card
  obtain ⟨ha,xa,ya⟩ := (mt a).mp (ea.symm ▸ Finset.mem_singleton_self a)
  have z (b : Fin n) (hb : b ∈ C) : (zs Finset.univ (fun u₀ => H x u₀ * H y u₀ * (H a u₀ * H b u₀))) = 0 := by
    by_contra ne
    obtain ⟨_,u,v⟩ := (spin_four z₀) h _ _ _ _ ne
    have mb := (mt b).mpr ⟨hb,v.trans ya,u.symm.trans xa⟩
    have e : b = a := Finset.mem_singleton.mp (ea ▸ mb)
    have xy : x ≠ y := by
      intro f
      subst y
      rw [(corr_diag z₀) h,t.1] at eq
      omega
    apply ne
    simp only [e,(spin_sq (zs := zs)) h,Int.mul_one,(spin_orth (zs := zs)) h x y xy]
  have d := (frame_four z₀) h t x y ha
  rw [(zval z₀) _ 0 z,(frame_corr z₀) h t,eq,p] at d
  omega

include z₀ in
lemma frame_range (h : (n = 256 ∧ (-16) ≠ 0 ∧ (∀ i, H i i = 1) ∧ (∀ i j, H i j = H j i) ∧
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧
  (∀ i j, i ≠ j → zs Finset.univ (fun x => H i x * H j x) = 0) ∧
  (∀ i j k, zs Finset.univ (fun x => H i x * (H j x * H k x)) =
      (-16) * H i j * H i k * H j k))) (t : (C.card = 8 ∧ B.card = 32 ∧ C ⊆ B ∧
  (∀ x, (zs C (H x)) = 16 * (if x ∈ C then 1 else 0) - 8 * (if x ∈ B then 1 else 0)) ∧
  (∀ a ∈ C, ∀ x ∈ B, H a x = if x ∈ C then 1 else -1)))
    {x : Fin n} (hx : x ∉ B) (y : Fin n) :
    (zs B (fun u₀ => H x u₀ * H y u₀)) = 0 ∨ (zs B (fun u₀ => H x u₀ * H y u₀)) = 16 ∨
      (zs B (fun u₀ => H x u₀ * H y u₀)) = 32 ∨ (zs B (fun u₀ => H x u₀ * H y u₀)) = -32 := by
  by_cases hy : y ∈ B
  · exact .inl ((frame_out z₀) h t hx hy)
  rw [(frame_corr z₀) h t]
  rcases (spin_sign (zs := zs)) h x y with a | a
  · have m := (frame_meet z₀) h t hx hy
    have b := (frame_no_minus z₀) h t hx hy a
    have u := (corr_bound z₀) h C x y
    rw [t.1] at u
    rw [a]
    omega
  · simp [a]

include z₀ in
lemma frame_quantized (h : (n = 256 ∧ (-16) ≠ 0 ∧ (∀ i, H i i = 1) ∧ (∀ i j, H i j = H j i) ∧
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧
  (∀ i j, i ≠ j → zs Finset.univ (fun x => H i x * H j x) = 0) ∧
  (∀ i j k, zs Finset.univ (fun x => H i x * (H j x * H k x)) =
      (-16) * H i j * H i k * H j k))) (t : (C.card = 8 ∧ B.card = 32 ∧ C ⊆ B ∧
  (∀ x, (zs C (H x)) = 16 * (if x ∈ C then 1 else 0) - 8 * (if x ∈ B then 1 else 0)) ∧
  (∀ a ∈ C, ∀ x ∈ B, H a x = if x ∈ C then 1 else -1))) (x y : Fin n) :
    (zs B (fun u₀ => H x u₀ * H y u₀)) = 0 ∨ (zs B (fun u₀ => H x u₀ * H y u₀)) = 32 ∨ (zs B (fun u₀ => H x u₀ * H y u₀)) = -32 := by
  by_cases hx : x ∈ B
  · by_cases hy : y ∈ B
    · rcases (spin_sign (zs := zs)) h x y with g | g
      · exact .inr (.inl ((frame_inner z₀) h t hx hy g))
      · simp [(frame_corr z₀) h t,g]
    · rw [(corr_sym z₀)]
      exact .inl ((frame_out z₀) h t hy hx)
  let P := fun i => 1024 * (zs B (fun u₀ => H x u₀ * H i u₀)) - (zs B (fun u₀ => H x u₀ * H i u₀)) ^ 3
  have pos (i : Fin n) (_ : i ∈ Finset.univ) : 0 ≤ P i := by
    rcases (frame_range z₀) h t hx i with e | e | e | e <;>
      dsimp only [P] <;> rw [e] <;> decide
  have eq : zs Finset.univ P = 0 := by
    unfold P
    rw [(zsub z₀),(zl z₀),((corr_moments z₀) h B x).1,(frame_balance z₀) h t hx,(frame_cube z₀) h t hx]
    rfl
  have w := (ztight z₀) _ pos eq y (Finset.mem_univ _)
  rcases (frame_range z₀) h t hx y with e | e | e | e
  · exact .inl e
  · unfold P at w
    rw [e] at w
    contradiction
  · exact .inr (.inl e)
  · exact .inr (.inr e)

lemma band_mem (H : Fin n → Fin n → ℤ) (B : Finset (Fin n)) (x y : Fin n) :
    y ∈ (Finset.univ.filter (fun u₁ => zs B (fun u₀ => H x u₀ * H u₁ u₀) ≠ 0)) ↔ (zs B (fun u₀ => H x u₀ * H y u₀)) ≠ 0 := by simp

include z₀ in
lemma band_count (h : (n = 256 ∧ (-16) ≠ 0 ∧ (∀ i, H i i = 1) ∧ (∀ i j, H i j = H j i) ∧
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧
  (∀ i j, i ≠ j → zs Finset.univ (fun x => H i x * H j x) = 0) ∧
  (∀ i j k, zs Finset.univ (fun x => H i x * (H j x * H k x)) =
      (-16) * H i j * H i k * H j k))) (t : (C.card = 8 ∧ B.card = 32 ∧ C ⊆ B ∧
  (∀ x, (zs C (H x)) = 16 * (if x ∈ C then 1 else 0) - 8 * (if x ∈ B then 1 else 0)) ∧
  (∀ a ∈ C, ∀ x ∈ B, H a x = if x ∈ C then 1 else -1))) (x : Fin n) :
    ((Finset.univ.filter (fun u₁ => zs B (fun u₀ => H x u₀ * H u₁ u₀) ≠ 0))).card = 8 := by
  have e (y : Fin n) : (zs B (fun u₀ => H x u₀ * H y u₀)) ^ 2 =
      1024 * (if y ∈ (Finset.univ.filter (fun u₁ => zs B (fun u₀ => H x u₀ * H u₁ u₀) ≠ 0)) then 1 else 0) := by
    simp only [(band_mem (zs := zs))]
    rcases (frame_quantized z₀) h t x y with a | a | a <;> rw [a] <;> decide
  have s := ((corr_moments z₀) h B x).2
  simp only [e,(zl z₀),total_set (zu z₀),t.2.1] at s
  omega

include z₀ in
lemma band_link (h : (n = 256 ∧ (-16) ≠ 0 ∧ (∀ i, H i i = 1) ∧ (∀ i j, H i j = H j i) ∧
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧
  (∀ i j, i ≠ j → zs Finset.univ (fun x => H i x * H j x) = 0) ∧
  (∀ i j k, zs Finset.univ (fun x => H i x * (H j x * H k x)) =
      (-16) * H i j * H i k * H j k))) (t : (C.card = 8 ∧ B.card = 32 ∧ C ⊆ B ∧
  (∀ x, (zs C (H x)) = 16 * (if x ∈ C then 1 else 0) - 8 * (if x ∈ B then 1 else 0)) ∧
  (∀ a ∈ C, ∀ x ∈ B, H a x = if x ∈ C then 1 else -1)))
    {x y : Fin n} (hy : y ∈ (Finset.univ.filter (fun u₁ => zs B (fun u₀ => H x u₀ * H u₁ u₀) ≠ 0))) :
    H x y = 1 ∧ ∃ d : ℤ, d*d=1 ∧ ∀ i ∈ B, H y i = d * H x i := by
  have u := ((band_mem (zs := zs)) H B x y).mp hy
  constructor
  · rw [(frame_corr z₀) h t] at u
    exact ((spin_sign (zs := zs)) h x y).resolve_right fun e => u (by rw [e]; simp)
  · apply (corr_full z₀) h
    rw [(corr_sym z₀),t.2.1]
    exact ((frame_quantized z₀) h t x y).resolve_left u

include z₀ in
lemma band_scale (h : (n = 256 ∧ (-16) ≠ 0 ∧ (∀ i, H i i = 1) ∧ (∀ i j, H i j = H j i) ∧
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧
  (∀ i j, i ≠ j → zs Finset.univ (fun x => H i x * H j x) = 0) ∧
  (∀ i j k, zs Finset.univ (fun x => H i x * (H j x * H k x)) =
      (-16) * H i j * H i k * H j k))) (t : (C.card = 8 ∧ B.card = 32 ∧ C ⊆ B ∧
  (∀ x, (zs C (H x)) = 16 * (if x ∈ C then 1 else 0) - 8 * (if x ∈ B then 1 else 0)) ∧
  (∀ a ∈ C, ∀ x ∈ B, H a x = if x ∈ C then 1 else -1)))
    {x y : Fin n} (hy : y ∈ (Finset.univ.filter (fun u₁ => zs B (fun u₀ => H x u₀ * H u₁ u₀) ≠ 0))) {A : Finset (Fin n)} (sub : A ⊆ B)
    (z : Fin n) (g : (zs A (fun u₀ => H x u₀ * H z u₀)) ≠ 0) : (zs A (fun u₀ => H y u₀ * H z u₀)) ≠ 0 := by
  obtain ⟨_,d,hd,s⟩ := (band_link z₀) h t hy
  have e : (zs A (fun u₀ => H y u₀ * H z u₀)) = d * (zs A (fun u₀ => H x u₀ * H z u₀)) := by
    rw [← (zl z₀)]
    exact (zext z₀) fun i hi => by rw [s i (sub hi),Int.mul_assoc]
  rw [e]
  exact Int.mul_ne_zero (fun f => by rw [f] at hd; contradiction) g

include z₀ in
lemma band_complete (h : (n = 256 ∧ (-16) ≠ 0 ∧ (∀ i, H i i = 1) ∧ (∀ i j, H i j = H j i) ∧
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧
  (∀ i j, i ≠ j → zs Finset.univ (fun x => H i x * H j x) = 0) ∧
  (∀ i j k, zs Finset.univ (fun x => H i x * (H j x * H k x)) =
      (-16) * H i j * H i k * H j k))) (t : (C.card = 8 ∧ B.card = 32 ∧ C ⊆ B ∧
  (∀ x, (zs C (H x)) = 16 * (if x ∈ C then 1 else 0) - 8 * (if x ∈ B then 1 else 0)) ∧
  (∀ a ∈ C, ∀ x ∈ B, H a x = if x ∈ C then 1 else -1))) (x : Fin n) :
    ∀ y ∈ (Finset.univ.filter (fun u₁ => zs B (fun u₀ => H x u₀ * H u₁ u₀) ≠ 0)), ∀ z ∈ (Finset.univ.filter (fun u₁ => zs B (fun u₀ => H x u₀ * H u₁ u₀) ≠ 0)), H y z = 1 := by
  intro y hy z hz
  have n := (band_scale z₀) h t hy (Finset.Subset.refl B) z (((band_mem (zs := zs)) H B x z).mp hz)
  exact ((band_link z₀) h t (((band_mem (zs := zs)) H B y z).mpr n)).1

end TraceQuantization

section LargeBands

variable {n : ℕ} {zs : Finset (Fin n) → (Fin n → ℤ) → ℤ}
  (z₀ : zs = fun C f => ((List.finRange n).map fun i => if i ∈ C then f i else 0).sum)

variable {H : Fin n → Fin n → ℤ} {C B : Finset (Fin n)}

include z₀ in
lemma corr_support_bound (h : (n = 256 ∧ (-16) ≠ 0 ∧ (∀ i, H i i = 1) ∧ (∀ i j, H i j = H j i) ∧
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧
  (∀ i j, i ≠ j → zs Finset.univ (fun x => H i x * H j x) = 0) ∧
  (∀ i j k, zs Finset.univ (fun x => H i x * (H j x * H k x)) =
      (-16) * H i j * H i k * H j k))) {x : Fin n} (c : C.card = 8)
    (sub : (Finset.univ.filter (fun u₁ => zs C (fun u₀ => H x u₀ * H u₁ u₀) ≠ 0)) ⊆ B) (b : B.card = 32) :
    (Finset.univ.filter (fun u₁ => zs C (fun u₀ => H x u₀ * H u₁ u₀) ≠ 0)) = B ∧ ∀ y ∈ B, (zs C (fun u₀ => H x u₀ * H y u₀)) = 8 ∨ (zs C (fun u₀ => H x u₀ * H y u₀)) = -8 := by
  let F := fun y => 64 * (if y ∈ B then 1 else 0) - (zs C (fun u₀ => H x u₀ * H y u₀)) ^ 2
  have pos (y : Fin n) (_ : y ∈ Finset.univ) : 0 ≤ F y := by
    have e := (corr_bound z₀) h C x y
    rw [c] at e
    unfold F
    by_cases g : y ∈ B
    · rw [if_pos g]
      have r := Int.mul_nonneg (show 0 ≤ 8 - (zs C (fun u₀ => H x u₀ * H y u₀)) by omega)
        (show 0 ≤ 8 + (zs C (fun u₀ => H x u₀ * H y u₀)) by omega)
      grind only
    · have s : (zs C (fun u₀ => H x u₀ * H y u₀)) = 0 :=
        Classical.byContradiction fun t => g (sub (((band_mem (zs := zs)) H C x y).mpr t))
      simp [s,g]
  have tot : zs Finset.univ F = 0 := by
    unfold F
    rw [(zsub z₀),(zl z₀),total_set (zu z₀),((corr_moments z₀) h C x).2,b,c]
    rfl
  have eq (y : Fin n) (hy : y ∈ B) : (zs C (fun u₀ => H x u₀ * H y u₀)) = 8 ∨ (zs C (fun u₀ => H x u₀ * H y u₀)) = -8 := by
    have z := (ztight z₀) F pos tot y (Finset.mem_univ _)
    unfold F at z
    rw [if_pos hy] at z
    have p : ((zs C (fun u₀ => H x u₀ * H y u₀)) - 8) * ((zs C (fun u₀ => H x u₀ * H y u₀)) + 8) = 0 := by grind only
    rcases Int.mul_eq_zero.mp p with e | e <;> omega
  exact ⟨Finset.Subset.antisymm sub (fun y hy => ((band_mem (zs := zs)) _ _ _ _).mpr
    (by have := eq y hy; omega)), eq⟩

include z₀ in
lemma large_band (h : (n = 256 ∧ (-16) ≠ 0 ∧ (∀ i, H i i = 1) ∧ (∀ i j, H i j = H j i) ∧
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧
  (∀ i j, i ≠ j → zs Finset.univ (fun x => H i x * H j x) = 0) ∧
  (∀ i j k, zs Finset.univ (fun x => H i x * (H j x * H k x)) =
      (-16) * H i j * H i k * H j k))) (t : (C.card = 8 ∧ B.card = 32 ∧ C ⊆ B ∧
  (∀ x, (zs C (H x)) = 16 * (if x ∈ C then 1 else 0) - 8 * (if x ∈ B then 1 else 0)) ∧
  (∀ a ∈ C, ∀ x ∈ B, H a x = if x ∈ C then 1 else -1))) (x : Fin n) :
    ((Finset.univ.filter (fun u₁ => zs C (fun u₀ => H x u₀ * H u₁ u₀) ≠ 0))).card = 32 ∧ ∀ y ∈ (Finset.univ.filter (fun u₁ => zs C (fun u₀ => H x u₀ * H u₁ u₀) ≠ 0)), (zs C (fun u₀ => H x u₀ * H y u₀)) = 8 ∨ (zs C (fun u₀ => H x u₀ * H y u₀)) = -8 := by
  let T := (Finset.univ.filter (fun u₁ => zs B (fun u₀ => H x u₀ * H u₁ u₀) ≠ 0))
  let U := (Finset.univ.filter (fun u₁ => zs T (H u₁) ≠ 0))
  have m : (T.card = 8 ∧ U.card = 32 ∧ T ⊆ U ∧
  (∀ x, (zs T (H x)) = 16 * (if x ∈ T then 1 else 0) - 8 * (if x ∈ U then 1 else 0)) ∧
  (∀ a ∈ T, ∀ x ∈ U, H a x = if x ∈ T then 1 else -1)) := (frame_build z₀) h ((band_count z₀) h t x) ((band_complete z₀) h t x)
  have sub : (Finset.univ.filter (fun u₁ => zs C (fun u₀ => H x u₀ * H u₁ u₀) ≠ 0)) ⊆ U := by
    intro y hy
    have q := ((band_mem (zs := zs)) _ _ _ _).mp hy
    by_cases p : y ∈ T
    · exact m.2.2.1 p
    have z (i : Fin n) (hi : i ∈ T) : H y i = -1 := by
      have e := (band_scale z₀) h t hi t.2.2.1 y q
      rw [(spin_sym (zs := zs)) h y i]
      apply ((spin_sign (zs := zs)) h i y).resolve_left
      intro r
      have a := (frame_corr z₀) h t i y
      rw [r] at a
      have j : y ∈ (Finset.univ.filter (fun u₁ => zs B (fun u₀ => H i u₀ * H u₁ u₀) ≠ 0)) := ((band_mem (zs := zs)) _ _ _ _).mpr (by omega)
      have l : x ∈ (Finset.univ.filter (fun u₁ => zs B (fun u₀ => H i u₀ * H u₁ u₀) ≠ 0)) := ((band_mem (zs := zs)) _ _ _ _).mpr
        (by rw [(corr_sym z₀)]; exact ((band_mem (zs := zs)) _ _ _ _).mp hi)
      have axy := (band_complete z₀) h t i x l y j
      apply p
      apply ((band_mem (zs := zs)) _ _ _ _).mpr
      rw [(frame_corr z₀) h t, axy]
      omega
    apply ((wave_mem (zs := zs)) _ _ _).mpr
    rw [(zval z₀) _ (-1) z,m.1]
    decide
  obtain ⟨a,b⟩ := (corr_support_bound z₀) h t.1 sub m.2.1
  rw [a]
  exact ⟨m.2.1,b⟩

include z₀ in
lemma large_diag (h : (n = 256 ∧ (-16) ≠ 0 ∧ (∀ i, H i i = 1) ∧ (∀ i j, H i j = H j i) ∧
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧
  (∀ i j, i ≠ j → zs Finset.univ (fun x => H i x * H j x) = 0) ∧
  (∀ i j k, zs Finset.univ (fun x => H i x * (H j x * H k x)) =
      (-16) * H i j * H i k * H j k))) (t : (C.card = 8 ∧ B.card = 32 ∧ C ⊆ B ∧
  (∀ x, (zs C (H x)) = 16 * (if x ∈ C then 1 else 0) - 8 * (if x ∈ B then 1 else 0)) ∧
  (∀ a ∈ C, ∀ x ∈ B, H a x = if x ∈ C then 1 else -1))) (x : Fin n) :
    x ∈ (Finset.univ.filter (fun u₁ => zs C (fun u₀ => H x u₀ * H u₁ u₀) ≠ 0)) := by
  rw [(band_mem (zs := zs)),(corr_diag z₀) h,t.1]
  decide

include z₀ in
lemma large_ratio (h : (n = 256 ∧ (-16) ≠ 0 ∧ (∀ i, H i i = 1) ∧ (∀ i j, H i j = H j i) ∧
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧
  (∀ i j, i ≠ j → zs Finset.univ (fun x => H i x * H j x) = 0) ∧
  (∀ i j k, zs Finset.univ (fun x => H i x * (H j x * H k x)) =
      (-16) * H i j * H i k * H j k))) (t : (C.card = 8 ∧ B.card = 32 ∧ C ⊆ B ∧
  (∀ x, (zs C (H x)) = 16 * (if x ∈ C then 1 else 0) - 8 * (if x ∈ B then 1 else 0)) ∧
  (∀ a ∈ C, ∀ x ∈ B, H a x = if x ∈ C then 1 else -1)))
    {x y : Fin n} (hy : y ∈ (Finset.univ.filter (fun u₁ => zs C (fun u₀ => H x u₀ * H u₁ u₀) ≠ 0))) :
    ∃ d : ℤ, d*d=1 ∧ ∀ i ∈ C, H y i = d * H x i := by
  apply (corr_full z₀) h
  rw [(corr_sym z₀),t.1]
  exact ((large_band z₀) h t x).2 y hy

include z₀ in
lemma large_equal (h : (n = 256 ∧ (-16) ≠ 0 ∧ (∀ i, H i i = 1) ∧ (∀ i j, H i j = H j i) ∧
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧
  (∀ i j, i ≠ j → zs Finset.univ (fun x => H i x * H j x) = 0) ∧
  (∀ i j k, zs Finset.univ (fun x => H i x * (H j x * H k x)) =
      (-16) * H i j * H i k * H j k))) (t : (C.card = 8 ∧ B.card = 32 ∧ C ⊆ B ∧
  (∀ x, (zs C (H x)) = 16 * (if x ∈ C then 1 else 0) - 8 * (if x ∈ B then 1 else 0)) ∧
  (∀ a ∈ C, ∀ x ∈ B, H a x = if x ∈ C then 1 else -1)))
    {x y : Fin n} (hy : y ∈ (Finset.univ.filter (fun u₁ => zs C (fun u₀ => H x u₀ * H u₁ u₀) ≠ 0))) : (Finset.univ.filter (fun u₁ => zs C (fun u₀ => H y u₀ * H u₁ u₀) ≠ 0)) = (Finset.univ.filter (fun u₁ => zs C (fun u₀ => H x u₀ * H u₁ u₀) ≠ 0)) := by
  obtain ⟨d,hd,m⟩ := (large_ratio z₀) h t hy
  have w : d ≠ 0 := by intro e; rw [e] at hd; contradiction
  ext z
  have r : (zs C (fun u₀ => H y u₀ * H z u₀)) = d * (zs C (fun u₀ => H x u₀ * H z u₀)) := by
    rw [← (zl z₀)]
    exact (zext z₀) fun i hi => by rw [m i hi,Int.mul_assoc]
  rw [(band_mem (zs := zs)),(band_mem (zs := zs)),r]
  simp [Int.mul_eq_zero,w]

include z₀ in
lemma large_const (h : (n = 256 ∧ (-16) ≠ 0 ∧ (∀ i, H i i = 1) ∧ (∀ i j, H i j = H j i) ∧
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧
  (∀ i j, i ≠ j → zs Finset.univ (fun x => H i x * H j x) = 0) ∧
  (∀ i j k, zs Finset.univ (fun x => H i x * (H j x * H k x)) =
      (-16) * H i j * H i k * H j k))) (t : (C.card = 8 ∧ B.card = 32 ∧ C ⊆ B ∧
  (∀ x, (zs C (H x)) = 16 * (if x ∈ C then 1 else 0) - 8 * (if x ∈ B then 1 else 0)) ∧
  (∀ a ∈ C, ∀ x ∈ B, H a x = if x ∈ C then 1 else -1)))
    {a b : Fin n} (ha : a ∈ C) (hb : b ∈ C)
    {x y : Fin n} (hy : y ∈ (Finset.univ.filter (fun u₁ => zs C (fun u₀ => H x u₀ * H u₁ u₀) ≠ 0))) :
    H a y * H b y = H a x * H b x := by
  obtain ⟨d,hd,m⟩ := (large_ratio z₀) h t hy
  rw [(spin_sym (zs := zs)) h a y,(spin_sym (zs := zs)) h b y,(spin_sym (zs := zs)) h a x,(spin_sym (zs := zs)) h b x,m a ha,m b hb]
  grind only

lemma block_divisible (F : Fin n → Finset (Fin n))
    (hr : ∀ x, x ∈ F x) (he : ∀ x y, y ∈ F x → F y = F x)
    (hs : ∀ x, (F x).card = 32)
    (A : Finset (Fin n)) (ha : ∀ x ∈ A, F x ⊆ A) :
    ∃ m : ℤ, (A.card : ℤ) = 32 * m := by
  suffices step : ∀ k : ℕ, ∀ D : Finset (Fin n), D.card < k →
      (∀ x ∈ D, F x ⊆ D) → ∃ m : ℤ, (D.card : ℤ) = 32*m from
    step _ A (Nat.lt_succ_self _) ha
  intro k
  induction k with
  | zero => intro D d; omega
  | succ k ih =>
    intro D d v
    by_cases g : D.card = 0
    · exact ⟨0,by omega⟩
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero g)
    have card := Finset.card_sdiff_of_subset (v x hx)
    rw [hs] at card
    have le := Finset.card_le_card (v x hx)
    rw [hs] at le
    have r (i : Fin n) (hi : i ∈ D \ F x) : F i ⊆ D \ F x := by
      obtain ⟨a,b⟩ := Finset.mem_sdiff.mp hi
      intro j hj
      refine Finset.mem_sdiff.mpr ⟨v i a hj,fun e => b ?_⟩
      rw [← he x j e,he i j hj]
      exact hr i
    obtain ⟨m,hm⟩ := ih (D \ F x) (by omega) r
    exact ⟨m+1,by omega⟩

include z₀ in
lemma block_indicator (h : (n = 256 ∧ (-16) ≠ 0 ∧ (∀ i, H i i = 1) ∧ (∀ i j, H i j = H j i) ∧
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧
  (∀ i j, i ≠ j → zs Finset.univ (fun x => H i x * H j x) = 0) ∧
  (∀ i j k, zs Finset.univ (fun x => H i x * (H j x * H k x)) =
      (-16) * H i j * H i k * H j k))) (t : (C.card = 8 ∧ B.card = 32 ∧ C ⊆ B ∧
  (∀ x, (zs C (H x)) = 16 * (if x ∈ C then 1 else 0) - 8 * (if x ∈ B then 1 else 0)) ∧
  (∀ a ∈ C, ∀ x ∈ B, H a x = if x ∈ C then 1 else -1)))
    (P : Fin n → Prop) [DecidablePred P]
    (hp : ∀ x y, y ∈ (Finset.univ.filter (fun u₁ => zs C (fun u₀ => H x u₀ * H u₁ u₀) ≠ 0)) → P x → P y) :
    ∃ m : ℤ, zs Finset.univ (fun i => if P i then 1 else 0) = 32*m := by
  rw [(zcard z₀)]
  apply block_divisible _ ((large_diag z₀) h t) (fun _ _ => (large_equal z₀) h t)
    (fun x => ((large_band z₀) h t x).1)
  intro x hx y hy
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp x y hy (Finset.mem_filter.mp hx).2⟩

end LargeBands

section ColumnProducts

variable {n : ℕ} {zs : Finset (Fin n) → (Fin n → ℤ) → ℤ}
  (z₀ : zs = fun C f => ((List.finRange n).map fun i => if i ∈ C then f i else 0).sum)

variable {H : Fin n → Fin n → ℤ} {C B : Finset (Fin n)}

include z₀ in
lemma four_sign (h : (n = 256 ∧ (-16) ≠ 0 ∧ (∀ i, H i i = 1) ∧ (∀ i j, H i j = H j i) ∧
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧
  (∀ i j, i ≠ j → zs Finset.univ (fun x => H i x * H j x) = 0) ∧
  (∀ i j k, zs Finset.univ (fun x => H i x * (H j x * H k x)) =
      (-16) * H i j * H i k * H j k))) (x y a b : Fin n)
    (e : (zs Finset.univ (fun u₀ => H x u₀ * H y u₀ * (H a u₀ * H b u₀))) ≠ 0) (mult : ∃ m : ℤ, (zs Finset.univ (fun u₀ => H x u₀ * H y u₀ * (H a u₀ * H b u₀))) = 256*m) :
    ∃ d : ℤ, d*d=1 ∧ ∀ i, H x i * H y i = d * (H a i * H b i) := by
  let f := fun i => H x i * H y i * (H a i * H b i)
  have r (i : Fin n) : f i = 1 ∨ f i = -1 :=
    signmul (signmul ((spin_sign (zs := zs)) h x i) ((spin_sign (zs := zs)) h y i))
      (signmul ((spin_sign (zs := zs)) h a i) ((spin_sign (zs := zs)) h b i))
  have bound := (signed_bound z₀) Finset.univ f r
  rw [(spin_n (zs := zs)) h] at bound
  obtain ⟨m,hm⟩ := mult
  change zs Finset.univ f = 256*m at hm
  change zs Finset.univ f ≠ 0 at e
  have u : m*m=1 := by
    have t : m = 1 ∨ m = -1 := by omega
    rcases t with rfl | rfl <;> decide
  refine ⟨m,u,?_⟩
  intro i
  have eq := (signed_full z₀) Finset.univ f r u (by rw [(spin_n (zs := zs)) h,hm]) i (Finset.mem_univ _)
  have p := (spin_sq (zs := zs)) h a i
  have q := (spin_sq (zs := zs)) h b i
  unfold f at eq
  grind only

lemma frame_clique (t : (C.card = 8 ∧ B.card = 32 ∧ C ⊆ B ∧
  (∀ x, (zs C (H x)) = 16 * (if x ∈ C then 1 else 0) - 8 * (if x ∈ B then 1 else 0)) ∧
  (∀ a ∈ C, ∀ x ∈ B, H a x = if x ∈ C then 1 else -1))) {x y : Fin n} (hx : x ∈ C) (hy : y ∈ C) :
    H x y = 1 := by rw [t.2.2.2.2 x hx y (t.2.2.1 hy),if_pos hy]

include z₀ in
lemma column_integral (h : (n = 256 ∧ (-16) ≠ 0 ∧ (∀ i, H i i = 1) ∧ (∀ i j, H i j = H j i) ∧
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧
  (∀ i j, i ≠ j → zs Finset.univ (fun x => H i x * H j x) = 0) ∧
  (∀ i j k, zs Finset.univ (fun x => H i x * (H j x * H k x)) =
      (-16) * H i j * H i k * H j k))) (t : (C.card = 8 ∧ B.card = 32 ∧ C ⊆ B ∧
  (∀ x, (zs C (H x)) = 16 * (if x ∈ C then 1 else 0) - 8 * (if x ∈ B then 1 else 0)) ∧
  (∀ a ∈ C, ∀ x ∈ B, H a x = if x ∈ C then 1 else -1)))
    {x y a b : Fin n} (hx : x ∈ C) (hy : y ∈ C) (ha : a ∈ C) (hb : b ∈ C) :
    ∃ m : ℤ, (zs Finset.univ (fun u₀ => H x u₀ * H y u₀ * (H a u₀ * H b u₀))) = 256*m := by
  let P := fun i => H x i * H y i = 1 ∧ H x i * H a i = 1 ∧ H x i * H b i = 1
  have hp (i j : Fin n) (hj : j ∈ (Finset.univ.filter (fun u₁ => zs C (fun u₀ => H i u₀ * H u₁ u₀) ≠ 0))) (p : P i) : P j := by
    unfold P
    rw [(large_const z₀) h t hx hy hj,(large_const z₀) h t hx ha hj,(large_const z₀) h t hx hb hj]
    exact p
  obtain ⟨m,hm⟩ := (block_indicator z₀) h t P hp
  have e (i : Fin n) : 8 * (if P i then 1 else 0) =
      1 + H x i * H y i + H x i * H a i + H x i * H b i +
      H y i * H a i + H y i * H b i + H a i * H b i +
      H x i * H y i * (H a i * H b i) := by
    unfold P
    rcases (spin_sign (zs := zs)) h x i with e | e <;> rcases (spin_sign (zs := zs)) h y i with f | f <;>
      rcases (spin_sign (zs := zs)) h a i with g | g <;> rcases (spin_sign (zs := zs)) h b i with l | l <;>
      rw [e,f,g,l] <;> decide
  have w := congrArg (zs Finset.univ) (funext e)
  simp only [(zl z₀),hm,(zadd z₀),(zconst z₀),(spin_n (zs := zs)) h,(spin_gram z₀) h] at w
  refine ⟨m-1-(if y=x then 1 else 0)-(if a=x then 1 else 0)-(if b=x then 1 else 0)-
    (if a=y then 1 else 0)-(if b=y then 1 else 0)-(if b=a then 1 else 0),?_⟩
  omega

include z₀ in
lemma column_mate (h : (n = 256 ∧ (-16) ≠ 0 ∧ (∀ i, H i i = 1) ∧ (∀ i j, H i j = H j i) ∧
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧
  (∀ i j, i ≠ j → zs Finset.univ (fun x => H i x * H j x) = 0) ∧
  (∀ i j k, zs Finset.univ (fun x => H i x * (H j x * H k x)) =
      (-16) * H i j * H i k * H j k))) (t : (C.card = 8 ∧ B.card = 32 ∧ C ⊆ B ∧
  (∀ x, (zs C (H x)) = 16 * (if x ∈ C then 1 else 0) - 8 * (if x ∈ B then 1 else 0)) ∧
  (∀ a ∈ C, ∀ x ∈ B, H a x = if x ∈ C then 1 else -1)))
    {a b c : Fin n} (ha : a ∈ C) (hb : b ∈ C) (hc : c ∈ C) :
    ∃ d ∈ C, ∀ i, H a i * H b i = H c i * H d i := by
  have eq := (frame_four z₀) h t a b hc
  rw [(frame_inner z₀) h t (t.2.2.1 ha) (t.2.2.1 hb) ((frame_clique (zs := zs)) t ha hb)] at eq
  obtain ⟨d,hd,ne⟩ := zany z₀ (C := C) (fun d => (zs Finset.univ (fun u₀ => H a u₀ * H b u₀ * (H c u₀ * H d u₀)))) (by omega)
  obtain ⟨w,_,ep⟩ := (four_sign z₀) h _ _ _ _ ne ((column_integral z₀) h t ha hb hc hd)
  have s := ep c
  rw [(frame_clique (zs := zs)) t ha hc,(frame_clique (zs := zs)) t hb hc,(spin_diag (zs := zs)) h,(frame_clique (zs := zs)) t hd hc] at s
  have ew : w = 1 := by omega
  exact ⟨d,hd,fun i => by rw [ep,ew,Int.one_mul]⟩

include z₀ in
lemma four_flip (H : Fin n → Fin n → ℤ) (x y a b : Fin n) :
    (zs Finset.univ (fun u₀ => H x u₀ * H y u₀ * (H a u₀ * H b u₀))) = (zs Finset.univ (fun u₀ => H a u₀ * H b u₀ * (H x u₀ * H y u₀))) := by
  exact (zext z₀) fun i _ => Int.mul_comm _ _

include z₀ in
lemma four_band (h : (n = 256 ∧ (-16) ≠ 0 ∧ (∀ i, H i i = 1) ∧ (∀ i j, H i j = H j i) ∧
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧
  (∀ i j, i ≠ j → zs Finset.univ (fun x => H i x * H j x) = 0) ∧
  (∀ i j k, zs Finset.univ (fun x => H i x * (H j x * H k x)) =
      (-16) * H i j * H i k * H j k))) (t : (C.card = 8 ∧ B.card = 32 ∧ C ⊆ B ∧
  (∀ x, (zs C (H x)) = 16 * (if x ∈ C then 1 else 0) - 8 * (if x ∈ B then 1 else 0)) ∧
  (∀ a ∈ C, ∀ x ∈ B, H a x = if x ∈ C then 1 else -1)))
    {x y a b : Fin n} (ha : a ∈ C) (hb : b ∈ C) (ne : (zs Finset.univ (fun u₀ => H x u₀ * H y u₀ * (H a u₀ * H b u₀))) ≠ 0) :
    y ∈ (Finset.univ.filter (fun u₁ => zs B (fun u₀ => H x u₀ * H u₁ u₀) ≠ 0)) := by
  have adj := ((spin_four z₀) h x y a b ne).1.trans ((frame_clique (zs := zs)) t ha hb)
  have eq (c : Fin n) (hc : c ∈ C) : H x c * H y c = H y a * H y b := by
    obtain ⟨d,_,g⟩ := (column_mate z₀) h t ha hb hc
    have u : (zs Finset.univ (fun u₀ => H x u₀ * H y u₀ * (H c u₀ * H d u₀))) ≠ 0 := by
      simp only [g] at ne
      exact ne
    have w := ((spin_four z₀) h x y c d u).2.1
    rw [w,(spin_sym (zs := zs)) h y a,(spin_sym (zs := zs)) h y b,g,(spin_sym (zs := zs)) h c y,(spin_sym (zs := zs)) h d y,Int.mul_comm]
  rw [(band_mem (zs := zs)),(frame_corr z₀) h t,adj]
  rw [(zval z₀) _ _ eq,t.1]
  rcases (spin_sign (zs := zs)) h y a with g | g <;> rcases (spin_sign (zs := zs)) h y b with w | w <;>
    rw [g,w] <;> decide

end ColumnProducts

section RankOneBlocks

variable {n : ℕ} {zs : Finset (Fin n) → (Fin n → ℤ) → ℤ}
  (z₀ : zs = fun C f => ((List.finRange n).map fun i => if i ∈ C then f i else 0).sum)

variable {H : Fin n → Fin n → ℤ} {C B : Finset (Fin n)}

include z₀ in
lemma zero_cross (h : (n = 256 ∧ (-16) ≠ 0 ∧ (∀ i, H i i = 1) ∧ (∀ i j, H i j = H j i) ∧
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧
  (∀ i j, i ≠ j → zs Finset.univ (fun x => H i x * H j x) = 0) ∧
  (∀ i j k, zs Finset.univ (fun x => H i x * (H j x * H k x)) =
      (-16) * H i j * H i k * H j k))) (t : (C.card = 8 ∧ B.card = 32 ∧ C ⊆ B ∧
  (∀ x, (zs C (H x)) = 16 * (if x ∈ C then 1 else 0) - 8 * (if x ∈ B then 1 else 0)) ∧
  (∀ a ∈ C, ∀ x ∈ B, H a x = if x ∈ C then 1 else -1)))
    {x y : Fin n} (ny : y ∉ (Finset.univ.filter (fun u₁ => zs B (fun u₀ => H x u₀ * H u₁ u₀) ≠ 0))) (u : Fin n) :
    (zs ((Finset.univ.filter (fun u₁ => zs C (fun u₀ => H u u₀ * H u₁ u₀) ≠ 0))) (fun u₀ => H x u₀ * H y u₀)) = 0 := by
  let F := fun z => H x z * H y z
  have zero (a : Fin n) (ha : a ∈ C) (b : Fin n) (hb : b ∈ C) :
      zs Finset.univ (fun z => H u a * H z a * (H u b * H z b) * F z) = 0 := by
    have d : (zs Finset.univ (fun u₀ => H x u₀ * H y u₀ * (H a u₀ * H b u₀))) = 0 := Classical.byContradiction fun e => ny ((four_band z₀) h t ha hb e)
    refine Eq.trans ?_ (show (H u a * H u b) * (zs Finset.univ (fun u₀ => H x u₀ * H y u₀ * (H a u₀ * H b u₀))) = 0 by rw [d,Int.mul_zero])
    rw [← (zl z₀)]
    apply (zext z₀)
    intro z _
    unfold F
    rw [(spin_sym (zs := zs)) h z a,(spin_sym (zs := zs)) h z b]
    grind only
  have w : zs Finset.univ (fun z => (zs C (fun u₀ => H u u₀ * H z u₀)) ^ 2 * F z) = 0 := by
    simp only [int_sq,(zprod z₀)]
    simp only [← (zr z₀)]
    rw [(zswap z₀),(zval z₀) _ 0 ?_,Int.mul_zero]
    intro a ha
    rw [(zswap z₀),(zval z₀) _ 0 (zero a ha),Int.mul_zero]
  have eq (z : Fin n) : (zs C (fun u₀ => H u u₀ * H z u₀)) ^ 2 * F z =
      64 * ((if z ∈ (Finset.univ.filter (fun u₁ => zs C (fun u₀ => H u u₀ * H u₁ u₀) ≠ 0)) then 1 else 0) * F z) := by
    by_cases e : z ∈ (Finset.univ.filter (fun u₁ => zs C (fun u₀ => H u u₀ * H u₁ u₀) ≠ 0))
    · rw [if_pos e,Int.one_mul]
      rcases ((large_band z₀) h t u).2 z e with d | d <;> rw [d] <;> rfl
    · have p := not_not.mp (((band_mem (zs := zs)) H C u z).not.mp e)
      simp [e,p]
  simp only [eq,(zl z₀),(zcut z₀)] at w
  change zs ((Finset.univ.filter (fun u₁ => zs C (fun u₀ => H u u₀ * H u₁ u₀) ≠ 0))) F = 0
  omega

include z₀ in
lemma cross_full (h : (n = 256 ∧ (-16) ≠ 0 ∧ (∀ i, H i i = 1) ∧ (∀ i j, H i j = H j i) ∧
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧
  (∀ i j, i ≠ j → zs Finset.univ (fun x => H i x * H j x) = 0) ∧
  (∀ i j k, zs Finset.univ (fun x => H i x * (H j x * H k x)) =
      (-16) * H i j * H i k * H j k))) (t : (C.card = 8 ∧ B.card = 32 ∧ C ⊆ B ∧
  (∀ x, (zs C (H x)) = 16 * (if x ∈ C then 1 else 0) - 8 * (if x ∈ B then 1 else 0)) ∧
  (∀ a ∈ C, ∀ x ∈ B, H a x = if x ∈ C then 1 else -1)))
    {x y : Fin n} (hy : y ∈ (Finset.univ.filter (fun u₁ => zs B (fun u₀ => H x u₀ * H u₁ u₀) ≠ 0))) (u : Fin n) :
    (zs ((Finset.univ.filter (fun u₁ => zs C (fun u₀ => H u u₀ * H u₁ u₀) ≠ 0))) (fun u₀ => H x u₀ * H y u₀)) = 32 ∨ (zs ((Finset.univ.filter (fun u₁ => zs C (fun u₀ => H u u₀ * H u₁ u₀) ≠ 0))) (fun u₀ => H x u₀ * H y u₀)) = -32 := by
  let A := (Finset.univ.filter (fun u₁ => zs C (fun u₀ => H u u₀ * H u₁ u₀) ≠ 0))
  let T := (Finset.univ.filter (fun u₁ => zs B (fun u₀ => H x u₀ * H u₁ u₀) ≠ 0))
  have c : A.card = 32 := ((large_band z₀) h t u).1
  have m : T.card = 8 := (band_count z₀) h t x
  let R := (fun u₁ => zs A (fun u₀ => H x u₀ * H u₁ u₀))
  let f := fun z => 1024 * (if z ∈ T then 1 else 0) - R z ^ 2
  have p (z : Fin n) (_ : z ∈ Finset.univ) : 0 ≤ f z := by
    have b : -(A.card : ℤ) ≤ R z ∧ R z ≤ (A.card : ℤ) := (corr_bound z₀) h A x z
    rw [c] at b
    by_cases g : z ∈ T
    · simp only [f,if_pos g]
      have r := Int.mul_nonneg (show 0 ≤ 32 - R z by omega) (show 0 ≤ 32 + R z by omega)
      grind only
    · have q : R z = 0 := (zero_cross z₀) h t g u
      simp [f,q,g]
  have e : zs Finset.univ f = 0 := by
    unfold f R
    rw [(zsub z₀),(zl z₀),total_set (zu z₀),((corr_moments z₀) h A x).2,m,c]
    rfl
  have z := (ztight z₀) f p e y (Finset.mem_univ _)
  unfold f at z
  rw [if_pos (show y ∈ T from hy)] at z
  have a : (R y - 32) * (R y + 32) = 0 := by grind only
  change R y = 32 ∨ R y = -32
  rcases Int.mul_eq_zero.mp a with r | r <;> omega

include z₀ in
lemma block_product (h : (n = 256 ∧ (-16) ≠ 0 ∧ (∀ i, H i i = 1) ∧ (∀ i j, H i j = H j i) ∧
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧
  (∀ i j, i ≠ j → zs Finset.univ (fun x => H i x * H j x) = 0) ∧
  (∀ i j k, zs Finset.univ (fun x => H i x * (H j x * H k x)) =
      (-16) * H i j * H i k * H j k))) (t : (C.card = 8 ∧ B.card = 32 ∧ C ⊆ B ∧
  (∀ x, (zs C (H x)) = 16 * (if x ∈ C then 1 else 0) - 8 * (if x ∈ B then 1 else 0)) ∧
  (∀ a ∈ C, ∀ x ∈ B, H a x = if x ∈ C then 1 else -1)))
    {x y : Fin n} (hy : y ∈ (Finset.univ.filter (fun u₁ => zs B (fun u₀ => H x u₀ * H u₁ u₀) ≠ 0)))
    {u v : Fin n} (hv : v ∈ (Finset.univ.filter (fun u₁ => zs C (fun u₀ => H u u₀ * H u₁ u₀) ≠ 0))) : H x v * H y v = H x u * H y u := by
  obtain ⟨d,hd,w⟩ := (corr_full z₀) h ((Finset.univ.filter (fun u₁ => zs C (fun u₀ => H u u₀ * H u₁ u₀) ≠ 0))) x y (by
    rw [((large_band z₀) h t u).1]
    exact (cross_full z₀) h t hy u)
  rw [w v hv,w u ((large_diag z₀) h t u)]
  simp only [Int.mul_assoc,(spin_sq (zs := zs)) h]

include z₀ in
lemma half_integral (h : (n = 256 ∧ (-16) ≠ 0 ∧ (∀ i, H i i = 1) ∧ (∀ i j, H i j = H j i) ∧
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧
  (∀ i j, i ≠ j → zs Finset.univ (fun x => H i x * H j x) = 0) ∧
  (∀ i j k, zs Finset.univ (fun x => H i x * (H j x * H k x)) =
      (-16) * H i j * H i k * H j k))) (t : (C.card = 8 ∧ B.card = 32 ∧ C ⊆ B ∧
  (∀ x, (zs C (H x)) = 16 * (if x ∈ C then 1 else 0) - 8 * (if x ∈ B then 1 else 0)) ∧
  (∀ a ∈ C, ∀ x ∈ B, H a x = if x ∈ C then 1 else -1)))
    {x y a b : Fin n} (ha : a ∈ C) (hb : b ∈ C) :
    ∃ m : ℤ, (zs Finset.univ (fun u₀ => H x u₀ * H y u₀ * (H a u₀ * H b u₀))) = 128*m := by
  by_cases ne : (zs Finset.univ (fun u₀ => H x u₀ * H y u₀ * (H a u₀ * H b u₀))) = 0
  · exact ⟨0,ne⟩
  have hy := (four_band z₀) h t ha hb ne
  let P := fun i => H x i * H y i = 1 ∧ H a i * H b i = 1
  have hp (i j : Fin n) (hj : j ∈ (Finset.univ.filter (fun u₁ => zs C (fun u₀ => H i u₀ * H u₁ u₀) ≠ 0))) (p : P i) : P j := by
    unfold P
    rw [(block_product z₀) h t hy hj, (large_const z₀) h t ha hb hj]
    exact p
  obtain ⟨m,hm⟩ := (block_indicator z₀) h t P hp
  have e (i : Fin n) : 4 * (if P i then 1 else 0) =
      1 + H x i * H y i + H a i * H b i + H x i * H y i * (H a i * H b i) := by
    unfold P
    rcases signmul ((spin_sign (zs := zs)) h x i) ((spin_sign (zs := zs)) h y i) with p | p <;>
      rcases signmul ((spin_sign (zs := zs)) h a i) ((spin_sign (zs := zs)) h b i) with q | q <;>
      rw [p,q] <;> decide
  have z := congrArg (zs Finset.univ) (funext e)
  simp only [(zl z₀),hm,(zadd z₀),(zconst z₀),(spin_n (zs := zs)) h,(spin_gram z₀) h] at z
  refine ⟨m-2-2*(if y=x then 1 else 0)-2*(if b=a then 1 else 0),?_⟩
  omega

end RankOneBlocks

section TranslationRows

variable {n : ℕ} {zs : Finset (Fin n) → (Fin n → ℤ) → ℤ}
  (z₀ : zs = fun C f => ((List.finRange n).map fun i => if i ∈ C then f i else 0).sum)

variable {H : Fin n → Fin n → ℤ} {C B : Finset (Fin n)}

include z₀ in
lemma four_energy (h : (n = 256 ∧ (-16) ≠ 0 ∧ (∀ i, H i i = 1) ∧ (∀ i j, H i j = H j i) ∧
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧
  (∀ i j, i ≠ j → zs Finset.univ (fun x => H i x * H j x) = 0) ∧
  (∀ i j k, zs Finset.univ (fun x => H i x * (H j x * H k x)) =
      (-16) * H i j * H i k * H j k))) (x a b : Fin n) :
    zs Finset.univ (fun y => (zs Finset.univ (fun u₀ => H x u₀ * H y u₀ * (H a u₀ * H b u₀))) ^ 2) = 65536 := by
  let f := fun i => H x i * (H a i * H b i)
  have p (i : Fin n) : f i * f i = 1 := by
    unfold f
    have u := (spin_sq (zs := zs)) h x i
    have v := (spin_sq (zs := zs)) h a i
    have w := (spin_sq (zs := zs)) h b i
    grind only
  have e (y : Fin n) : (zs Finset.univ (fun u₀ => H x u₀ * H y u₀ * (H a u₀ * H b u₀))) = zs Finset.univ (fun i => f i * H y i) := by
    apply (zext z₀)
    intro i _
    unfold f
    grind only
  simp only [e,int_sq,(spin_pair z₀) h Finset.univ Finset.univ f f,
    Finset.inter_self,p,(zconst z₀),(spin_n (zs := zs)) h]
  rfl

include z₀ in
lemma four_abs (h : (n = 256 ∧ (-16) ≠ 0 ∧ (∀ i, H i i = 1) ∧ (∀ i j, H i j = H j i) ∧
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧
  (∀ i j, i ≠ j → zs Finset.univ (fun x => H i x * H j x) = 0) ∧
  (∀ i j k, zs Finset.univ (fun x => H i x * (H j x * H k x)) =
      (-16) * H i j * H i k * H j k))) (x y a b : Fin n) :
    -256 ≤ (zs Finset.univ (fun u₀ => H x u₀ * H y u₀ * (H a u₀ * H b u₀))) ∧ (zs Finset.univ (fun u₀ => H x u₀ * H y u₀ * (H a u₀ * H b u₀))) ≤ 256 := by
  have t := (signed_bound z₀) Finset.univ _ (fun i =>
    signmul (signmul ((spin_sign (zs := zs)) h x i) ((spin_sign (zs := zs)) h y i))
      (signmul ((spin_sign (zs := zs)) h a i) ((spin_sign (zs := zs)) h b i)))
  rw [(spin_n (zs := zs)) h] at t
  exact t

include z₀ in
lemma four_on_block (h : (n = 256 ∧ (-16) ≠ 0 ∧ (∀ i, H i i = 1) ∧ (∀ i j, H i j = H j i) ∧
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧
  (∀ i j, i ≠ j → zs Finset.univ (fun x => H i x * H j x) = 0) ∧
  (∀ i j k, zs Finset.univ (fun x => H i x * (H j x * H k x)) =
      (-16) * H i j * H i k * H j k))) (t : (C.card = 8 ∧ B.card = 32 ∧ C ⊆ B ∧
  (∀ x, (zs C (H x)) = 16 * (if x ∈ C then 1 else 0) - 8 * (if x ∈ B then 1 else 0)) ∧
  (∀ a ∈ C, ∀ x ∈ B, H a x = if x ∈ C then 1 else -1)))
    {x y a b : Fin n} (ha : a ∈ C) (hb : b ∈ C)
    (ne : (zs Finset.univ (fun u₀ => H x u₀ * H y u₀ * (H a u₀ * H b u₀))) ≠ 0) :
    ∀ z ∈ B, H x z * H y z = H a x * H b x := by
  obtain ⟨_,d,hd,e⟩ := (band_link z₀) h t ((four_band z₀) h t ha hb ne)
  have c := ((spin_four z₀) h x y a b ne).2.2
  rw [e a (t.2.2.1 ha)] at c
  intro z hz
  rw [(spin_sym (zs := zs)) h a x,(spin_sym (zs := zs)) h b x,e z hz,c]
  have u := (spin_sq (zs := zs)) h x z
  have v := (spin_sq (zs := zs)) h x a
  grind only

include z₀ in
lemma positive_translation (h : (n = 256 ∧ (-16) ≠ 0 ∧ (∀ i, H i i = 1) ∧ (∀ i j, H i j = H j i) ∧
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧
  (∀ i j, i ≠ j → zs Finset.univ (fun x => H i x * H j x) = 0) ∧
  (∀ i j k, zs Finset.univ (fun x => H i x * (H j x * H k x)) =
      (-16) * H i j * H i k * H j k))) (t : (C.card = 8 ∧ B.card = 32 ∧ C ⊆ B ∧
  (∀ x, (zs C (H x)) = 16 * (if x ∈ C then 1 else 0) - 8 * (if x ∈ B then 1 else 0)) ∧
  (∀ a ∈ C, ∀ x ∈ B, H a x = if x ∈ C then 1 else -1)))
    {a b : Fin n} (ha : a ∈ C) (hb : b ∈ C) (ab : a ≠ b)
    {x : Fin n} (hx : x ∉ B) (px : H a x * H b x = 1) :
    ∃ y, ∀ i, H x i * H y i = H a i * H b i := by
  by_contra bad
  let D := fun y => (zs Finset.univ (fun u₀ => H x u₀ * H y u₀ * (H a u₀ * H b u₀)))
  let R := (fun u₁ => zs B (fun u₀ => H x u₀ * H u₁ u₀))
  have atx : D x = 0 := by simp only [D,(spin_sq (zs := zs)) h,Int.one_mul,(spin_orth (zs := zs)) h a b ab]
  have p (y : Fin n) (_ : y ∈ Finset.univ) :
      D y ^ 2 + 16384 * (if y=x then 1 else 0) ≤ 8 * (R y ^ 2 + 32 * R y) := by
    by_cases e : y=x
    · subst y
      unfold R
      rw [atx,(corr_diag z₀) h,t.2.1,if_pos rfl]
      decide
    rw [if_neg e, Int.mul_zero, Int.add_zero]
    by_cases z : D y = 0
    · rw [z]
      unfold R
      rcases (frame_quantized z₀) h t x y with r | r | r <;> rw [r] <;> decide
    have r : R y = 32 := by
      unfold R
      rw [(zval z₀) _ _ ((four_on_block z₀) h t ha hb z),px,t.2.1]; rfl
    have g : ¬∃ m : ℤ, D y = 256*m := by
      intro u
      obtain ⟨d,_,q⟩ := (four_sign z₀) h _ _ _ _ z u
      have w := q x
      rw [(spin_diag (zs := zs)) h,Int.one_mul,(spin_sym (zs := zs)) h y x,((spin_four z₀) h x y a b z).1,
        (frame_clique (zs := zs)) t ha hb,px,Int.mul_one] at w
      exact bad ⟨y,fun i => by rw [q,← w,Int.one_mul]⟩
    obtain ⟨m,hm⟩ := (half_integral z₀) h t (x := x) (y := y) ha hb
    have u := (four_abs z₀) h x y a b
    have v : D y = -128 ∨ D y = 128 := by
      have a1 : D y ≠ 256 := fun eq => g ⟨1,by omega⟩
      have a2 : D y ≠ -256 := fun eq => g ⟨-1,by omega⟩
      unfold D at *
      omega
    rcases v with v | v <;> rw [r,v] <;> decide
  have g := (zle z₀) p
  unfold D R at g
  simp only [(zadd z₀),(zl z₀),total_delta (zu z₀),(four_energy z₀) h,((corr_moments z₀) h B x).2,
    ((corr_moments z₀) h B x).1,(frame_balance z₀) h t hx,t.2.1] at g
  omega

include z₀ in
lemma all_translation (h : (n = 256 ∧ (-16) ≠ 0 ∧ (∀ i, H i i = 1) ∧ (∀ i j, H i j = H j i) ∧
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧
  (∀ i j, i ≠ j → zs Finset.univ (fun x => H i x * H j x) = 0) ∧
  (∀ i j k, zs Finset.univ (fun x => H i x * (H j x * H k x)) =
      (-16) * H i j * H i k * H j k))) (t : (C.card = 8 ∧ B.card = 32 ∧ C ⊆ B ∧
  (∀ x, (zs C (H x)) = 16 * (if x ∈ C then 1 else 0) - 8 * (if x ∈ B then 1 else 0)) ∧
  (∀ a ∈ C, ∀ x ∈ B, H a x = if x ∈ C then 1 else -1)))
    {a b : Fin n} (ha : a ∈ C) (hb : b ∈ C) (ab : a ≠ b)
    (x : Fin n) : ∃ y, ∃ d : ℤ, d*d=1 ∧
      ∀ i, H x i * H y i = d * (H a i * H b i) := by
  obtain ⟨y,_,w⟩ := zany z₀ (C := Finset.univ) (fun y => (zs Finset.univ (fun u₀ => H x u₀ * H y u₀ * (H a u₀ * H b u₀))) ^ 2)
    (by rw [(four_energy z₀) h]; decide)
  have ne : (zs Finset.univ (fun u₀ => H x u₀ * H y u₀ * (H a u₀ * H b u₀))) ≠ 0 := by intro e; apply w; rw [e]; rfl
  have xy : x ≠ y := by
    intro e
    subst y
    apply ne
    simp only [(spin_sq (zs := zs)) h,Int.one_mul,(spin_orth (zs := zs)) h a b ab]
  let d := H a x * H b x
  have plus (z : Fin n) (e : H a z * H b z = 1) : H x z * H y z = d := by
    by_cases hz : z ∈ B
    · exact (four_on_block z₀) h t ha hb ne z hz
    obtain ⟨u,hu⟩ := (positive_translation z₀) h t ha hb ab hz e
    have m : (zs Finset.univ (fun u₀ => H x u₀ * H y u₀ * (H z u₀ * H u u₀))) ≠ 0 := by
      simp only [hu]
      exact ne
    have b := ((spin_four z₀) h _ _ _ _ m).2.2
    rw [← b,(spin_sym (zs := zs)) h x z,(spin_sym (zs := zs)) h x u,hu]
  have q (z : Fin n) : H x z * H y z * (H a z * H b z) =
      d + d * (H a z * H b z) - H x z * H y z := by
    rcases signmul ((spin_sign (zs := zs)) h a z) ((spin_sign (zs := zs)) h b z) with p | p
    · rw [plus z p,p]; grind only
    · rw [p]; grind only
  have mul : (zs Finset.univ (fun u₀ => H x u₀ * H y u₀ * (H a u₀ * H b u₀))) = 256*d := by
    simp only [q,(zsub z₀),(zadd z₀),(zl z₀),(zconst z₀),(spin_n (zs := zs)) h,(spin_orth (zs := zs)) h a b ab,
      (spin_orth (zs := zs)) h x y xy,Int.mul_zero,Int.add_zero,Int.sub_zero]
  exact ⟨y,(four_sign z₀) h _ _ _ _ ne ⟨d,mul⟩⟩

end TranslationRows

section Complement

open scoped Classical

variable {n : ℕ} {zs : Finset (Fin n) → (Fin n → ℤ) → ℤ}
  (z₀ : zs = fun C f => ((List.finRange n).map fun i => if i ∈ C then f i else 0).sum)

variable {G : SimpleGraph (Fin n)} {k l m : ℤ}

lemma initial_flip (G : SimpleGraph (Fin n)) (a : Triple n) :
    initialColor Gᶜ a = fun i j =>
      ((initialColor G a i j).1, ¬(initialColor G a i j).1 ∧ ¬(initialColor G a i j).2) := rfl

lemma stable_flip (g : Stable3WL G) : Stable3WL Gᶜ := by
  intro a b e
  have z : initialColor G a = initialColor G b := by
    have d := initial_flip Gᶜ a
    rw [compl_compl,e] at d
    rw [d,← initial_flip Gᶜ b,compl_compl]
  let f := fun p : Fin 3 → Fin 3 → Fin 3 → Prop × Prop =>
    fun i j k => ((p i j k).1, ¬(p i j k).1 ∧ ¬(p i j k).2)
  have w := congrArg (Multiset.map f) (g a b z)
  simp only [replacementColors,Multiset.map_map] at w
  exact w

lemma motion_flip (g : (∃ f : Gᶜ ≃g Gᶜ, ∃ v, f v ≠ v)) : (∃ f : G ≃g G, ∃ v, f v ≠ v) := by
  obtain ⟨f,x,h⟩ := g
  have m (i j : Fin n) : G.Adj (f i) (f j) ↔ G.Adj i j := by
    by_cases e : i = j
    · subst j; simp
    have a := f.map_adj_iff (v := i) (w := j)
    have d : f i ≠ f j := fun t => e (f.injective t)
    simpa only [SimpleGraph.compl_adj,e,d,ne_eq,not_false_eq_true,true_and,
      not_iff_not] using a
  exact ⟨RelIso.mk f.toEquiv (fun {i j} => m i j),x,h⟩

include z₀ in
lemma data_flip (g : ((∀ x, ((Finset.univ : Finset (Fin _)).val.countP (G.Adj x) : ℤ) = k) ∧
  ∀ x y, x ≠ y →
    ((Finset.univ : Finset (Fin _)).val.countP (fun i => G.Adj x i ∧ G.Adj y i) : ℤ) =
    if G.Adj x y then l else m)) :
    ((fun G : SimpleGraph (Fin _) => (∀ x, ((Finset.univ : Finset (Fin _)).val.countP (G.Adj x) : ℤ) = ((n : ℤ) - k - 1)) ∧
  ∀ x y, x ≠ y →
    ((Finset.univ : Finset (Fin _)).val.countP (fun i => G.Adj x i ∧ G.Adj y i) : ℤ) =
    if G.Adj x y then (n - 2*k + m - 2) else (n - 2*k + l)) Gᶜ) := by
  let A := fun x y => if G.Adj x y then (1:ℤ) else 0
  let D := fun x y : Fin n => if y=x then (1:ℤ) else 0
  let P := fun x i => if Gᶜ.Adj x i then (1:ℤ) else 0
  have ha (x y : Fin n) : A x y = if G.Adj x y then 1 else 0 := rfl
  have hd (x : Fin n) : zs Finset.univ (A x) = k := (count_total (zu z₀) _).trans (g.1 x)
  have hp := matrix_entry (zu z₀) ha hd g.2
  have e (x i : Fin n) : P x i = 1 - A x i - D x i := by
    by_cases eq : i=x
    · subst i; simp [P,A,D]
    · by_cases a : G.Adj x i <;> simp [P,A,D,SimpleGraph.compl_adj,a,eq,Ne.symm eq]
  have de (x : Fin n) : zs Finset.univ (D x) = 1 := total_delta (zu z₀) x
  constructor
  · intro x
    rw [← count_total (zu z₀)]
    refine Eq.trans (b := zs Finset.univ (P x)) ((zext z₀) ?_) ?_
    · intro i _
      by_cases h : Gᶜ.Adj x i <;> simp only [P,h,if_true,if_false]
    rw [funext (e x),(zsub z₀),(zsub z₀),total_const (zu z₀),hd,de]
    omega
  intro x y xy
  have q (i : Fin n) : (if Gᶜ.Adj x i ∧ Gᶜ.Adj y i then (1:ℤ) else 0) =
      1 - A x i - A y i + A x i * A y i -
      (1-A x y) * D x i - (1-A x y) * D y i := by
    have c : (if Gᶜ.Adj x i ∧ Gᶜ.Adj y i then (1:ℤ) else 0) = P x i * P y i := by
      by_cases h : Gᶜ.Adj x i <;> by_cases d : Gᶜ.Adj y i <;>
        simp only [P,h,d,true_and,false_and,if_true,if_false] <;> decide
    rw [c,e,e]
    by_cases a : i=x
    · subst i
      simp only [D,if_pos rfl,if_neg xy,entry_symm ha y x]
      have f : A x x = 0 := by simp [A]
      rw [f]
      grind only
    by_cases b : i=y
    · subst i
      simp only [D,if_pos rfl,if_neg (Ne.symm xy)]
      have f : A y y = 0 := by simp [A]
      rw [f]
      grind only
    simp only [D,if_neg a,if_neg b]
    grind only
  rw [← count_total (zu z₀)]
  refine Eq.trans (b := zs Finset.univ (fun i => 1 - A x i - A y i + A x i * A y i -
    (1-A x y) * D x i - (1-A x y) * D y i)) ((zext z₀) ?_) ?_
  · intro i _
    refine Eq.trans ?_ (q i)
    by_cases d : Gᶜ.Adj x i ∧ Gᶜ.Adj y i <;> simp only [d,if_false]
  simp only [(zsub z₀),(zadd z₀),total_const (zu z₀),hd,hp,(zl z₀),de,if_neg (Ne.symm xy)]
  rw [ha]
  by_cases a : G.Adj x y <;> simp [a,xy] <;> omega

end Complement

section PointPairData

open scoped Classical

variable {n : ℕ} {zs : Finset (Fin n) → (Fin n → ℤ) → ℤ}
  (z₀ : zs = fun C f => ((List.finRange n).map fun i => if i ∈ C then f i else 0).sum)

variable {G : SimpleGraph (Fin n)} {k l m : ℤ}
    {A : Fin n → Fin n → ℤ}

include z₀ in
lemma row_data (ha : ∀ x i, A x i = if G.Adj x i then 1 else 0)
    (d : ((∀ x, ((Finset.univ : Finset (Fin _)).val.countP (G.Adj x) : ℤ) = k) ∧
  ∀ x y, x ≠ y →
    ((Finset.univ : Finset (Fin _)).val.countP (fun i => G.Adj x i ∧ G.Adj y i) : ℤ) =
    if G.Adj x y then l else m)) (x : Fin n) : zs Finset.univ (A x) = k :=
  (congrArg _ (funext (ha x))).trans ((count_total (zu z₀) _).trans (d.1 x))

include z₀ in
lemma point_gram (ha : ∀ x i, A x i = if G.Adj x i then 1 else 0)
    (d : ((∀ x, ((Finset.univ : Finset (Fin _)).val.countP (G.Adj x) : ℤ) = k) ∧
  ∀ x y, x ≠ y →
    ((Finset.univ : Finset (Fin _)).val.countP (fun i => G.Adj x i ∧ G.Adj y i) : ℤ) =
    if G.Adj x y then l else m)) (x y : Fin n) :
    zs Finset.univ (fun i => A x i * A y i) =
      (k - m) * (if y=x then 1 else 0) + (l - m) * A x y + m :=
  matrix_entry (zu z₀) ha ((row_data z₀) ha d) d.2 x y

include z₀ in
lemma profile_zsum (ha : ∀ x i, A x i = if G.Adj x i then 1 else 0)
    (hk : ∀ x, zs Finset.univ (A x) = k) {p : ℤ} {x y : Fin n} (xy : x ≠ y)
    (ep : zs Finset.univ (fun i => A x i * A y i) = p)
    {T : Fin n → ℤ} {q v w r : ℤ}
    (tx : T x = p) (ty : T y = p)
    (shape : ∀ i, i ≠ x → i ≠ y → T i =
      if A x i = 1 then (if A y i = 1 then q else v)
      else (if A y i = 1 then w else r))
    (f : ℤ → ℤ → ℤ → ℤ) :
    zs Finset.univ (fun i => f (A x i) (A y i) (T i)) =
      p*f 1 1 q + (k-p-A x y)*(f 1 0 v + f 0 1 w) +
      ((n : ℤ)-2-2*k+2*A x y+p)*f 0 0 r + f 0 (A x y) p + f (A x y) 0 p := by
  let U := fun i => f (A x i) (A y i) (T i)
  let V := fun i => f 0 0 r + (f 1 0 v - f 0 0 r)*A x i + (f 0 1 w-f 0 0 r)*A y i +
      (f 1 1 q-f 1 0 v-f 0 1 w+f 0 0 r)*(A x i * A y i)
  have e (i : Fin n) : U i = V i + (U x-V x)*(if i=x then 1 else 0) +
      (U y-V y)*(if i=y then 1 else 0) := by
    by_cases ix : i=x
    · subst i; rw [if_pos rfl,if_neg xy]; grind only
    by_cases iy : i=y
    · subst i; rw [if_neg (Ne.symm xy),if_pos rfl]; grind only
    unfold U V
    rw [shape i ix iy,if_neg ix,if_neg iy]
    rcases entry_binary ha x i with a | a <;> rcases entry_binary ha y i with b | b <;>
      rw [a,b] <;> simp only [if_true,if_false,zero_ne_one] <;> grind only
  have he := congrArg (zs Finset.univ) (funext e)
  simp only [(zadd z₀),(zl z₀),total_delta (zu z₀)] at he
  have ev : zs Finset.univ V = (n : ℤ)*f 0 0 r + (f 1 0 v - f 0 0 r)*k +
      (f 0 1 w-f 0 0 r)*k + (f 1 1 q-f 1 0 v-f 0 1 w+f 0 0 r)*p := by
    simp only [V,(zadd z₀),(zl z₀),total_const (zu z₀),hk,ep]
  have d (i : Fin n) : A i i = 0 := by simp [ha]
  change zs Finset.univ U = _
  rw [he,ev]
  unfold U V
  rw [d,d,tx,ty,entry_symm ha y x]
  grind only

include z₀ in
lemma weighted_data (ha : ∀ x i, A x i = if G.Adj x i then 1 else 0)
    (d : ((∀ x, ((Finset.univ : Finset (Fin _)).val.countP (G.Adj x) : ℤ) = k) ∧
  ∀ x y, x ≠ y →
    ((Finset.univ : Finset (Fin _)).val.countP (fun i => G.Adj x i ∧ G.Adj y i) : ℤ) =
    if G.Adj x y then l else m)) {F T : Fin n → ℤ}
    (hf : ∀ i, F i * F i = F i)
    (ht : ∀ v, T v = zs Finset.univ (fun i => A v i * F i)) :
    zs Finset.univ T = k * zs Finset.univ F ∧
    (∀ z, zs Finset.univ (fun i => T i * A z i) =
      (k-m)*F z + (l-m)*T z + m*zs Finset.univ F) ∧
    zs Finset.univ (fun i => T i ^ 2) = (k-m)*zs Finset.univ F +
      (l-m)*zs Finset.univ (fun i => T i * F i) + m*(zs Finset.univ F)^2 := by
  have g := sign_count_transfer (zu z₀) ha ht
  have e (z : Fin n) : zs Finset.univ (fun i => T i * A z i) =
      (k-m)*F z + (l-m)*T z + m*zs Finset.univ F := by
    have w (i : Fin n) : F i * zs Finset.univ (fun u => A i u * A z u) =
        (k-m)*((if i=z then 1 else 0)*F i) + (l-m)*(A z i * F i) + m*F i := by
      rw [(point_gram z₀) ha d,entry_symm ha i z]
      by_cases a : i=z
      · subst i; grind only
      · rw [if_neg a, if_neg (Ne.symm a)]; grind only
    rw [g]
    simp only [w,(zadd z₀),(zl z₀),total_single (zu z₀),ht]
  refine ⟨?_,e,?_⟩
  · simpa only [Int.mul_one,(row_data z₀) ha d,(zl z₀),Int.mul_comm _ k] using g (fun _ => 1)
  have u (z : Fin n) : zs Finset.univ (fun i => A z i * T i) =
      (k-m)*F z + (l-m)*T z + m*zs Finset.univ F := by
    refine Eq.trans ?_ (e z)
    exact (zext z₀) fun i _ => Int.mul_comm _ _
  have w (i : Fin n) : F i * ((k-m)*F i + (l-m)*T i + m*zs Finset.univ F) =
      (k-m)*F i + (l-m)*(T i * F i) + (m*zs Finset.univ F)*F i := by
    have a := hf i
    grind only
  simp only [int_sq,g T,u,w,(zadd z₀),(zl z₀)]
  grind only

include z₀ in
lemma parameter_pair (ha : ∀ x i, A x i = if G.Adj x i then 1 else 0)
    (d : ((∀ x, ((Finset.univ : Finset (Fin _)).val.countP (G.Adj x) : ℤ) = k) ∧
  ∀ x y, x ≠ y →
    ((Finset.univ : Finset (Fin _)).val.countP (fun i => G.Adj x i ∧ G.Adj y i) : ℤ) =
    if G.Adj x y then l else m)) (st : Stable3WL G)
    {x y : Fin n} (xy : x ≠ y) {p : ℤ}
    (ep : zs Finset.univ (fun i => A x i * A y i) = p)
    (ne : k-p-A x y ≠ 0) :
    ∃ q v r : ℤ, (0 ≤ q ∧ q ≤ p ∧
  p*q + (k-p-(A x y))*v = (l-(A x y))*p ∧
  p*q + 2*(k-p-(A x y))*v + ((n : ℤ)-2-2*k+2*(A x y)+p)*r = (k-2)*p ∧
  p*q^2 + 2*(k-p-(A x y))*v^2 + ((n : ℤ)-2-2*k+2*(A x y)+p)*r^2 + 2*p^2 =
    (k-m)*p + (l-m)*p*q + m*p^2) ∧
      ∀ i, i ≠ x → i ≠ y →
      zs Finset.univ (fun z => A i z * (A x z * A y z)) =
        if A x i = 1 then (if A y i = 1 then q else v)
        else (if A y i = 1 then v else r) := by
  let F := fun u => A x u * A y u
  let T := fun i => zs Finset.univ (fun z => A i z * F z)
  have hf (i : Fin n) : F i * F i = F i := pair_moment_binary ha x y i
  have ht (i : Fin n) : T i = zs Finset.univ (fun z => A i z * F z) := rfl
  have mF : zs Finset.univ F = p := ep
  have bin (i : Fin n) : F i = 0 ∨ F i = 1 := by
    unfold F
    rcases entry_binary ha x i with e | e <;> rcases entry_binary ha y i with f | f <;>
      simp [e,f]
  have pos : 0 ≤ p := by rw [← mF]; exact (zpos z₀) _ fun i _ => by have := bin i; omega
  have bd (i : Fin n) : 0 ≤ T i ∧ T i ≤ p := by
    rw [ht,← mF]
    constructor
    · apply (zpos z₀)
      intro u _
      rcases entry_binary ha i u with a | a <;> have := bin u <;> rw [a] <;> omega
    · apply (zle z₀)
      intro u _
      rcases entry_binary ha i u with a | a <;> have := bin u <;> rw [a] <;> omega
  have sc (a b : ℤ) : ∃ z : ℤ, 0 ≤ z ∧ z ≤ p ∧
      ∀ i, i ≠ x → i ≠ y → A x i = a → A y i = b → T i = z := by
    by_cases e : ∃ i, i ≠ x ∧ i ≠ y ∧ A x i = a ∧ A y i = b
    · obtain ⟨u,hx,hy,h1,h2⟩ := e
      exact ⟨T u,(bd u).1,(bd u).2,fun i ix iy g j =>
        triple_transfer (zu z₀) ha st x y i u ix iy hx hy (g.trans h1.symm) (j.trans h2.symm)⟩
    · exact ⟨0,by omega,pos,fun i ix iy g j => False.elim (e ⟨i,ix,iy,g,j⟩)⟩
  obtain ⟨q,hq,bq,Q⟩ := sc 1 1
  obtain ⟨v,_,_,V⟩ := sc 1 0
  obtain ⟨w,_,_,W⟩ := sc 0 1
  obtain ⟨r,_,_,R⟩ := sc 0 0
  have shape (i : Fin n) (ix : i ≠ x) (iy : i ≠ y) :
      T i = if A x i = 1 then (if A y i = 1 then q else v)
        else (if A y i = 1 then w else r) := by
    rcases entry_binary ha x i with a | a <;> rcases entry_binary ha y i with b | b <;>
      simp [a,b,R i ix iy,V i ix iy,W i ix iy,Q i ix iy]
  have tx : T x = p := by
    refine Eq.trans ?_ mF
    apply (zext z₀)
    intro u _
    rcases entry_binary ha x u with a | a <;> simp [F,a]
  have ty : T y = p := by
    refine Eq.trans ?_ mF
    apply (zext z₀)
    intro u _
    rcases entry_binary ha y u with a | a <;> simp [F,a]
  have fx : F x = 0 := by simp [F,ha]
  have fy : F y = 0 := by simp [F,ha]
  obtain ⟨e,u,j⟩ := (weighted_data z₀) ha d hf ht
  have ux := u x
  have uy := u y
  rw [mF,tx,fx] at ux
  rw [mF,ty,fy] at uy
  rw [mF] at e j
  have z := (profile_zsum z₀) ha ((row_data z₀) ha d) xy ep tx ty shape
  have a := z (fun a _ t => t*a)
  have b := z (fun _ b t => t*b)
  rw [ux] at a
  rw [uy] at b
  simp only [Int.mul_one, Int.mul_zero, Int.add_zero, Int.zero_add] at a b
  have eq : v=w := Int.eq_of_mul_eq_mul_left ne (by omega)
  subst w
  have t := z (fun _ _ t => t)
  have f := z (fun a b t => t*(a*b))
  have j' := z (fun _ _ t => t^2)
  rw [e] at t
  change zs Finset.univ (fun i => T i * F i) = _ at f
  rw [j,f] at j'
  refine ⟨q,v,r,⟨hq,bq,?_,?_,?_⟩,shape⟩
  all_goals
    clear z u j e ux uy f Q V W R sc bin ht hf ep mF tx ty fx fy bd shape ha st
    grind only

end PointPairData

section NegativeEight

open scoped Classical

variable {n : ℕ} {zs : Finset (Fin n) → (Fin n → ℤ) → ℤ}
  (z₀ : zs = fun C f => ((List.finRange n).map fun i => if i ∈ C then f i else 0).sum)

variable {G : SimpleGraph (Fin n)} {A H : Fin n → Fin n → ℤ}

lemma negative_values (e q v r : ℤ) (a : e = 0 ∨ e = 1)
    (h : (0 ≤ q ∧ q ≤ 72 ∧
  72*q + (136-72-e)*v = (72-e)*72 ∧
  72*q + 2*(136-72-e)*v + ((256 : ℤ)-2-2*136+2*e+72)*r = (136-2)*72 ∧
  72*q^2 + 2*(136-72-e)*v^2 + ((256 : ℤ)-2-2*136+2*e+72)*r^2 + 2*72^2 =
    (136-72)*72 + (72-72)*72*q + 72*72^2)) :
    q = 40 - 4*e ∧ v = 36 + 4*e ∧ r = 40 - 4*e := by
  obtain ⟨_,_,u,w,p⟩ := h
  rcases a with rfl | rfl
  · have f : (q-40)*(55*q-2008) = 0 := by grind only
    rcases Int.mul_eq_zero.mp f with t | t <;> omega
  · have f : (q-36)*(2*q-79) = 0 := by grind only
    rcases Int.mul_eq_zero.mp f with t | t <;> omega

include z₀ in
lemma negative_trip (ha : ∀ x i, A x i = if G.Adj x i then 1 else 0)
    (d : ((∀ x, ((Finset.univ : Finset (Fin _)).val.countP (G.Adj x) : ℤ) = 136) ∧
  ∀ x y, x ≠ y →
    ((Finset.univ : Finset (Fin _)).val.countP (fun i => G.Adj x i ∧ G.Adj y i) : ℤ) =
    if G.Adj x y then 72 else 72)) (hn : n = 256) (st : Stable3WL G)
    (x y z : Fin n) (xy : x ≠ y) (zx : z ≠ x) (zy : z ≠ y) :
    304 - 8 * zs Finset.univ (fun i => A z i * (A x i * A y i)) =
      -16 * (1-2*A x y) * (1-2*A x z) * (1-2*A y z) := by
  have e := entry_binary ha x y
  have p := (point_gram z₀) ha d x y
  rw [if_neg (Ne.symm xy)] at p
  have r : zs Finset.univ (fun i => A x i * A y i) = 72 := by omega
  obtain ⟨q,v,t,m,f⟩ := (parameter_pair z₀) ha d st xy r (by omega)
  rw [hn] at m
  obtain ⟨a,b,c⟩ := negative_values _ q v t e m
  rw [f z zx zy,a,b,c]
  rcases e with u | u <;> rcases entry_binary ha x z with w | w <;>
    rcases entry_binary ha y z with k | k <;> rw [u,w,k] <;> decide

include z₀ in
lemma negative_spin (hh : ∀ x i, H x i = if G.Adj x i then -1 else 1)
    (d : ((∀ x, ((Finset.univ : Finset (Fin _)).val.countP (G.Adj x) : ℤ) = 136) ∧
  ∀ x y, x ≠ y →
    ((Finset.univ : Finset (Fin _)).val.countP (fun i => G.Adj x i ∧ G.Adj y i) : ℤ) =
    if G.Adj x y then 72 else 72)) (hn : n = 256) (st : Stable3WL G) :
    (n = 256 ∧ (-16) ≠ 0 ∧ (∀ i, H i i = 1) ∧ (∀ i j, H i j = H j i) ∧
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧
  (∀ i j, i ≠ j → zs Finset.univ (fun x => H i x * H j x) = 0) ∧
  (∀ i j k, zs Finset.univ (fun x => H i x * (H j x * H k x)) =
      (-16) * H i j * H i k * H j k)) := by
  let A := fun x i => if G.Adj x i then (1 : ℤ) else 0
  have ha (x i : Fin n) : A x i = if G.Adj x i then 1 else 0 := rfl
  have hd := (row_data z₀) ha d
  have hp (i j : Fin n) : zs Finset.univ (fun z => A i z * A j z) =
      64 * (if j=i then 1 else 0) + 72 := by
    rw [(point_gram z₀) ha d]
    grind only
  have e (i j : Fin n) : H i j = 1 - 2 * A i j := by
    by_cases h : G.Adj i j <;> simp [hh, ha, h]
  have n' : (n : ℤ) = 256 := by omega
  have row (i : Fin n) : zs Finset.univ (H i) = -16 := by
    rw [funext (e i), total_sub (zu z₀), total_const (zu z₀), total_left (zu z₀), hd, n']
    omega
  refine ⟨hn,by decide,by intro i; simp [hh],sign_sym hh,?_,?_,?_⟩
  · intro i j
    by_cases a : G.Adj i j <;> simp [hh,a]
  · intro i j h
    have E (x : Fin n) : H i x * H j x =
        1 - 2 * A i x - 2 * A j x + 4 * (A i x * A j x) := by
      rw [e, e]
      grind only
    simp only [E, total_add (zu z₀), total_sub (zu z₀), total_const (zu z₀), total_left (zu z₀), hd, hp,
      if_neg (Ne.symm h), n']
    omega
  · intro i j k
    by_cases h : j = k
    · subst k
      simp only [sign_sq hh, Int.mul_one, row]
      rw [show H j j = 1 by simp [hh]]
      have q := sign_sq hh i j
      grind only
    by_cases a : i = j
    · subst j
      simp only [← Int.mul_assoc, sign_sq hh, Int.one_mul, row]
      rw [show H i i = 1 by simp [hh]]
      have q := sign_sq hh i k
      grind only
    by_cases b : i = k
    · subst k
      have r (x : Fin n) : H i x * (H j x * H i x) = H j x := by
        rw [Int.mul_comm (H j x), ← Int.mul_assoc, sign_sq hh, Int.one_mul]
      simp only [r, row, sign_sym hh j i]
      rw [show H i i = 1 by simp [hh]]
      have q := sign_sq hh i j
      grind only
    have aff (x : Fin n) : H i x * (H j x * H k x) =
        1 - 2 * (A i x + A j x + A k x) +
        4 * (A i x * A j x + A i x * A k x + A j x * A k x) -
        8 * (A i x * (A j x * A k x)) := by
      simp only [e]
      grind only
    have ht := (negative_trip z₀) ha d hn st j k i h a b
    simp only [aff, total_add (zu z₀), total_sub (zu z₀), total_const (zu z₀), total_left (zu z₀), hd, hp,
      if_neg (Ne.symm a), if_neg (Ne.symm b), if_neg (Ne.symm h), n']
    rw [e, e, e, entry_symm ha i j, entry_symm ha i k]
    grind only

include z₀ in
lemma negative_signs (hh : ∀ x i, H x i = @ite ℤ (Gᶜ.Adj x i) (Classical.propDecidable _) (-1) 1)
    (d : ((∀ x, ((Finset.univ : Finset (Fin _)).val.countP (G.Adj x) : ℤ) = 119) ∧
  ∀ x y, x ≠ y →
    ((Finset.univ : Finset (Fin _)).val.countP (fun i => G.Adj x i ∧ G.Adj y i) : ℤ) =
    if G.Adj x y then 54 else 56)) (hn : n = 256) (st : Stable3WL G) :
    (n = 256 ∧ (-16) ≠ 0 ∧ (∀ i, H i i = 1) ∧ (∀ i j, H i j = H j i) ∧
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧
  (∀ i j, i ≠ j → zs Finset.univ (fun x => H i x * H j x) = 0) ∧
  (∀ i j k, zs Finset.univ (fun x => H i x * (H j x * H k x)) =
      (-16) * H i j * H i k * H j k)) := by
  have p : ((fun G : SimpleGraph (Fin _) => (∀ x, ((Finset.univ : Finset (Fin _)).val.countP (G.Adj x) : ℤ) = 136) ∧
  ∀ x y, x ≠ y →
    ((Finset.univ : Finset (Fin _)).val.countP (fun i => G.Adj x i ∧ G.Adj y i) : ℤ) =
    if G.Adj x y then 72 else 72) Gᶜ) := by
    have t := (data_flip z₀) d
    rw [show (n : ℤ) = 256 by omega] at t
    exact t
  exact (negative_spin z₀) hh p hn (stable_flip st)

include z₀ in
lemma negative_motion (h : (n = 256 ∧ (-16) ≠ 0 ∧ (∀ i, H i i = 1) ∧ (∀ i j, H i j = H j i) ∧
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧
  (∀ i j, i ≠ j → zs Finset.univ (fun x => H i x * H j x) = 0) ∧
  (∀ i j k, zs Finset.univ (fun x => H i x * (H j x * H k x)) =
      (-16) * H i j * H i k * H j k)))
    (hh : ∀ x i, H x i = @ite ℤ (Gᶜ.Adj x i) (Classical.propDecidable _) (-1) 1)
    (C : Finset (Fin n)) (hc : C.card = 8)
    (hp : ∀ x ∈ C, ∀ y ∈ C, H x y = 1) : (∃ f : G ≃g G, ∃ v, f v ≠ v) := by
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < C.card by omega)
  obtain ⟨b,hb⟩ := Finset.card_pos.mp (show 0 < (C.erase a).card by
    rw [Finset.card_erase_of_mem ha]; omega)
  obtain ⟨ne,m⟩ := Finset.mem_erase.mp hb
  have r := symmetry_of_row_translation Gᶜ H hh
    (fun i j d => by rw [← (zu z₀)]; exact (spin_orth (zs := zs)) h i j d)
    (fun i j a b e => by
      rw [← (zu z₀)]
      exact four_via_spin (zu z₀) ((spin_sym (zs := zs)) h) h.2.1 ((spin_tri (zs := zs)) h) i j a b e)
    a b (Ne.symm ne) ((all_translation z₀) h ((frame_build z₀) h hc hp) ha m (Ne.symm ne))
  obtain ⟨f,hf⟩ := r
  exact motion_flip ⟨f,a,hf a⟩

/-- A clique of size eight in the negative branch suffices.
The exterior trace restriction follows from the second and third moments. -/
theorem no_rigid_256_negative_eight (G : SimpleGraph (Fin 256))
    (d : ((∀ x, ((Finset.univ : Finset (Fin _)).val.countP (G.Adj x) : ℤ) = 119) ∧
  ∀ x y, x ≠ y →
    ((Finset.univ : Finset (Fin _)).val.countP (fun i => G.Adj x i ∧ G.Adj y i) : ℤ) =
    if G.Adj x y then 54 else 56)) (st : Stable3WL G)
    (C : Finset (Fin 256)) (hc : C.card = 8)
    (hp : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → G.Adj x y) :
    ∃ f : G ≃g G, ∃ v, f v ≠ v := by
  let zs : Finset (Fin 256) → (Fin 256 → ℤ) → ℤ := fun C f => ((List.finRange 256).map fun i => if i ∈ C then f i else 0).sum
  have z₀ : zs = fun C f => ((List.finRange 256).map fun i => if i ∈ C then f i else 0).sum := rfl
  let H := fun x i => if Gᶜ.Adj x i then (-1:ℤ) else 1
  have hh (x i : Fin 256) : H x i = @ite ℤ (Gᶜ.Adj x i) (Classical.propDecidable _) (-1) 1 := by
    by_cases e : Gᶜ.Adj x i <;> simp only [H,e,if_true,if_false]
  have h := (negative_signs z₀) hh d rfl st
  apply (negative_motion z₀) h hh C hc
  intro x hx y hy
  have w : ¬ Gᶜ.Adj x y := fun e => (G.compl_adj _ _ |>.mp e).2 (hp _ hx _ hy e.1)
  rw [hh,if_neg w]

end NegativeEight

section GridOrDense

open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)} {k l m : ℤ}

lemma twin_motion {x y : Fin n} (ne : x ≠ y)
    (t : ∀ z, z ≠ x → z ≠ y → (G.Adj x z ↔ G.Adj y z)) : (∃ f : G ≃g G, ∃ v, f v ≠ v) := by
  let f := fun z => if z=x then y else if z=y then x else z
  have fx : f x = y := by simp [f]
  have fy : f y = x := by simp [f,Ne.symm ne]
  have id (i : Fin n) (u : i ≠ x) (v : i ≠ y) : f i = i := by simp [f,u,v]
  have inv (i : Fin n) : f (f i) = i := by
    by_cases a : i=x
    · rw [a,fx,fy]
    by_cases b : i=y
    · rw [b,fy,fx]
    rw [id i a b,id i a b]
  have e (i j : Fin n) : G.Adj (f i) (f j) ↔ G.Adj i j := by
    by_cases a : i=x <;> by_cases b : i=y <;> by_cases c : j=x <;> by_cases d : j=y
    all_goals first
      | solve | subst i; subst j; simp [fx,fy,G.adj_comm x y]
      | solve | subst i; simp [fx,fy,id j c d,t j c d]
      | solve | subst j; simp [fx,fy,id i a b,G.adj_comm i,t i a b]
      | solve | rw [id i a b,id j c d]
  exact ⟨RelIso.mk ⟨f,f,inv,inv⟩ (fun {i j} => e i j),x,
    show f x ≠ x by rw [fx]; exact Ne.symm ne⟩

lemma basic_uniform (st : Stable3WL G) (u : Fin n) :
    ∀ x, (Finset.univ : Finset (Fin n)).val.countP (G.Adj x) =
      (Finset.univ : Finset (Fin n)).val.countP (G.Adj u) := by
  intro x
  have e : initialColor G (fun _ => x) = initialColor G (fun _ => u) := by
    funext i j
    simp [initialColor]
  have h := (stable_iff_counts G).mp st _ _ e 0 0 0
  simpa only [and_self] using h

lemma common_uniform (st : Stable3WL G) {x y a b : Fin n}
    (xy : x ≠ y) (ab : a ≠ b) (h : G.Adj x y ↔ G.Adj a b) :
    (Finset.univ : Finset (Fin n)).val.countP (fun i => G.Adj x i ∧ G.Adj y i) =
      (Finset.univ : Finset (Fin n)).val.countP (fun i => G.Adj a i ∧ G.Adj b i) := by
  let p := fun (v w : Fin n) (i : Fin 3) => if i=0 then v else w
  have e : initialColor G (p x y) = initialColor G (p a b) := by
    funext i j
    have r := (G.adj_comm y x).trans (h.trans (G.adj_comm a b))
    by_cases d : i=0 <;> by_cases f : j=0 <;>
      simp [initialColor,p,d,f,xy,ab,Ne.symm xy,Ne.symm ab,h,r]
  have m := (stable_iff_counts G).mp st _ _ e 0 1 1
  have r : (1 : Fin 3) ≠ 0 := by decide
  simpa only [p,if_pos rfl,if_neg r,and_self] using m

lemma motion_or_data (hn : n = 256) (st : Stable3WL G) :
    (∃ f : G ≃g G, ∃ v, f v ≠ v) ∨ (∃ k l m : ℤ, ((∀ x, ((Finset.univ : Finset (Fin _)).val.countP (G.Adj x) : ℤ) = k) ∧
  ∀ x y, x ≠ y →
    ((Finset.univ : Finset (Fin _)).val.countP (fun i => G.Adj x i ∧ G.Adj y i) : ℤ) =
    if G.Adj x y then l else m)) := by
  let u : Fin n := ⟨0,by omega⟩
  let v : Fin n := ⟨1,by omega⟩
  have uv : u ≠ v := by intro e; have := congrArg Fin.val e; simp [u,v] at this
  by_cases e : ∃ x y, G.Adj x y
  · by_cases a : ∃ x y, x ≠ y ∧ ¬G.Adj x y
    · obtain ⟨x,y,xy⟩ := e
      obtain ⟨i,j,ij,r⟩ := a
      let S := (Finset.univ : Finset (Fin n)).val
      right
      refine ⟨(S.countP (G.Adj u) : ℤ), (S.countP (fun z => G.Adj x z ∧ G.Adj y z) : ℤ),
        (S.countP (fun z => G.Adj i z ∧ G.Adj j z) : ℤ),
        fun z => congrArg (fun t : ℕ => (t:ℤ)) (basic_uniform st u z), ?_⟩
      intro w z wz
      split
      · exact congrArg (fun t : ℕ => (t:ℤ)) (common_uniform st wz xy.ne (iff_of_true ‹_› xy))
      · exact congrArg (fun t : ℕ => (t:ℤ)) (common_uniform st wz ij (iff_of_false ‹_› r))
    · left
      apply twin_motion uv
      intro i x y
      exact iff_of_true (Classical.byContradiction fun g => a ⟨u,i,Ne.symm x,g⟩)
        (Classical.byContradiction fun g => a ⟨v,i,Ne.symm y,g⟩)
  · left
    exact twin_motion uv fun i _ _ =>
      iff_of_false (fun f => e ⟨u,i,f⟩) (fun f => e ⟨v,i,f⟩)

lemma motion_pair_types (hn : n = 256) (rig : ¬(∃ f : G ≃g G, ∃ v, f v ≠ v)) :
    (∃ x y, G.Adj x y) ∧ (∃ x y, x ≠ y ∧ ¬G.Adj x y) := by
  let u : Fin n := ⟨0,by omega⟩
  let v : Fin n := ⟨1,by omega⟩
  have uv : u ≠ v := by intro e; have := congrArg Fin.val e; simp [u,v] at this
  constructor
  · by_contra h
    exact rig (twin_motion uv fun i _ _ =>
      iff_of_false (fun f => h ⟨u,i,f⟩) (fun f => h ⟨v,i,f⟩))
  · by_contra h
    exact rig (twin_motion uv fun i x y =>
      iff_of_true (Classical.byContradiction fun g => h ⟨u,i,Ne.symm x,g⟩)
        (Classical.byContradiction fun g => h ⟨v,i,Ne.symm y,g⟩))

end GridOrDense

section SignChoices

open scoped Classical

variable {n : ℕ} {zs : Finset (Fin n) → (Fin n → ℤ) → ℤ}
  (z₀ : zs = fun C f => ((List.finRange n).map fun i => if i ∈ C then f i else 0).sum)

variable {G : SimpleGraph (Fin n)} {k l : ℤ}

include z₀ in
lemma dense_four_points (hn : n = 256) (st : Stable3WL G) (rig : ¬(∃ f : G ≃g G, ∃ v, f v ≠ v))
    (d : ((∀ x, ((Finset.univ : Finset (Fin _)).val.countP (G.Adj x) : ℤ) = k) ∧
  ∀ x y, x ≠ y →
    ((Finset.univ : Finset (Fin _)).val.countP (fun i => G.Adj x i ∧ G.Adj y i) : ℤ) =
    if G.Adj x y then l else 56)) (v : (k=120 ∧ l=56) ∨ (k=119 ∧ l=54)) :
    ∃ C : Finset (Fin n), C.card=4 ∧ ∀ i ∈ C, ∀ j ∈ C, i ≠ j → G.Adj i j := by
  obtain ⟨x,y,xy⟩ := (motion_pair_types hn rig).1
  let A := fun a b => if G.Adj a b then (1:ℤ) else 0
  have ha (a b : Fin n) : A a b = if G.Adj a b then 1 else 0 := rfl
  have e : A x y = 1 := by simp [A,xy]
  have a := (point_gram z₀) ha d x y
  rw [if_neg (Ne.symm xy.ne),e] at a
  have m : zs Finset.univ (fun i => A x i * A y i) = l := by omega
  obtain ⟨q,b,c,t,u⟩ := (parameter_pair z₀) ha d st xy.ne m (by omega)
  have r : q ≠ 0 := by
    have g := t.2.2.1
    rw [e] at g
    intro f
    rcases v with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rw [f] at g <;> omega
  obtain ⟨z,_,nz⟩ := zany z₀ (C := Finset.univ) (fun i => A x i * A y i) (by omega)
  have g (a b : Fin n) (nz : A a b ≠ 0) : G.Adj a b :=
    Classical.byContradiction fun w => nz (by simp [A,w])
  have xz := g x z (fun e => nz (by rw [e,Int.zero_mul]))
  have yz := g y z (fun e => nz (by rw [e,Int.mul_zero]))
  have w := u z (Ne.symm xz.ne) (Ne.symm yz.ne)
  rw [show A x z=1 by simp [A,xz],show A y z=1 by simp [A,yz],if_pos rfl,if_pos rfl] at w
  obtain ⟨j,_,h⟩ := zany z₀ (C := Finset.univ) (fun i => A z i * (A x i * A y i)) (by rw [w]; exact r)
  have xj := g x j (fun z' => h (by simp [z']))
  have yj := g y j (fun z' => h (by simp [z']))
  have zj := g z j (fun z' => h (by simp [z']))
  refine ⟨{x,y,z,j},Finset.card_eq_four.mpr
    ⟨x,y,z,j,xy.ne,xz.ne,xj.ne,yz.ne,yj.ne,zj.ne,rfl⟩,?_⟩
  intro i hi a ha t
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi ha
  have yx := xy.symm
  have zx := xz.symm
  have zy := yz.symm
  have jx := xj.symm
  have jy := yj.symm
  have jz := zj.symm
  grind only

include z₀ in
lemma choose_sign_matrix (hn : n = 256) (st : Stable3WL G)
    (d : ((∀ x, ((Finset.univ : Finset (Fin _)).val.countP (G.Adj x) : ℤ) = k) ∧
  ∀ x y, x ≠ y →
    ((Finset.univ : Finset (Fin _)).val.countP (fun i => G.Adj x i ∧ G.Adj y i) : ℤ) =
    if G.Adj x y then l else 56)) (v : (k=120 ∧ l=56) ∨ (k=119 ∧ l=54)) :
    ∃ (p : ℤ) (H : Fin n → Fin n → ℤ), p*p=1 ∧ (n = 256 ∧ (16*p) ≠ 0 ∧ (∀ i, H i i = 1) ∧ (∀ i j, H i j = H j i) ∧
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧
  (∀ i j, i ≠ j → zs Finset.univ (fun x => H i x * H j x) = 0) ∧
  (∀ i j k, zs Finset.univ (fun x => H i x * (H j x * H k x)) =
      (16*p) * H i j * H i k * H j k)) ∧
      (∀ i j, i ≠ j → H i j = p * (1 - 2*(if G.Adj i j then 1 else 0))) ∧
      ((p=1 ∧ k=120 ∧ l=56) ∨ (p= -1 ∧ k=119 ∧ l=54)) := by
  rcases v with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · let A := fun i j => if G.Adj i j then (1:ℤ) else 0
    let H := fun i j => if G.Adj i j then (-1:ℤ) else 1
    have ha (i j : Fin n) : A i j = if G.Adj i j then 1 else 0 := rfl
    have hh (i j : Fin n) : H i j = if G.Adj i j then -1 else 1 := rfl
    have gram (i j : Fin n) : zs Finset.univ (fun x => A i x * A j x) =
        64 * (if j=i then 1 else 0) + 56 := by
      rw [(point_gram z₀) ha d]; grind only
    obtain ⟨_,o,t⟩ := dense_signs (zu z₀) ha hh hn ((row_data z₀) ha d) gram st
    refine ⟨1,H,by decide,⟨hn,by decide,by intro i; simp [H],sign_sym hh,
      ?_,o,t⟩,?_,.inl ⟨rfl,rfl,rfl⟩⟩
    · intro i j; by_cases a : G.Adj i j <;> simp [H,a]
    · intro i j _; by_cases a : G.Adj i j <;> simp [H,a]
  · let H := fun i j => @ite ℤ (Gᶜ.Adj i j) (Classical.propDecidable _) (-1) 1
    have hh (i j : Fin n) : H i j = @ite ℤ (Gᶜ.Adj i j) (Classical.propDecidable _) (-1) 1 := rfl
    refine ⟨-1,H,by decide,?_,?_,.inr ⟨rfl,rfl,rfl⟩⟩
    · rw [show 16*(-1 : ℤ) = -16 by decide]
      exact (negative_signs z₀) hh d hn st
    intro i j ne
    by_cases a : G.Adj i j <;> simp [H,SimpleGraph.compl_adj,ne,a]

lemma dense_large_motion (hn : n = 256) (st : Stable3WL G)
    (d : ((∀ x, ((Finset.univ : Finset (Fin _)).val.countP (G.Adj x) : ℤ) = k) ∧
  ∀ x y, x ≠ y →
    ((Finset.univ : Finset (Fin _)).val.countP (fun i => G.Adj x i ∧ G.Adj y i) : ℤ) =
    if G.Adj x y then l else 56))
    (C : Finset (Fin n)) (cl : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → G.Adj i j)
    (v : (k=120 ∧ l=56 ∧ 16 ≤ C.card) ∨ (k=119 ∧ l=54 ∧ 8 ≤ C.card)) :
    (∃ f : G ≃g G, ∃ v, f v ≠ v) := by
  subst n
  rcases v with ⟨rfl,rfl,h⟩ | ⟨rfl,rfl,h⟩
  · obtain ⟨A,s,a⟩ := Finset.exists_subset_card_eq h
    apply no_rigid_256_clique G _ _ st A a (fun _ i _ j => cl _ (s i) _ (s j))
    · intro x
      have := d.1 x
      omega
    intro x y e
    have u := d.2 x y e
    split at u <;> omega
  · obtain ⟨A,s,a⟩ := Finset.exists_subset_card_eq h
    exact no_rigid_256_negative_eight G d st A a (fun _ i _ j => cl _ (s i) _ (s j))

end SignChoices

section MarkedMoments

variable {n : ℕ} {zs : Finset (Fin n) → (Fin n → ℤ) → ℤ}
  (z₀ : zs = fun C f => ((List.finRange n).map fun i => if i ∈ C then f i else 0).sum)

variable {H : Fin n → Fin n → ℤ} {s p : ℤ} {C : Finset (Fin n)}

include z₀ in
lemma zdelta_on {i : Fin n} (hi : i ∈ C) (f : Fin n → ℤ) :
    zs C (fun j => (if j=i then 1 else 0)*f j) = f i := by
  rw [← (zcut z₀)]
  have e (j : Fin n) : (if j ∈ C then 1 else 0) * ((if j=i then 1 else 0)*f j) =
      (if j=i then 1 else 0)*f j := by
    by_cases v : j=i
    · subst j; simp [hi]
    simp [v]
  simp only [e,total_single (zu z₀)]

lemma diagonal_tri (h : (n = 256 ∧ s ≠ 0 ∧ (∀ i, H i i = 1) ∧ (∀ i j, H i j = H j i) ∧
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧
  (∀ i j, i ≠ j → zs Finset.univ (fun x => H i x * H j x) = 0) ∧
  (∀ i j k, zs Finset.univ (fun x => H i x * (H j x * H k x)) =
      s * H i j * H i k * H j k))) (p2 : p*p = 1)
    (hc : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → H i j = -p)
    {i j k : Fin n} (hi : i ∈ C) (hj : j ∈ C) (hk : k ∈ C) :
    H i j * H i k * H j k =
      -p + (1+p)*((if j=i then 1 else 0)+(if k=i then 1 else 0)+
        (if k=j then 1 else 0)-2*((if j=i then 1 else 0)*(if k=i then 1 else 0))) := by
  by_cases a : j=i
  · subst j
    rw [(spin_diag (zs := zs)) h,if_pos rfl]
    have := (spin_sq (zs := zs)) h i k
    grind only
  rw [if_neg a]
  by_cases b : k=i
  · subst k
    rw [(spin_diag (zs := zs)) h,if_pos rfl,if_neg (Ne.symm a),(spin_sym (zs := zs)) h j i]
    have := (spin_sq (zs := zs)) h i j
    grind only
  rw [if_neg b]
  by_cases d : k=j
  · subst k
    rw [(spin_diag (zs := zs)) h,if_pos rfl,(spin_sq (zs := zs)) h]
    grind only
  rw [if_neg d,hc i hi j hj (Ne.symm a),hc i hi k hk (Ne.symm b),hc j hj k hk (Ne.symm d)]
  grind only

include z₀ in
lemma tri_weight (h : (n = 256 ∧ s ≠ 0 ∧ (∀ i, H i i = 1) ∧ (∀ i j, H i j = H j i) ∧
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧
  (∀ i j, i ≠ j → zs Finset.univ (fun x => H i x * H j x) = 0) ∧
  (∀ i j k, zs Finset.univ (fun x => H i x * (H j x * H k x)) =
      s * H i j * H i k * H j k))) (p2 : p*p = 1)
    (hc : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → H i j = -p)
    (f g t : Fin n → ℤ) :
    zs Finset.univ (fun y =>
      zs C (fun i => f i*H y i) * (zs C (fun j => g j*H y j) * zs C (fun k => t k*H y k))) =
      s * (-p*(zs C f * zs C g * zs C t) + (1+p) *
        (zs C (fun i => f i*g i) * zs C t + zs C (fun i => f i*t i) * zs C g +
        zs C f * zs C (fun i => g i*t i) - 2*zs C (fun i => f i * g i * t i))) := by
  have a (i j k : Fin n) :
      zs Finset.univ (fun y => f i * H y i * (g j * H y j * (t k * H y k))) =
        s * (f i * g j * (H i j * H i k * H j k * t k)) := by
    rw [show s * (f i * g j * (H i j * H i k * H j k * t k)) =
        (f i * g j * t k) * (s * H i j * H i k * H j k) by grind only,
      ← (spin_tri (zs := zs)) h i j k,← (zl z₀)]
    apply (zext z₀)
    intro y _
    rw [(spin_sym (zs := zs)) h y i,(spin_sym (zs := zs)) h y j,(spin_sym (zs := zs)) h y k]
    grind only
  have b (i : Fin n) (hi : i ∈ C) (j : Fin n) (hj : j ∈ C) :
      zs C (fun k => s * (f i * g j * (H i j * H i k * H j k * t k))) =
        s * (f i * g j * (-p * zs C t + (1+p)*(
          (if j=i then 1 else 0) * zs C t + t i + t j -
          2*((if j=i then 1 else 0)*t i)))) := by
    have w (k : Fin n) (hk : k ∈ C) : H i j * H i k * H j k * t k =
        -p * t k + (1+p)*((if j=i then 1 else 0)*t k + (if k=i then 1 else 0)*t k +
        (if k=j then 1 else 0)*t k - 2*((if j=i then 1 else 0)*((if k=i then 1 else 0)*t k))) := by
      rw [(diagonal_tri (zs := zs)) h p2 hc hi hj hk]
      grind only
    rw [(zl z₀),(zl z₀),(zext z₀) w]
    simp only [(zadd z₀),(zsub z₀),(zl z₀),(zdelta_on z₀) hi,(zdelta_on z₀) hj]
  have c (i : Fin n) (hi : i ∈ C) :
      zs C (fun j => zs Finset.univ (fun y => zs C (fun k =>
        f i * H y i * (g j * H y j * (t k * H y k))))) =
        s * (-p * ((f i * zs C g) * zs C t) + (1+p) *
        (f i*g i * zs C t + f i*t i * zs C g + f i * zs C (fun j => g j*t j) -
          2*(f i * g i * t i))) := by
    have w (j : Fin n) (hj : j ∈ C) :
        zs Finset.univ (fun y => zs C (fun k =>
          f i * H y i * (g j * H y j * (t k * H y k)))) =
        s * (-p * ((f i * g j) * zs C t) + (1+p) *
        (f i*((if j=i then 1 else 0)*g j) * zs C t + f i*t i * g j +
          f i * (g j*t j) - 2*(f i * ((if j=i then 1 else 0)*g j) * t i))) := by
      rw [(zswap z₀)]
      simp only [a]
      rw [b i hi j hj]
      grind only
    rw [(zext z₀) w]
    simp only [(zadd z₀),(zsub z₀),(zl z₀),(zr z₀),(zdelta_on z₀) hi]
  have w (i : Fin n) (hi : i ∈ C) :
      zs Finset.univ (fun y => zs C (fun j => zs C (fun k =>
        f i * H y i * (g j * H y j * (t k * H y k))))) =
        s * (-p * ((f i * zs C g) * zs C t) + (1+p) *
        (f i*g i * zs C t + f i*t i * zs C g + f i * zs C (fun j => g j*t j) -
          2*(f i * g i * t i))) := by
    rw [(zswap z₀)]
    exact c i hi
  have exp (y : Fin n) :
      zs C (fun i => f i*H y i) * (zs C (fun j => g j*H y j) * zs C (fun k => t k*H y k)) =
      zs C (fun i => zs C (fun j => zs C (fun k =>
        f i * H y i * (g j * H y j * (t k * H y k))))) := by
    simp only [(zl z₀),(zr z₀)]
  simp only [exp]
  rw [(zswap z₀),(zext z₀) w]
  simp only [(zadd z₀),(zsub z₀),(zl z₀),(zr z₀)]

include z₀ in
lemma pair_weight (h : (n = 256 ∧ s ≠ 0 ∧ (∀ i, H i i = 1) ∧ (∀ i j, H i j = H j i) ∧
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧
  (∀ i j, i ≠ j → zs Finset.univ (fun x => H i x * H j x) = 0) ∧
  (∀ i j k, zs Finset.univ (fun x => H i x * (H j x * H k x)) =
      s * H i j * H i k * H j k)))
    (hc : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → H i j = -p)
    (x : Fin n) (f g : Fin n → ℤ) :
    zs Finset.univ (fun y => H x y *
      (zs C (fun i => f i*H y i) * zs C (fun j => g j*H y j))) =
      s * (-p*(zs C (fun i => f i * H x i) * zs C (fun j => g j * H x j)) +
        (1+p)*zs C (fun i => f i * g i)) := by
  have a (i : Fin n) (hi : i ∈ C) (j : Fin n) (hj : j ∈ C) :
      zs Finset.univ (fun y => H x y * (f i * H y i * (g j * H y j))) =
      s * (-p*(f i * H x i * (g j * H x j)) +
        (1+p)*(f i * ((if j=i then 1 else 0)*g j))) := by
    have e : zs Finset.univ (fun y => H x y * (f i * H y i * (g j * H y j))) =
        (f i*g j) * (s * H x i * H x j * H i j) := by
      rw [← (spin_tri (zs := zs)) h,← (zl z₀)]
      apply (zext z₀)
      intro y _
      rw [(spin_sym (zs := zs)) h y i,(spin_sym (zs := zs)) h y j]
      grind only
    rw [e]
    by_cases ne : j=i
    · subst j
      rw [if_pos rfl,(spin_diag (zs := zs)) h]
      have := (spin_sq (zs := zs)) h x i
      grind only
    rw [hc i hi j hj (Ne.symm ne),if_neg ne]
    grind only
  have b (y : Fin n) : H x y *
      (zs C (fun i => f i*H y i) * zs C (fun j => g j*H y j)) =
        zs C (fun i => zs C (fun j => H x y * (f i * H y i * (g j * H y j)))) := by
    simp only [(zl z₀),(zr z₀)]
  have w (i : Fin n) (hi : i ∈ C) :
      zs Finset.univ (fun y => zs C (fun j => H x y * (f i * H y i * (g j * H y j)))) =
      s * (-p*(f i * H x i * zs C (fun j => g j * H x j)) + (1+p)*(f i*g i)) := by
    rw [(zswap z₀),(zext z₀) (a i hi)]
    simp only [(zadd z₀),(zl z₀),(zdelta_on z₀) hi]
  simp only [b]
  rw [(zswap z₀),(zext z₀) w]
  simp only [(zadd z₀),(zl z₀),(zr z₀)]

include z₀ in
lemma mark_first (h : (n = 256 ∧ s ≠ 0 ∧ (∀ i, H i i = 1) ∧ (∀ i j, H i j = H j i) ∧
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧
  (∀ i j, i ≠ j → zs Finset.univ (fun x => H i x * H j x) = 0) ∧
  (∀ i j k, zs Finset.univ (fun x => H i x * (H j x * H k x)) =
      s * H i j * H i k * H j k))) {x : Fin n} (hx : x ∉ C) (f : Fin n → ℤ) :
    zs Finset.univ (fun y => H x y * zs C (fun i => f i * H y i)) = 0 := by
  have e (y : Fin n) : H x y * zs C (fun i => f i * H y i) =
      zs C (fun i => f i * (H x y * H i y)) := by
    rw [← (zl z₀)]
    apply (zext z₀)
    intro i _
    rw [(spin_sym (zs := zs)) h y i]
    grind only
  simp only [e]
  rw [(zswap z₀),(zval z₀) _ 0 ?_,Int.mul_zero]
  intro i hi
  rw [(zl z₀),(spin_orth (zs := zs)) h x i (fun v => hx (v.symm ▸ hi)),Int.mul_zero]

include z₀ in
lemma marked_four (h : (n = 256 ∧ s ≠ 0 ∧ (∀ i, H i i = 1) ∧ (∀ i j, H i j = H j i) ∧
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧
  (∀ i j, i ≠ j → zs Finset.univ (fun x => H i x * H j x) = 0) ∧
  (∀ i j k, zs Finset.univ (fun x => H i x * (H j x * H k x)) =
      s * H i j * H i k * H j k)))
    (hc : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → H i j = -p)
    {x : Fin n} (hx : x ∉ C)
    {i j k : Fin n} (hi : i ∈ C) (hj : j ∈ C) (hk : k ∈ C)
    (ne : (zs Finset.univ (fun u₀ => H x u₀ * H i u₀ * (H j u₀ * H k u₀))) ≠ 0) :
    H x i = -p ∧ H x j = -p ∧ H x k = -p := by
  have ij : i ≠ j := by
    intro u
    subst j
    apply ne
    refine Eq.trans ?_ ((spin_orth (zs := zs)) h x k (fun v => hx (v.symm ▸ hk)))
    apply (zext z₀)
    intro y _
    have := (spin_sq (zs := zs)) h i y
    grind only
  have ik : i ≠ k := by
    intro u
    subst k
    apply ne
    refine Eq.trans ?_ ((spin_orth (zs := zs)) h x j (fun v => hx (v.symm ▸ hj)))
    apply (zext z₀)
    intro y _
    have := (spin_sq (zs := zs)) h i y
    grind only
  have jk : j ≠ k := by
    intro u
    subst k
    apply ne
    simp only [(spin_sq (zs := zs)) h,Int.mul_one,(spin_orth (zs := zs)) h x i (fun v => hx (v.symm ▸ hi))]
  obtain ⟨a,b,c⟩ := (spin_four z₀) h _ _ _ _ ne
  exact ⟨a.trans (hc j hj k hk jk),b.trans (hc i hi k hk ik),c.trans (hc i hi j hj ij)⟩

include z₀ in
lemma marked_cubic (h : (n = 256 ∧ s ≠ 0 ∧ (∀ i, H i i = 1) ∧ (∀ i j, H i j = H j i) ∧
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧
  (∀ i j, i ≠ j → zs Finset.univ (fun x => H i x * H j x) = 0) ∧
  (∀ i j k, zs Finset.univ (fun x => H i x * (H j x * H k x)) =
      s * H i j * H i k * H j k)))
    (hc : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → H i j = -p)
    {x : Fin n} (hx : x ∉ C) (f g u : Fin n → ℤ) (d : ℤ)
    (he : ∀ i ∈ C, ∀ j ∈ C, ∀ k ∈ C, H x i = -p → H x j = -p → H x k = -p →
      f i * g j * u k = d) :
    zs Finset.univ (fun y => H x y * (zs C (fun i => f i * H y i) *
      (zs C (fun j => g j * H y j) * zs C (fun k => u k * H y k)))) =
      d * zs Finset.univ (fun y => H x y * (zs C (H y))^3) := by
  have e (y : Fin n) : H x y * (zs C (fun i => f i * H y i) *
      (zs C (fun j => g j * H y j) * zs C (fun k => u k * H y k))) =
      zs C (fun i => zs C (fun j => zs C (fun k =>
        (f i * g j * u k) * (H x y * H i y * (H j y * H k y))))) := by
    have a (i j k : Fin n) :
        f i * g j * u k * (H x y * H i y * (H j y * H k y)) =
          H x y * (f i * H y i * (g j * H y j * (u k * H y k))) := by
      rw [(spin_sym (zs := zs)) h i y,(spin_sym (zs := zs)) h j y,(spin_sym (zs := zs)) h k y]; grind only
    simp only [a,(zl z₀),(zr z₀)]
  have w (y : Fin n) : d * (H x y * (zs C (H y))^3) =
      zs C (fun i => zs C (fun j => zs C (fun k =>
        d * (H x y * H i y * (H j y * H k y))))) := by
    simp only [(spin_sym (zs := zs)) h _ y,(zl z₀),(zr z₀)]
    grind only
  rw [← (zl z₀)]
  simp only [e,w]
  rw [(zswap z₀),(zswap z₀) Finset.univ]
  apply (zext z₀)
  intro i hi
  rw [(zswap z₀),(zswap z₀) Finset.univ]
  apply (zext z₀)
  intro j hj
  rw [(zswap z₀),(zswap z₀) Finset.univ]
  apply (zext z₀)
  intro k hk
  rw [(zl z₀),(zl z₀)]
  by_cases z : (zs Finset.univ (fun u₀ => H x u₀ * H i u₀ * (H j u₀ * H k u₀))) = 0
  · rw [z,Int.mul_zero,Int.mul_zero]
  obtain ⟨a,b,c⟩ := (marked_four z₀) h hc hx hi hj hk z
  rw [he i hi j hj k hk a b c]

end MarkedMoments

section PowersOfTraces

variable {n : ℕ} {zs : Finset (Fin n) → (Fin n → ℤ) → ℤ}
  (z₀ : zs = fun C f => ((List.finRange n).map fun i => if i ∈ C then f i else 0).sum)

variable {H : Fin n → Fin n → ℤ} {s p r w : ℤ} {C : Finset (Fin n)}
    {x : Fin n} {L Q : Fin n → ℤ}

include z₀ in
lemma plain_powers (h : (n = 256 ∧ s ≠ 0 ∧ (∀ i, H i i = 1) ∧ (∀ i j, H i j = H j i) ∧
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧
  (∀ i j, i ≠ j → zs Finset.univ (fun x => H i x * H j x) = 0) ∧
  (∀ i j k, zs Finset.univ (fun x => H i x * (H j x * H k x)) =
      s * H i j * H i k * H j k))) (p2 : p*p=1)
    (hc : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → H i j = -p)
    (cr : (C.card : ℤ) = r) (cx : zs C (H x) = w)
    (el : ∀ y, L y = zs C (H y))
    (eq : ∀ y, Q y = zs C (fun i => H x i * H y i)) :
    zs Finset.univ L = s*r ∧ zs Finset.univ Q = s*w ∧
    zs Finset.univ (fun y => L y * L y) = 256*r ∧
    zs Finset.univ (fun y => L y * Q y) = 256*w ∧
    zs Finset.univ (fun y => Q y * Q y) = 256*r ∧
    zs Finset.univ (fun y => L y * (L y * L y)) =
      s * (-p*(r*r*r)+(1+p)*(r*r+r*r+r*r-2*r)) ∧
    zs Finset.univ (fun y => L y * (L y * Q y)) =
      s * (-p*(r*r*w)+(1+p)*(r*w+w*r+r*w-2*w)) ∧
    zs Finset.univ (fun y => L y * (Q y * Q y)) =
      s * (-p*(r*w*w)+(1+p)*(w*w+w*w+r*r-2*r)) ∧
    zs Finset.univ (fun y => Q y * (Q y * Q y)) =
      s * (-p*(w*w*w)+(1+p)*(r*w+r*w+w*r-2*w)) := by
  let o := fun _ : Fin n => (1:ℤ)
  have a := (spin_linear z₀) h C o
  have b := (spin_linear z₀) h C (H x)
  have c := (spin_pair z₀) h C C o o
  have d := (spin_pair z₀) h C C o (H x)
  have e := (spin_pair z₀) h C C (H x) (H x)
  have f := (tri_weight z₀) h p2 hc o o o
  have g := (tri_weight z₀) h p2 hc o o (H x)
  have i := (tri_weight z₀) h p2 hc o (H x) (H x)
  have j := (tri_weight z₀) h p2 hc (H x) (H x) (H x)
  simp only [o,Int.one_mul,Int.mul_one,Finset.inter_self,(spin_sq (zs := zs)) h,cx,(zconst z₀),cr] at a b c d e f g i j
  rw [funext el,funext eq]
  exact ⟨a.trans (Int.mul_comm _ _),b.trans (Int.mul_comm _ _),c,d,e,f,g,i,j⟩

include z₀ in
lemma signed_powers (h : (n = 256 ∧ s ≠ 0 ∧ (∀ i, H i i = 1) ∧ (∀ i j, H i j = H j i) ∧
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧
  (∀ i j, i ≠ j → zs Finset.univ (fun x => H i x * H j x) = 0) ∧
  (∀ i j k, zs Finset.univ (fun x => H i x * (H j x * H k x)) =
      s * H i j * H i k * H j k))) (p2 : p*p=1)
    (hc : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → H i j = -p)
    (cr : (C.card : ℤ) = r) (cx : zs C (H x) = w) (hx : x ∉ C)
    (el : ∀ y, L y = zs C (H y))
    (eq : ∀ y, Q y = zs C (fun i => H x i * H y i)) :
    zs Finset.univ (H x) = s ∧
    zs Finset.univ (fun y => H x y * L y) = 0 ∧
    zs Finset.univ (fun y => H x y * Q y) = 0 ∧
    zs Finset.univ (fun y => H x y * (L y * L y)) = s * (-p*(w*w)+(1+p)*r) ∧
    zs Finset.univ (fun y => H x y * (L y * Q y)) = s * (-p*(w*r)+(1+p)*w) ∧
    zs Finset.univ (fun y => H x y * (Q y * Q y)) = s * (-p*(r*r)+(1+p)*r) ∧
    zs Finset.univ (fun y => H x y * (L y * (L y * Q y)) + p * (H x y * L y^3)) = 0 ∧
    zs Finset.univ (fun y => H x y * (L y * (Q y * Q y)) - H x y * L y^3) = 0 ∧
    zs Finset.univ (fun y => H x y * (Q y * (Q y * Q y)) + p * (H x y * L y^3)) = 0 := by
  let o := fun _ : Fin n => (1:ℤ)
  have a := (mark_first z₀) h hx o
  have b := (mark_first z₀) h hx (H x)
  have c := (pair_weight z₀) h hc x o o
  have d := (pair_weight z₀) h hc x o (H x)
  have e := (pair_weight z₀) h hc x (H x) (H x)
  have f := (marked_cubic z₀) h hc hx o o (H x) (-p) (by
    intro i _ j _ k _ _ _ r
    simp [o,r])
  have g := (marked_cubic z₀) h hc hx o (H x) (H x) 1 (by
    intro i _ j _ k _ _ b c
    unfold o
    rw [b,c]
    grind only)
  have j := (marked_cubic z₀) h hc hx (H x) (H x) (H x) (-p) (by
    intro i _ j _ k _ a b c
    rw [a,b,c]
    grind only)
  simp only [o,Int.one_mul,Int.mul_one,(spin_sq (zs := zs)) h,cx,(zconst z₀),cr] at a b c d e f g j
  rw [funext el,funext eq]
  refine ⟨(spin_sum (zs := zs)) h x,a,b,c,d,e,?_,?_,?_⟩
  · rw [(zadd z₀),(zl z₀),f]; grind only
  · rw [(zsub z₀),g]; exact Int.sub_self _
  · rw [(zadd z₀),(zl z₀),j]; grind only

end PowersOfTraces

section ScoreIdentities

variable {n : ℕ} {zs : Finset (Fin n) → (Fin n → ℤ) → ℤ}
  (z₀ : zs = fun C f => ((List.finRange n).map fun i => if i ∈ C then f i else 0).sum)

variable {H : Fin n → Fin n → ℤ} {p : ℤ} {C : Finset (Fin n)}
    {x : Fin n} {E : ((ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) → ℤ → ℤ → ℤ → ℤ → ℤ} {M : ((ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) → ℤ → ℤ → ℤ → ℤ → ℤ}
    {P : ((ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) → ℤ → ℕ → ℕ → ℕ → ℕ → ℕ → ℤ} {B : ((ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) → ℤ → ℕ → ℕ → ℤ}

set_option maxHeartbeats 1500000 in
include z₀ in
lemma score_mass (h : (n = 256 ∧ (16*p) ≠ 0 ∧ (∀ i, H i i = 1) ∧ (∀ i j, H i j = H j i) ∧
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧
  (∀ i j, i ≠ j → zs Finset.univ (fun x => H i x * H j x) = 0) ∧
  (∀ i j k, zs Finset.univ (fun x => H i x * (H j x * H k x)) =
      (16*p) * H i j * H i k * H j k))) (p2 : p*p=1)
    (hc : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → H i j = -p)
    (hx : x ∉ C) (r w : ℤ) (cr : (C.card : ℤ) = r) (cx : zs C (H x) = w)
    (eE : E = fun (u : ((ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ))) (p w q a : ℤ) =>
      u.1.1 * (1) + u.1.2.1 * (w) + u.1.2.2.1 * (q) +
      u.1.2.2.2.1 * (w*w) + u.1.2.2.2.2 * (w*q) + u.2.1.1 * (q*q) +
      u.2.1.2.1 * (w*(w*w)) + u.2.1.2.2.1 * (w*(w*q)) + u.2.1.2.2.2.1 * (w*(q*q)) +
      u.2.1.2.2.2.2 * (q*(q*q)) + u.2.2.1.1 * (a) + u.2.2.1.2.1 * (a*w) +
      u.2.2.1.2.2.1 * (a*q) + u.2.2.1.2.2.2.1 * (a*(w*w)) + u.2.2.1.2.2.2.2.1 * (a*(w*q)) +
      u.2.2.1.2.2.2.2.2 * (a*(q*q)) + u.2.2.2.1 * (a*(w*(w*q)) + p*(a*w^3)) + u.2.2.2.2.1 * (a*(w*(q*q)) - a*w^3) +
      u.2.2.2.2.2 * (a*(q*(q*q)) + p*(a*w^3)))
    (eM : M = fun (u : ((ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ))) (p r w s : ℤ) =>
      u.1.1 * (256) + u.1.2.1 * (s*r) + u.1.2.2.1 * (s*w) +
      u.1.2.2.2.1 * (256*r) + u.1.2.2.2.2 * (256*w) + u.2.1.1 * (256*r) +
      u.2.1.2.1 * (s * (-p*(r*r*r)+(1+p)*(r*r+r*r+r*r-2*r))) + u.2.1.2.2.1 * (s * (-p*(r*r*w)+(1+p)*(r*w+w*r+r*w-2*w))) + u.2.1.2.2.2.1 * (s * (-p*(r*w*w)+(1+p)*(w*w+w*w+r*r-2*r))) +
      u.2.1.2.2.2.2 * (s * (-p*(w*w*w)+(1+p)*(r*w+r*w+w*r-2*w))) + u.2.2.1.1 * (s) + u.2.2.1.2.1 * (0) +
      u.2.2.1.2.2.1 * (0) + u.2.2.1.2.2.2.1 * (s * (-p*(w*w)+(1+p)*r)) + u.2.2.1.2.2.2.2.1 * (s * (-p*(w*r)+(1+p)*w)) +
      u.2.2.1.2.2.2.2.2 * (s * (-p*(r*r)+(1+p)*r)) + u.2.2.2.1 * (0) + u.2.2.2.2.1 * (0) +
      u.2.2.2.2.2 * (0))
    (u : ((ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ))) :
    zs Finset.univ (fun y => E u p (zs C (H y))
      (zs C (fun i => H x i * H y i)) (H x y)) = M u p r w (16*p) := by
  let W := fun y => zs C (H y)
  let Q := fun y => zs C (fun i => H x i * H y i)
  have el (y : Fin n) : W y = zs C (H y) := rfl
  have eq (y : Fin n) : Q y = zs C (fun i => H x i * H y i) := rfl
  obtain ⟨g1,g2,g3,g4,g5,g6,g7,g8,g9⟩ := (plain_powers z₀) h p2 hc cr cx el eq
  obtain ⟨g10,g11,g12,g13,g14,g15,g16,g17,g18⟩ := (signed_powers z₀) h p2 hc cr cx hx el eq
  change zs Finset.univ (fun y => E u p (W y) (Q y) (H x y)) = _
  rw [eE,eM]
  simp only [(zadd z₀),(zl z₀)] at g16 g18
  simp only [(zadd z₀),(zl z₀),(zconst z₀),(spin_n (zs := zs)) h,g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12,g13,g14,g15,g16,g17,g18]
  rfl

end ScoreIdentities

section OutsideTraces

open scoped Classical

variable {n : ℕ} {zs : Finset (Fin n) → (Fin n → ℤ) → ℤ}
  (z₀ : zs = fun C f => ((List.finRange n).map fun i => if i ∈ C then f i else 0).sum)

variable {r : ℕ} {G : SimpleGraph (Fin n)} {p : ℤ}
  {H : Fin n → Fin n → ℤ} {C O : Finset (Fin n)} {R : Fin n → Finset (Fin n)}
  {x y : Fin n}

include z₀ in
lemma zminus (A B : Finset (Fin n)) (h : B ⊆ A) (f : Fin n → ℤ) :
    zs (A \ B) f = zs A f - zs B f := by
  rw [← (zcut z₀),← (zcut z₀) A,← (zcut z₀) B,← (zsub z₀)]
  apply (zext z₀)
  intro i _
  have u : i ∈ B → i ∈ A := fun b => h b
  by_cases a : i ∈ A <;> by_cases b : i ∈ B <;> simp [a,b]
  grind

include z₀ in
lemma zremove (A : Finset (Fin n)) {i : Fin n} (hi : i ∈ A) (f : Fin n → ℤ) :
    zs (A.erase i) f = zs A f - f i := by
  rw [← (zdelta_on z₀) hi f,← (zsub z₀),← (zcut z₀),← (zcut z₀) A]
  apply (zext z₀)
  intro j _
  by_cases b : j=i
  · subst j; simp
  · simp [b]

include z₀ in
lemma zoutside (eo : ∀ i, i ∈ O ↔ i ∉ C) (hx : x ∉ C) (f : Fin n → ℤ) :
    zs (O.erase x) f = zs Finset.univ f - zs C f - f x := by
  rw [(zremove z₀) O ((eo _).mpr hx)]
  have e : O = Finset.univ \ C := by ext; simp [eo]
  rw [e,(zminus z₀) _ _ (Finset.subset_univ _)]

include z₀ in
lemma outside_wave (hg : ∀ i j, i ≠ j →
      H i j = p * (1 - 2*(if G.Adj i j then 1 else 0)))
    (hr : ∀ i j, j ∈ R i ↔ j ∈ C ∧ G.Adj i j)
    (rc : C.card = r) (hx : x ∉ C) :
    zs C (H x) = p*((r:ℤ)-2*(R x).card) := by
  have f : C.filter (G.Adj x) = R x := by ext i; simp [hr]
  have a (i : Fin n) (hi : i ∈ C) : H x i = p*(1-2*(if G.Adj x i then 1 else 0)) :=
    hg _ _ fun g => hx (g.symm ▸ hi)
  rw [(zext z₀) a,(zl z₀),(zsub z₀),(zconst z₀),(zl z₀),(zcard z₀),f,rc,Int.mul_one]

include z₀ in
lemma outside_pair (p2 : p*p=1) (hg : ∀ i j, i ≠ j →
      H i j = p * (1 - 2*(if G.Adj i j then 1 else 0)))
    (hr : ∀ i j, j ∈ R i ↔ j ∈ C ∧ G.Adj i j)
    (rc : C.card = r) (hx : x ∉ C) (hy : y ∉ C) :
    zs C (fun i => H x i * H y i) =
      (r:ℤ)-2*(R x).card-2*(R y).card+4*(R x ∩ R y).card := by
  have f (z : Fin n) : C.filter (G.Adj z) = R z := by ext i; simp [hr]
  have g : C.filter (fun i => G.Adj x i ∧ G.Adj y i) = R x ∩ R y := by
    ext i
    simp only [Finset.mem_inter,Finset.mem_filter,hr]
    grind
  have a (i : Fin n) (hi : i ∈ C) : H x i * H y i =
      1 - 2*(if G.Adj x i then 1 else 0) - 2*(if G.Adj y i then 1 else 0) +
        4*(if G.Adj x i ∧ G.Adj y i then 1 else 0) := by
    rw [hg x i (fun e => hx (e.symm ▸ hi)),hg y i (fun e => hy (e.symm ▸ hi))]
    by_cases u : G.Adj x i <;> by_cases v : G.Adj y i <;> simp [u,v] <;> grind only
  rw [(zext z₀) a]
  simp only [(zadd z₀),(zsub z₀),(zl z₀),(zconst z₀),(zcard z₀),f,g,rc,Int.mul_one]

include z₀ in
lemma inside_wave (h : (n = 256 ∧ (16*p) ≠ 0 ∧ (∀ i, H i i = 1) ∧ (∀ i j, H i j = H j i) ∧
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧
  (∀ i j, i ≠ j → zs Finset.univ (fun x => H i x * H j x) = 0) ∧
  (∀ i j k, zs Finset.univ (fun x => H i x * (H j x * H k x)) =
      (16*p) * H i j * H i k * H j k)))
    (hc : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → H i j = -p)
    (rc : C.card = r) (hy : y ∈ C) :
    zs C (H y) = 1-p*((r:ℤ)-1) := by
  have m := (zremove z₀) _ hy (H y)
  have f (i : Fin n) (hi : i ∈ C.erase y) : H y i = -p :=
    hc y hy i (Finset.mem_erase.mp hi).2 (Ne.symm (Finset.mem_erase.mp hi).1)
  rw [(zval z₀) _ _ f,Finset.card_erase_of_mem hy,(spin_diag (zs := zs)) h] at m
  have u := Finset.card_pos.mpr ⟨y,hy⟩
  rw [show ((C.card-1 : ℕ):ℤ) = (r:ℤ)-1 by omega] at m
  grind only

include z₀ in
lemma inside_pair (h : (n = 256 ∧ (16*p) ≠ 0 ∧ (∀ i, H i i = 1) ∧ (∀ i j, H i j = H j i) ∧
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧
  (∀ i j, i ≠ j → zs Finset.univ (fun x => H i x * H j x) = 0) ∧
  (∀ i j k, zs Finset.univ (fun x => H i x * (H j x * H k x)) =
      (16*p) * H i j * H i k * H j k)))
    (hc : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → H i j = -p)
    (hy : y ∈ C) (x : Fin n) :
    zs C (fun i => H x i * H y i) = (1+p)*H x y-p*zs C (H x) := by
  have f (i : Fin n) (hi : i ∈ C) : H x i * H y i =
      (1+p)*((if i=y then 1 else 0)*H x i) - p * H x i := by
    by_cases a : i=y
    · subst i; rw [(spin_diag (zs := zs)) h, if_pos rfl]; grind only
    rw [hc y hy i hi (Ne.symm a),if_neg a]; grind only
  rw [(zext z₀) f,(zsub z₀),(zl z₀),(zdelta_on z₀) hy,(zl z₀)]

include z₀ in
lemma sum_on_trace (hr : ∀ i j, j ∈ R i ↔ j ∈ C ∧ G.Adj i j)
    (x : Fin n) (f : Fin n → ℤ) (a b : ℤ)
    (hf : ∀ i ∈ C, f i = if G.Adj x i then a else b) :
    zs C f = (R x).card*a + ((C.card : ℤ)-(R x).card)*b := by
  have e (i : Fin n) (hi : i ∈ C) :
      f i = b + (a-b)*(if G.Adj x i then 1 else 0) := by
    rw [hf i hi]; split <;> omega
  have u : C.filter (G.Adj x) = R x := by ext i; simp [hr]
  rw [(zext z₀) e,(zadd z₀),(zconst z₀),(zl z₀),(zcard z₀),u]
  grind only

end OutsideTraces

section RowScores

open scoped Classical

variable {n : ℕ} {zs : Finset (Fin n) → (Fin n → ℤ) → ℤ}
  (z₀ : zs = fun C f => ((List.finRange n).map fun i => if i ∈ C then f i else 0).sum)

variable {r : ℕ} {G : SimpleGraph (Fin n)} {p : ℤ}
    {H : Fin n → Fin n → ℤ} {C O : Finset (Fin n)} {R : Fin n → Finset (Fin n)}
    {E : ((ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) → ℤ → ℤ → ℤ → ℤ → ℤ}
    {M : ((ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) → ℤ → ℤ → ℤ → ℤ → ℤ}
    {P : ((ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) → ℤ → ℕ → ℕ → ℕ → ℕ → ℕ → ℤ}
    {B : ((ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) → ℤ → ℕ → ℕ → ℤ}

set_option maxHeartbeats 1400000 in
include z₀ in
lemma score_exterior (h : (n = 256 ∧ (16*p) ≠ 0 ∧ (∀ i, H i i = 1) ∧ (∀ i j, H i j = H j i) ∧
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧
  (∀ i j, i ≠ j → zs Finset.univ (fun x => H i x * H j x) = 0) ∧
  (∀ i j k, zs Finset.univ (fun x => H i x * (H j x * H k x)) =
      (16*p) * H i j * H i k * H j k))) (p2 : p*p=1)
    (hg : ∀ i j, i ≠ j → H i j = p * (1 - 2*(if G.Adj i j then 1 else 0)))
    (cl : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → G.Adj i j)
    (hr : ∀ i j, j ∈ R i ↔ j ∈ C ∧ G.Adj i j)
    (rc : C.card = r) (eo : ∀ i, i ∈ O ↔ i ∉ C)
    (eE : E = fun (u : ((ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ))) (p w q a : ℤ) =>
      u.1.1 * (1) + u.1.2.1 * (w) + u.1.2.2.1 * (q) +
      u.1.2.2.2.1 * (w*w) + u.1.2.2.2.2 * (w*q) + u.2.1.1 * (q*q) +
      u.2.1.2.1 * (w*(w*w)) + u.2.1.2.2.1 * (w*(w*q)) + u.2.1.2.2.2.1 * (w*(q*q)) +
      u.2.1.2.2.2.2 * (q*(q*q)) + u.2.2.1.1 * (a) + u.2.2.1.2.1 * (a*w) +
      u.2.2.1.2.2.1 * (a*q) + u.2.2.1.2.2.2.1 * (a*(w*w)) + u.2.2.1.2.2.2.2.1 * (a*(w*q)) +
      u.2.2.1.2.2.2.2.2 * (a*(q*q)) + u.2.2.2.1 * (a*(w*(w*q)) + p*(a*w^3)) + u.2.2.2.2.1 * (a*(w*(q*q)) - a*w^3) +
      u.2.2.2.2.2 * (a*(q*(q*q)) + p*(a*w^3)))
    (eM : M = fun (u : ((ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ))) (p r w s : ℤ) =>
      u.1.1 * (256) + u.1.2.1 * (s*r) + u.1.2.2.1 * (s*w) +
      u.1.2.2.2.1 * (256*r) + u.1.2.2.2.2 * (256*w) + u.2.1.1 * (256*r) +
      u.2.1.2.1 * (s * (-p*(r*r*r)+(1+p)*(r*r+r*r+r*r-2*r))) + u.2.1.2.2.1 * (s * (-p*(r*r*w)+(1+p)*(r*w+w*r+r*w-2*w))) + u.2.1.2.2.2.1 * (s * (-p*(r*w*w)+(1+p)*(w*w+w*w+r*r-2*r))) +
      u.2.1.2.2.2.2 * (s * (-p*(w*w*w)+(1+p)*(r*w+r*w+w*r-2*w))) + u.2.2.1.1 * (s) + u.2.2.1.2.1 * (0) +
      u.2.2.1.2.2.1 * (0) + u.2.2.1.2.2.2.1 * (s * (-p*(w*w)+(1+p)*r)) + u.2.2.1.2.2.2.2.1 * (s * (-p*(w*r)+(1+p)*w)) +
      u.2.2.1.2.2.2.2.2 * (s * (-p*(r*r)+(1+p)*r)) + u.2.2.2.1 * (0) + u.2.2.2.2.1 * (0) +
      u.2.2.2.2.2 * (0))
    (eP : P = fun (u : ((ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ))) (p : ℤ) (r d e c a : ℕ) =>
      E u p (p*((r:ℤ)-2*e)) ((r:ℤ)-2*d-2*e+4*c) (p*(1-2*a)))
    (eB : B = fun (u : ((ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ))) (p : ℤ) (r d : ℕ) =>
      let w := p*((r:ℤ)-2*d)
      let b := 1-p*((r:ℤ)-1)
      M u p r w (16*p) -
        ((d:ℤ) * E u p b ((1+p)*(-p)-p*w) (-p) +
          ((r:ℤ)-d) * E u p b ((1+p)*p-p*w) p) - E u p w r 1)
    (x : Fin n) (hx : x ∈ O) (u : ((ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ))) :
    zs (O.erase x) (fun y =>
      P u p r (R x).card (R y).card (R x ∩ R y).card (if G.Adj x y then 1 else 0)) =
      B u p r (R x).card := by
  have c (i : Fin n) (hi : i ∈ C) (j : Fin n) (hj : j ∈ C) (ne : i ≠ j) :
      H i j = -p := by rw [hg i j ne,if_pos (cl i hi j hj ne)]; omega
  let w := p*((r:ℤ)-2*(R x).card)
  let b := 1-p*((r:ℤ)-1)
  let f := fun y => E u p (zs C (H y)) (zs C (fun i => H x i * H y i)) (H x y)
  have nx := (eo x).mp hx
  have wx : zs C (H x) = w := (outside_wave z₀) hg hr rc nx
  have mass : zs Finset.univ f = M u p r w (16*p) :=
    (score_mass z₀) h p2 c nx r w (by rw [rc]) wx eE eM u
  have center : f x = E u p w r 1 := by
    simp only [f,wx,(spin_sq (zs := zs)) h,(zconst z₀),rc,Int.mul_one,(spin_diag (zs := zs)) h]
  have inside : zs C f =
      ((R x).card:ℤ) * E u p b ((1+p)*(-p)-p*w) (-p) +
      ((r:ℤ)-(R x).card) * E u p b ((1+p)*p-p*w) p := by
    refine Eq.trans ((sum_on_trace z₀) hr x f (E u p b ((1+p)*(-p)-p*w) (-p))
      (E u p b ((1+p)*p-p*w) p) ?_) ?_
    · intro i hi
      have ne : x ≠ i := fun t => nx (t.symm ▸ hi)
      unfold f b
      rw [(inside_wave z₀) h c rc hi,(inside_pair z₀) h c hi,wx,hg x i ne]
      split
      · rw [show p*(1-2*(1:ℤ)) = -p by omega]
      · rw [show p*(1-2*(0:ℤ)) = p by omega]
    · rw [rc]
  refine Eq.trans (b := zs (O.erase x) f) ((zext z₀) ?_) ?_
  · intro y hy
    obtain ⟨yx,yo⟩ := Finset.mem_erase.mp hy
    have ny := (eo _).mp yo
    unfold f
    rw [(outside_wave z₀) hg hr rc ny,(outside_pair z₀) p2 hg hr rc nx ny,hg x y (Ne.symm yx),eP]
    split <;> rfl
  rw [(zoutside z₀) eo nx,mass,inside,center,eB]

end RowScores

section CliqueExchange

open scoped Classical

variable {n : ℕ} {zs : Finset (Fin n) → (Fin n → ℤ) → ℤ}
  (z₀ : zs = fun C f => ((List.finRange n).map fun i => if i ∈ C then f i else 0).sum)

variable {r : ℕ} {G : SimpleGraph (Fin n)} {C O : Finset (Fin n)}
  {R : Fin n → Finset (Fin n)}

lemma choose_min {V : Type} (P : V → Prop) (w : V → ℤ) (nn : ∀ x, 0 ≤ w x)
    (ex : ∃ x, P x) : ∃ x, P x ∧ ∀ y, P y → w x ≤ w y := by
  obtain ⟨x,hx⟩ := ex
  suffices h : ∀ k : ℕ, ∀ i, P i → w i < k → ∃ x, P x ∧ ∀ y, P y → w x ≤ w y by
    exact h ((w x).toNat+1) x hx (by omega)
  intro k
  induction k with
  | zero => intro i _; have := nn i; omega
  | succ k ih =>
    intro i hi a
    by_cases e : ∃ j, P j ∧ w j < w i
    · obtain ⟨j,hj,b⟩ := e
      exact ih j hj (by omega)
    · exact ⟨i,hi,fun y hy => Int.le_of_not_gt fun h => e ⟨y,hy,h⟩⟩

lemma maximal_clique (G : SimpleGraph (Fin n)) :
    ∃ C : Finset (Fin n), (∀ i ∈ C, ∀ j ∈ C, i ≠ j → G.Adj i j) ∧
    ∀ D : Finset (Fin n), (∀ i ∈ D, ∀ j ∈ D, i ≠ j → G.Adj i j) → D.card ≤ C.card := by
  let P := fun C : Finset (Fin n) => ∀ i ∈ C, ∀ j ∈ C, i ≠ j → G.Adj i j
  have e (A : Finset (Fin n)) : 0 ≤ (n:ℤ)-A.card := by
    have l := Finset.card_le_card (Finset.subset_univ A)
    rw [Finset.card_univ,Fintype.card_fin] at l
    omega
  obtain ⟨A,h,t⟩ := choose_min P _ e ⟨∅,by simp [P]⟩
  exact ⟨A,h,fun B b => by have := t B b; omega⟩

lemma size_one_less (cl : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → G.Adj i j)
    (hr : ∀ i j, j ∈ R i ↔ j ∈ C ∧ G.Adj i j)
    {y : Fin n} (hy : y ∈ C) : R y = C.erase y := by
  ext i
  rw [hr,Finset.mem_erase]
  exact ⟨fun t => ⟨Ne.symm t.2.ne,t.1⟩,fun t => ⟨t.2,cl _ hy _ t.2 (Ne.symm t.1)⟩⟩

lemma extend_clique (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (x : Fin n)
    (h : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → G.Adj i j)
    (a : ∀ i ∈ S, G.Adj x i) :
    ∀ i ∈ insert x S, ∀ j ∈ insert x S, i ≠ j → G.Adj i j := by
  intro i hi j hj ne
  rcases Finset.mem_insert.mp hi with rfl | m <;> rcases Finset.mem_insert.mp hj with rfl | t
  · contradiction
  · exact a _ t
  · exact (a _ m).symm
  · exact h _ m _ t ne

include z₀ in
lemma exchange_min (G : SimpleGraph (Fin n)) (F : ℕ → ℤ) (hf : ∀ d, 0 ≤ F d)
    (haveC : ∃ A : Finset (Fin n), A.card = r ∧
      ∀ i ∈ A, ∀ j ∈ A, i ≠ j → G.Adj i j) :
    ∃ C : Finset (Fin n), C.card = r ∧ (∀ i ∈ C, ∀ j ∈ C, i ≠ j → G.Adj i j) ∧
    ∀ D : Finset (Fin n), D.card = r → (∀ i ∈ D, ∀ j ∈ D, i ≠ j → G.Adj i j) →
      zs Finset.univ (fun i => F (C.filter (G.Adj i)).card) ≤
      zs Finset.univ (fun i => F (D.filter (G.Adj i)).card) := by
  let w := fun C : Finset (Fin n) => zs Finset.univ (fun i => F (C.filter (G.Adj i)).card)
  obtain ⟨A,⟨h,t⟩,u⟩ := choose_min _ w (fun _ => (zpos z₀) _ fun _ _ => hf _) haveC
  exact ⟨A,h,t,fun B b c => u B ⟨b,c⟩⟩

include z₀ in
lemma exchange_row (cl : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → G.Adj i j)
    (hr : ∀ i j, j ∈ R i ↔ j ∈ C ∧ G.Adj i j)
    (rc : C.card = r) (eo : ∀ i, i ∈ O ↔ i ∉ C)
    (F : ℕ → ℤ)
    (best : ∀ D : Finset (Fin n), D.card = r → (∀ i ∈ D, ∀ j ∈ D, i ≠ j → G.Adj i j) →
      zs Finset.univ (fun i => F (C.filter (G.Adj i)).card) ≤
      zs Finset.univ (fun i => F (D.filter (G.Adj i)).card))
    (x : Fin n) (hx : x ∈ O) (top : (R x).card+1 = r) :
    0 ≤ zs (O.erase x) (fun y => F ((R x ∩ R y).card + (if G.Adj x y then 1 else 0)) -
        F (R y).card) := by
  let D := insert x (R x)
  have sub (i : Fin n) (hi : i ∈ R x) : i ∈ C := ((hr _ _).mp hi).1
  have xc := (eo x).mp hx
  have nx : x ∉ R x := fun v => xc (sub x v)
  have card : D.card = r := by unfold D; rw [Finset.card_insert_of_notMem nx,top]
  have t := best D card (extend_clique G (R x) x
    (fun _ hi _ hj => cl _ (sub _ hi) _ (sub _ hj)) (fun _ hi => ((hr _ _).mp hi).2))
  have eq (y : Fin n) : C.filter (G.Adj y) = R y := by ext; simp [hr]
  have ed (y : Fin n) : (D.filter (G.Adj y)).card =
      (R x ∩ R y).card + (if G.Adj x y then 1 else 0) := by
    have eu : (R x).filter (G.Adj y) = R x ∩ R y := by
      ext i
      rw [Finset.mem_filter,Finset.mem_inter,hr y i]
      exact ⟨fun a => ⟨a.1,sub _ a.1,a.2⟩,fun a => ⟨a.1,a.2.2⟩⟩
    unfold D
    rw [Finset.filter_insert,eu]
    have n : x ∉ R x ∩ R y := fun a => nx (Finset.mem_inter.mp a).1
    by_cases a : G.Adj x y
    · rw [if_pos a.symm,if_pos a,Finset.card_insert_of_notMem n]
    · rw [if_neg (mt SimpleGraph.Adj.symm a),if_neg a,Nat.add_zero]
  let f := fun y => F ((R x ∩ R y).card + (if G.Adj x y then 1 else 0)) - F (R y).card
  have fc (y : Fin n) (hy : y ∈ C) : f y = 0 := by
    have same : R x ∩ R y = (R x).erase y := by
      ext i
      rw [size_one_less cl hr hy,Finset.mem_inter,Finset.mem_erase,Finset.mem_erase]
      exact ⟨fun a => ⟨a.2.1,a.1⟩,fun a => ⟨a.2,a.1,sub _ a.2⟩⟩
    have e : (R x ∩ R y).card + (if G.Adj x y then 1 else 0) = (R y).card := by
      rw [same,size_one_less cl hr hy,Finset.card_erase_of_mem hy]
      by_cases a : G.Adj x y
      · have m := (hr x y).mpr ⟨hy,a⟩
        have := Finset.card_pos.mpr ⟨y,m⟩
        rw [if_pos a,Finset.card_erase_of_mem m]
        omega
      · have m : y ∉ R x := fun v => a ((hr _ _).mp v).2
        rw [if_neg a,Finset.erase_eq_of_notMem m]
        omega
    unfold f
    rw [e]; omega
  have fx : f x = 0 := by simp [f]
  change 0 ≤ zs (O.erase x) f
  rw [(zoutside z₀) eo xc,(zval z₀) _ 0 fc,fx,Int.mul_zero,Int.sub_zero,Int.sub_zero]
  simp only [eq,ed] at t
  unfold f
  rw [(zsub z₀)]
  omega

end CliqueExchange

section CountScores

open scoped Classical

variable {n : ℕ} {zs : Finset (Fin n) → (Fin n → ℤ) → ℤ}
  (z₀ : zs = fun C f => ((List.finRange n).map fun i => if i ∈ C then f i else 0).sum)

variable {r : ℕ} {G : SimpleGraph (Fin n)} {C O : Finset (Fin n)}
    {R : Fin n → Finset (Fin n)}

lemma pair_limits (cl : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → G.Adj i j)
    (hr : ∀ i j, j ∈ R i ↔ j ∈ C ∧ G.Adj i j)
    (rc : C.card = r) (eo : ∀ i, i ∈ O ↔ i ∉ C)
    (mx : ∀ D : Finset (Fin n), (∀ i ∈ D, ∀ j ∈ D, i ≠ j → G.Adj i j) → D.card ≤ r) :
    (∀ x ∈ O, (R x).card < r) ∧
    (∀ x ∈ O, ∀ y ∈ O, x ≠ y →
      (R x ∩ R y).card ≤ (R x).card ∧ (R x ∩ R y).card ≤ (R y).card ∧
      (R x).card + (R y).card ≤ r+(R x ∩ R y).card ∧
      (R x ∩ R y).card + (if G.Adj x y then 1 else 0) < r) := by
  have sub (x : Fin n) : R x ⊆ C := fun i hi => ((hr x i).mp hi).1
  have ne (x : Fin n) (hx : x ∈ O) : x ∉ C := (eo x).mp hx
  have small (x : Fin n) (hx : x ∈ O) : (R x).card < r := by
    have t := mx (insert x (R x)) (extend_clique G _ x
      (fun _ hi _ hj => cl _ (sub _ hi) _ (sub _ hj))
      (fun i hi => ((hr x i).mp hi).2))
    rw [Finset.card_insert_of_notMem (fun e => ne _ hx (sub _ e))] at t
    omega
  refine ⟨small,?_⟩
  intro x hx y hy xy
  let L := R x ∩ R y
  have sx : L ⊆ R x := Finset.inter_subset_left
  have sy : L ⊆ R y := Finset.inter_subset_right
  have lx := Finset.card_le_card sx
  have ly := Finset.card_le_card sy
  refine ⟨lx,ly,?_,?_⟩
  · have a := Finset.card_inter_add_card_union (R x) (R y)
    have b := Finset.card_le_card (Finset.union_subset (sub x) (sub y))
    omega
  by_cases a : G.Adj x y
  · rw [if_pos a]
    have l (i : Fin n) (hi : i ∈ L) : i ∈ C := sub x (sx hi)
    have t := extend_clique G L x (fun _ hi _ hj => cl _ (l _ hi) _ (l _ hj))
      (fun i hi => ((hr x i).mp (sx hi)).2)
    have m := mx _ (extend_clique G (insert x L) y t (by
      intro i hi
      rcases Finset.mem_insert.mp hi with e | e
      · exact e.symm ▸ a.symm
      · exact ((hr y i).mp (sy e)).2))
    have nx : x ∉ L := fun v => ne _ hx (l _ v)
    have ny : y ∉ insert x L := fun v => (Finset.mem_insert.mp v).elim (Ne.symm xy)
      (fun u => ne _ hy (l _ u))
    rw [Finset.card_insert_of_notMem ny,Finset.card_insert_of_notMem nx] at m
    exact m
  · rw [if_neg a,Nat.add_zero]
    exact Nat.lt_of_le_of_lt lx (small _ hx)

include z₀ in
lemma score_balance (O : Finset (Fin n)) (D : Fin n → Fin n → ℤ) (F : Fin n → ℤ)
    (h : ∀ x ∈ O, zs (O.erase x) (D x) ≤ F x)
    (a : ∀ x ∈ O, ∀ y ∈ O, x ≠ y → 0 ≤ D x y + D y x) :
    0 ≤ zs O F ∧ (zs O F = 0 → ∀ x ∈ O, ∀ y ∈ O, x ≠ y → D x y + D y x = 0) := by
  let L := fun x y => if y=x then 0 else D x y
  have b (x : Fin n) (hx : x ∈ O) : zs O (L x) ≤ F x := by
    have e : zs O (L x) = zs (O.erase x) (D x) := by
      rw [(zremove z₀) _ hx,← (zdelta_on z₀) hx (D x),← (zsub z₀)]
      apply (zext z₀)
      intro i _
      by_cases g : i=x <;> simp [L,g]
    exact e.trans_le (h x hx)
  let R := fun x y => L x y + L y x
  have c (x : Fin n) (hx : x ∈ O) (y : Fin n) (hy : y ∈ O) : 0 ≤ R x y := by
    by_cases g : x=y
    · simp [R,L,g]
    simpa [R,L,g,Ne.symm g] using a x hx y hy g
  have pos (x : Fin n) (hx : x ∈ O) := zpos z₀ (C := O) _ (c x hx)
  have p := (zpos z₀) _ pos
  have e : zs O (fun x => zs O (R x)) =
      2 * zs O (fun x => zs O (L x)) := by
    unfold R
    simp only [(zadd z₀)]
    rw [(zswap z₀) O O (fun x y => L y x)]
    exact (show ∀ v : ℤ, v + v = 2*v from fun v => by omega) _
  have le := (zle z₀) b
  refine ⟨by omega,?_⟩
  intro zero x hx y hy ne
  have t := (ztight z₀) _ pos (by omega) x hx
  have w := (ztight z₀) _ (c x hx) t y hy
  simpa only [R,L,if_neg ne,if_neg (Ne.symm ne)] using w

include z₀ in
lemma use_scores (G : SimpleGraph (Fin n)) (O : Finset (Fin n))
    (R : Fin n → Finset (Fin n)) (r : ℕ)
    (P : ℕ → ℕ → ℕ → ℕ → ℤ) (F L : ℕ → ℤ)
    (cost : ℕ → ℕ → ℕ → ℕ → ℤ)
    (hn : ∀ d e c a, 0 ≤ cost d e c a)
    (hrow : ∀ x ∈ O, zs (O.erase x) (fun y =>
      P (R x).card (R y).card (R x ∩ R y).card (if G.Adj x y then 1 else 0)) ≤ L (R x).card)
    (hpot : ∀ x ∈ O, (R x).card+1=r →
      0 ≤ zs (O.erase x) (fun y => F ((R x ∩ R y).card + (if G.Adj x y then 1 else 0)) -
        F (R y).card))
    (hp : ∀ x ∈ O, ∀ y ∈ O, x ≠ y →
      let d := (R x).card
      let e := (R y).card
      let c := (R x ∩ R y).card
      let a := if G.Adj x y then 1 else 0
      cost d e c a ≤ P d e c a - (if d+1=r then F (c+a)-F e else 0) +
        (P e d c a - (if e+1=r then F (c+a)-F d else 0))) :
    0 ≤ zs O (fun x => L (R x).card) ∧
    (zs O (fun x => L (R x).card) = 0 → ∀ x ∈ O, ∀ y ∈ O, x ≠ y →
      cost (R x).card (R y).card (R x ∩ R y).card (if G.Adj x y then 1 else 0) = 0) := by
  let U := fun x y => P (R x).card (R y).card (R x ∩ R y).card (if G.Adj x y then 1 else 0)
  let D := fun x y => U x y - (if (R x).card+1=r then
      F ((R x ∩ R y).card + (if G.Adj x y then 1 else 0)) - F (R y).card else 0)
  have b (x : Fin n) (hx : x ∈ O) : zs (O.erase x) (D x) ≤ L (R x).card := by
    have w : zs (O.erase x) (U x) ≤ L (R x).card := hrow x hx
    unfold D
    by_cases g : (R x).card+1=r
    · simp only [if_pos g,(zsub z₀)]
      have t := hpot x hx g
      rw [(zsub z₀)] at t
      exact Int.le_trans (Int.sub_le_self _ t) w
    · simpa only [if_neg g,Int.sub_zero] using w
  have a (x : Fin n) (hx : x ∈ O) (y : Fin n) (hy : y ∈ O) (ne : x ≠ y) :
      cost (R x).card (R y).card (R x ∩ R y).card (if G.Adj x y then 1 else 0) ≤
        D x y + D y x := by
    unfold D U
    rw [G.adj_comm y x,Finset.inter_comm (R y)]
    exact hp x hx y hy ne
  obtain ⟨g,q⟩ := (score_balance z₀) _ D _ b
    (fun x hx y hy t => Int.le_trans (hn _ _ _ _) (a x hx y hy t))
  exact ⟨g,fun e x hx y hy t => Int.le_antisymm
    (by rw [← q e x hx y hy t]; exact a x hx y hy t) (hn _ _ _ _)⟩

end CountScores

section ApplyingScores

open scoped Classical

variable {n : ℕ} {zs : Finset (Fin n) → (Fin n → ℤ) → ℤ}
  (z₀ : zs = fun C f => ((List.finRange n).map fun i => if i ∈ C then f i else 0).sum)

variable {r : ℕ} {G : SimpleGraph (Fin n)} {C O : Finset (Fin n)}
    {R : Fin n → Finset (Fin n)} {p : ℤ} {V : Type}
    {P : V → ℤ → ℕ → ℕ → ℕ → ℕ → ℕ → ℤ} {B : V → ℤ → ℕ → ℕ → ℤ}

set_option maxHeartbeats 1800000 in
include z₀ in
lemma apply_record (j : ℕ) (U : ℕ → V) (F : ℕ → ℤ) (m : ℤ)
    (cl : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → G.Adj i j)
    (hr : ∀ i j, j ∈ R i ↔ j ∈ C ∧ G.Adj i j)
    (rc : C.card = r) (eo : ∀ i, i ∈ O ↔ i ∉ C)
    (mx : ∀ D : Finset (Fin n), (∀ i ∈ D, ∀ j ∈ D, i ≠ j → G.Adj i j) → D.card ≤ r)
    (row : ∀ x ∈ O, ∀ u : V, zs (O.erase x) (fun y =>
      P u p r (R x).card (R y).card (R x ∩ R y).card (if G.Adj x y then 1 else 0)) =
      B u p r (R x).card)
    (best : ∀ D : Finset (Fin n), D.card = r → (∀ i ∈ D, ∀ j ∈ D, i ≠ j → G.Adj i j) →
      zs Finset.univ (fun i => F (C.filter (G.Adj i)).card) ≤
      zs Finset.univ (fun i => F (D.filter (G.Adj i)).card))
    (v : (∀ d, d<r → (j<4 ∨ (d=0 ∨ d=3 ∨ d=4 ∨ d=7)) → B (U d) p r d ≤ (if j=0 then (-1:ℤ) else if j=1 then (4250*(if d=0 then 1 else 0)-241)*m
        else if j=2 then (243-4250*(if d=0 then 1 else 0))*m
        else if j=3 ∧ ¬(d=0 ∨ d=3 ∨ d=4 ∨ d=7) then -1 else 0)) ∧
    (∀ d e c a : ℕ, d<r → e<r → c≤d → c≤e → d+e≤r+c → a≤1 → c+a<r →
      (j<4 ∨ (d=0 ∨ d=3 ∨ d=4 ∨ d=7)) → (j<4 ∨ (e=0 ∨ e=3 ∨ e=4 ∨ e=7)) → (j≠5 ∨ ¬(d=4 ∧ e=4 ∧ c=4 ∧ a=1)) →
      (if 4≤j ∧ (j≠4 ∨ ¬(d=4 ∧ e=4 ∧ a=1)) ∧ (d=e ∧ e=c ∨ a ≠ (c + (if d%2=1 ∨ e%2=1 then 1 else 0)) % 2) then (1:ℤ) else 0) ≤ P (U d) p r d e c a - (if d+1=r then F (c+a) - F e else 0) +
      (P (U e) p r e d c a - (if e+1=r then F (c+a) - F d else 0))))
    (allowed : ∀ x ∈ O, j < 4 ∨ ((R x).card=0 ∨ (R x).card=3 ∨ (R x).card=4 ∨ (R x).card=7))
    (special : ∀ x ∈ O, ∀ y ∈ O, x ≠ y → j ≠ 5 ∨
      ¬((R x).card = 4 ∧ (R y).card = 4 ∧ (R x ∩ R y).card = 4 ∧ G.Adj x y)) :
    let L := fun d : ℕ => (if j=0 then (-1:ℤ) else if j=1 then (4250*(if d=0 then 1 else 0)-241)*m
        else if j=2 then (243-4250*(if d=0 then 1 else 0))*m
        else if j=3 ∧ ¬(d=0 ∨ d=3 ∨ d=4 ∨ d=7) then -1 else 0)
    let K := fun d e c a : ℕ => (if 4≤j ∧ (j≠4 ∨ ¬(d=4 ∧ e=4 ∧ a=1)) ∧ (d=e ∧ e=c ∨ a ≠ (c + (if d%2=1 ∨ e%2=1 then 1 else 0)) % 2) then (1:ℤ) else 0)
    0 ≤ zs O (fun x => L (R x).card) ∧
      (zs O (fun x => L (R x).card) = 0 → ∀ x ∈ O, ∀ y ∈ O, x ≠ y →
        K (R x).card (R y).card (R x ∩ R y).card (if G.Adj x y then 1 else 0) = 0) := by
  intro L K
  obtain ⟨small,lim⟩ := pair_limits cl hr rc eo mx
  apply (use_scores z₀) G O R r (fun d => P (U d) p r d) F L K
  · intro d e c a
    unfold K
    split <;> split <;> decide
  · intro x hx
    rw [row x hx]
    exact v.1 _ (small _ hx) (allowed _ hx)
  · exact (exchange_row z₀) cl hr rc eo F best
  intro x hx y hy ne
  obtain ⟨cd,ce,s,t⟩ := lim x hx y hy ne
  apply v.2 _ _ _ _ (small _ hx) (small _ hy) cd ce s _ t (allowed _ hx) (allowed _ hy)
  · have a := special x hx y hy ne
    by_cases g : G.Adj x y <;> simp [g] at a ⊢
    exact a
  · split <;> decide

include z₀ in
lemma no_other_max (avail : ∀ (p : ℤ) (r j : ℕ),
      ((p = -1 ∧ r = 4 ∧ j = 0) ∨
      (p = -1 ∧ r = 5 ∧ j = 0) ∨
      (p = -1 ∧ r = 6 ∧ j = 1) ∨
      (p = -1 ∧ r = 6 ∧ j = 2) ∨
      (p = -1 ∧ r = 7 ∧ j = 0) ∨
      (p = 1 ∧ r = 4 ∧ j = 0) ∨
      (p = 1 ∧ r = 5 ∧ j = 0) ∨
      (p = 1 ∧ r = 6 ∧ j = 0) ∨
      (p = 1 ∧ r = 7 ∧ j = 0) ∨
      (p = 1 ∧ r = 8 ∧ j = 0) ∨
      (p = 1 ∧ r = 9 ∧ j = 3) ∨
      (p = 1 ∧ r = 9 ∧ j = 4) ∨
      (p = 1 ∧ r = 9 ∧ j = 5) ∨
      (p = 1 ∧ r = 10 ∧ j = 0) ∨
      (p = 1 ∧ r = 11 ∧ j = 0) ∨
      (p = 1 ∧ r = 12 ∧ j = 0) ∨
      (p = 1 ∧ r = 13 ∧ j = 0) ∨
      (p = 1 ∧ r = 14 ∧ j = 0) ∨
      (p = 1 ∧ r = 15 ∧ j = 0)) →
    ∃ (U : ℕ → V) (F : ℕ → ℤ) (m : ℤ),
    0 < m ∧ (∀ d, 0 ≤ F d) ∧ (j>0 → ∀ d, F d = 0) ∧
    (∀ d, d<r → (j<4 ∨ (d=0 ∨ d=3 ∨ d=4 ∨ d=7)) → B (U d) p r d ≤ (if j=0 then (-1:ℤ) else if j=1 then (4250*(if d=0 then 1 else 0)-241)*m
        else if j=2 then (243-4250*(if d=0 then 1 else 0))*m
        else if j=3 ∧ ¬(d=0 ∨ d=3 ∨ d=4 ∨ d=7) then -1 else 0)) ∧
    (∀ d e c a : ℕ, d<r → e<r → c≤d → c≤e → d+e≤r+c → a≤1 → c+a<r →
      (j<4 ∨ (d=0 ∨ d=3 ∨ d=4 ∨ d=7)) → (j<4 ∨ (e=0 ∨ e=3 ∨ e=4 ∨ e=7)) → (j≠5 ∨ ¬(d=4 ∧ e=4 ∧ c=4 ∧ a=1)) →
      (if 4≤j ∧ (j≠4 ∨ ¬(d=4 ∧ e=4 ∧ a=1)) ∧ (d=e ∧ e=c ∨ a ≠ (c + (if d%2=1 ∨ e%2=1 then 1 else 0)) % 2) then (1:ℤ) else 0) ≤ P (U d) p r d e c a - (if d+1=r then F (c+a) - F e else 0) +
      (P (U e) p r e d c a - (if e+1=r then F (c+a) - F d else 0))))
    (p : ℤ) (r : ℕ)
    (case0 : (p = -1 ∧ r = 4 ∧ (0:ℕ) = 0) ∨
      (p = -1 ∧ r = 5 ∧ (0:ℕ) = 0) ∨
      (p = -1 ∧ r = 6 ∧ (0:ℕ) = 1) ∨
      (p = -1 ∧ r = 6 ∧ (0:ℕ) = 2) ∨
      (p = -1 ∧ r = 7 ∧ (0:ℕ) = 0) ∨
      (p = 1 ∧ r = 4 ∧ (0:ℕ) = 0) ∨
      (p = 1 ∧ r = 5 ∧ (0:ℕ) = 0) ∨
      (p = 1 ∧ r = 6 ∧ (0:ℕ) = 0) ∨
      (p = 1 ∧ r = 7 ∧ (0:ℕ) = 0) ∨
      (p = 1 ∧ r = 8 ∧ (0:ℕ) = 0) ∨
      (p = 1 ∧ r = 9 ∧ (0:ℕ) = 3) ∨
      (p = 1 ∧ r = 9 ∧ (0:ℕ) = 4) ∨
      (p = 1 ∧ r = 9 ∧ (0:ℕ) = 5) ∨
      (p = 1 ∧ r = 10 ∧ (0:ℕ) = 0) ∨
      (p = 1 ∧ r = 11 ∧ (0:ℕ) = 0) ∨
      (p = 1 ∧ r = 12 ∧ (0:ℕ) = 0) ∨
      (p = 1 ∧ r = 13 ∧ (0:ℕ) = 0) ∨
      (p = 1 ∧ r = 14 ∧ (0:ℕ) = 0) ∨
      (p = 1 ∧ r = 15 ∧ (0:ℕ) = 0))
    (ex : ∃ C : Finset (Fin n), C.card = r ∧ ∀ i ∈ C, ∀ j ∈ C, i ≠ j → G.Adj i j)
    (bound : r<n)
    (mx : ∀ D : Finset (Fin n), (∀ i ∈ D, ∀ j ∈ D, i ≠ j → G.Adj i j) → D.card ≤ r)
    (rows : ∀ (C O : Finset (Fin n)) (R : Fin n → Finset (Fin n)),
      (∀ i ∈ C, ∀ j ∈ C, i ≠ j → G.Adj i j) →
      (∀ i j, j ∈ R i ↔ j ∈ C ∧ G.Adj i j) → C.card = r →
      (∀ i, i ∈ O ↔ i ∉ C) → ∀ x ∈ O, ∀ u : V, zs (O.erase x) (fun y =>
      P u p r (R x).card (R y).card (R x ∩ R y).card (if G.Adj x y then 1 else 0)) =
      B u p r (R x).card) :
    False := by
  obtain ⟨U,F,m,_,hf,_,v⟩ := avail p r 0 case0
  obtain ⟨A,ha,cl,g⟩ := (exchange_min z₀) G F hf ex
  let L := Finset.univ \ A
  let T := fun i => A.filter (G.Adj i)
  have a (i : Fin n) : i ∈ L ↔ i ∉ A := by simp [L]
  have t (x i : Fin n) : i ∈ T x ↔ i ∈ A ∧ G.Adj x i := Finset.mem_filter
  have w := ((apply_record z₀) 0 U F m cl t ha a mx (rows A L T cl t ha a) g v
    (fun _ _ => .inl (by decide)) (fun _ _ _ _ _ => .inl (by decide))).1
  have sz : L.card = n-r := by
    unfold L
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin,ha]
  change 0 ≤ zs L (fun _ => -1) at w
  rw [(zconst z₀),sz] at w
  omega

end ApplyingScores

section SpecialProfiles

open scoped Classical

variable {n : ℕ} {zs : Finset (Fin n) → (Fin n → ℤ) → ℤ}
  (z₀ : zs = fun C f => ((List.finRange n).map fun i => if i ∈ C then f i else 0).sum)

variable {r : ℕ} {G : SimpleGraph (Fin n)} {C O : Finset (Fin n)}
    {R : Fin n → Finset (Fin n)} {p : ℤ} {V : Type}
    {P : V → ℤ → ℕ → ℕ → ℕ → ℕ → ℕ → ℤ} {B : V → ℤ → ℕ → ℕ → ℤ}

lemma zero_preference (G : SimpleGraph (Fin n)) (F : ℕ → ℤ) (w : ∀ d, F d = 0)
    (C : Finset (Fin n)) (r : ℕ) : ∀ D : Finset (Fin n), D.card = r → (∀ i ∈ D, ∀ j ∈ D, i ≠ j → G.Adj i j) →
      zs Finset.univ (fun i => F (C.filter (G.Adj i)).card) ≤
      zs Finset.univ (fun i => F (D.filter (G.Adj i)).card) := by
  intro D _ _
  simp only [w,Int.le_refl]

lemma cancel_lower {u m : ℤ} (p : 0 < m) (h : 0 ≤ u*m) : 0 ≤ u := by
  by_contra v
  have n := Int.mul_neg_of_neg_of_pos (show u<0 by omega) p
  omega

set_option maxHeartbeats 1200000 in
include z₀ in
lemma exclude_six (avail : ∀ (p : ℤ) (r j : ℕ),
      ((p = -1 ∧ r = 4 ∧ j = 0) ∨
      (p = -1 ∧ r = 5 ∧ j = 0) ∨
      (p = -1 ∧ r = 6 ∧ j = 1) ∨
      (p = -1 ∧ r = 6 ∧ j = 2) ∨
      (p = -1 ∧ r = 7 ∧ j = 0) ∨
      (p = 1 ∧ r = 4 ∧ j = 0) ∨
      (p = 1 ∧ r = 5 ∧ j = 0) ∨
      (p = 1 ∧ r = 6 ∧ j = 0) ∨
      (p = 1 ∧ r = 7 ∧ j = 0) ∨
      (p = 1 ∧ r = 8 ∧ j = 0) ∨
      (p = 1 ∧ r = 9 ∧ j = 3) ∨
      (p = 1 ∧ r = 9 ∧ j = 4) ∨
      (p = 1 ∧ r = 9 ∧ j = 5) ∨
      (p = 1 ∧ r = 10 ∧ j = 0) ∨
      (p = 1 ∧ r = 11 ∧ j = 0) ∨
      (p = 1 ∧ r = 12 ∧ j = 0) ∨
      (p = 1 ∧ r = 13 ∧ j = 0) ∨
      (p = 1 ∧ r = 14 ∧ j = 0) ∨
      (p = 1 ∧ r = 15 ∧ j = 0)) →
    ∃ (U : ℕ → V) (F : ℕ → ℤ) (m : ℤ),
    0 < m ∧ (∀ d, 0 ≤ F d) ∧ (j>0 → ∀ d, F d = 0) ∧
    (∀ d, d<r → (j<4 ∨ (d=0 ∨ d=3 ∨ d=4 ∨ d=7)) → B (U d) p r d ≤ (if j=0 then (-1:ℤ) else if j=1 then (4250*(if d=0 then 1 else 0)-241)*m
        else if j=2 then (243-4250*(if d=0 then 1 else 0))*m
        else if j=3 ∧ ¬(d=0 ∨ d=3 ∨ d=4 ∨ d=7) then -1 else 0)) ∧
    (∀ d e c a : ℕ, d<r → e<r → c≤d → c≤e → d+e≤r+c → a≤1 → c+a<r →
      (j<4 ∨ (d=0 ∨ d=3 ∨ d=4 ∨ d=7)) → (j<4 ∨ (e=0 ∨ e=3 ∨ e=4 ∨ e=7)) → (j≠5 ∨ ¬(d=4 ∧ e=4 ∧ c=4 ∧ a=1)) →
      (if 4≤j ∧ (j≠4 ∨ ¬(d=4 ∧ e=4 ∧ a=1)) ∧ (d=e ∧ e=c ∨ a ≠ (c + (if d%2=1 ∨ e%2=1 then 1 else 0)) % 2) then (1:ℤ) else 0) ≤ P (U d) p r d e c a - (if d+1=r then F (c+a) - F e else 0) +
      (P (U e) p r e d c a - (if e+1=r then F (c+a) - F d else 0))))
    (hn : n = 256)
    (cl : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → G.Adj i j)
    (hr : ∀ i j, j ∈ R i ↔ j ∈ C ∧ G.Adj i j)
    (rc : C.card = 6) (eo : ∀ i, i ∈ O ↔ i ∉ C)
    (mx : ∀ D : Finset (Fin n), (∀ i ∈ D, ∀ j ∈ D, i ≠ j → G.Adj i j) → D.card ≤ 6)
    (row : ∀ x ∈ O, ∀ u : V, zs (O.erase x) (fun y =>
      P u (-1) 6 (R x).card (R y).card (R x ∩ R y).card (if G.Adj x y then 1 else 0)) =
      B u (-1) 6 (R x).card) : False := by
  obtain ⟨U,F,m,hm,_,f,a⟩ := avail (-1) 6 1 (by decide)
  obtain ⟨T,K,b,hb,_,g,k⟩ := avail (-1) 6 2 (by decide)
  have l := ((apply_record z₀) 1 U F m cl hr rc eo mx row
    ((zero_preference (zs := zs)) G F (f (by decide)) C 6) a
    (fun _ _ => .inl (by decide)) (fun _ _ _ _ _ => .inl (by decide))).1
  have u := ((apply_record z₀) 2 T K b cl hr rc eo mx row
    ((zero_preference (zs := zs)) G K (g (by decide)) C 6) k
    (fun _ _ => .inl (by decide)) (fun _ _ _ _ _ => .inl (by decide))).1
  have c : O.card = 250 := by
    rw [show O = Finset.univ \ C by ext; simp [eo],
      Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin,rc,hn]
  let Z := fun x => if (R x).card=0 then (1:ℤ) else 0
  change 0 ≤ zs O (fun x => (4250*Z x-241)*m) at l
  change 0 ≤ zs O (fun x => (243-4250*Z x)*b) at u
  rw [(zr z₀),(zsub z₀),(zl z₀),(zconst z₀),c] at l u
  have s := cancel_lower hm l
  have t := cancel_lower hb u
  omega

set_option maxHeartbeats 1200000 in
include z₀ in
lemma nine_sizes (avail : ∀ (p : ℤ) (r j : ℕ),
      ((p = -1 ∧ r = 4 ∧ j = 0) ∨
      (p = -1 ∧ r = 5 ∧ j = 0) ∨
      (p = -1 ∧ r = 6 ∧ j = 1) ∨
      (p = -1 ∧ r = 6 ∧ j = 2) ∨
      (p = -1 ∧ r = 7 ∧ j = 0) ∨
      (p = 1 ∧ r = 4 ∧ j = 0) ∨
      (p = 1 ∧ r = 5 ∧ j = 0) ∨
      (p = 1 ∧ r = 6 ∧ j = 0) ∨
      (p = 1 ∧ r = 7 ∧ j = 0) ∨
      (p = 1 ∧ r = 8 ∧ j = 0) ∨
      (p = 1 ∧ r = 9 ∧ j = 3) ∨
      (p = 1 ∧ r = 9 ∧ j = 4) ∨
      (p = 1 ∧ r = 9 ∧ j = 5) ∨
      (p = 1 ∧ r = 10 ∧ j = 0) ∨
      (p = 1 ∧ r = 11 ∧ j = 0) ∨
      (p = 1 ∧ r = 12 ∧ j = 0) ∨
      (p = 1 ∧ r = 13 ∧ j = 0) ∨
      (p = 1 ∧ r = 14 ∧ j = 0) ∨
      (p = 1 ∧ r = 15 ∧ j = 0)) →
    ∃ (U : ℕ → V) (F : ℕ → ℤ) (m : ℤ),
    0 < m ∧ (∀ d, 0 ≤ F d) ∧ (j>0 → ∀ d, F d = 0) ∧
    (∀ d, d<r → (j<4 ∨ (d=0 ∨ d=3 ∨ d=4 ∨ d=7)) → B (U d) p r d ≤ (if j=0 then (-1:ℤ) else if j=1 then (4250*(if d=0 then 1 else 0)-241)*m
        else if j=2 then (243-4250*(if d=0 then 1 else 0))*m
        else if j=3 ∧ ¬(d=0 ∨ d=3 ∨ d=4 ∨ d=7) then -1 else 0)) ∧
    (∀ d e c a : ℕ, d<r → e<r → c≤d → c≤e → d+e≤r+c → a≤1 → c+a<r →
      (j<4 ∨ (d=0 ∨ d=3 ∨ d=4 ∨ d=7)) → (j<4 ∨ (e=0 ∨ e=3 ∨ e=4 ∨ e=7)) → (j≠5 ∨ ¬(d=4 ∧ e=4 ∧ c=4 ∧ a=1)) →
      (if 4≤j ∧ (j≠4 ∨ ¬(d=4 ∧ e=4 ∧ a=1)) ∧ (d=e ∧ e=c ∨ a ≠ (c + (if d%2=1 ∨ e%2=1 then 1 else 0)) % 2) then (1:ℤ) else 0) ≤ P (U d) p r d e c a - (if d+1=r then F (c+a) - F e else 0) +
      (P (U e) p r e d c a - (if e+1=r then F (c+a) - F d else 0))))
    (cl : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → G.Adj i j)
    (hr : ∀ i j, j ∈ R i ↔ j ∈ C ∧ G.Adj i j)
    (rc : C.card = 9) (eo : ∀ i, i ∈ O ↔ i ∉ C)
    (mx : ∀ D : Finset (Fin n), (∀ i ∈ D, ∀ j ∈ D, i ≠ j → G.Adj i j) → D.card ≤ 9)
    (row : ∀ x ∈ O, ∀ u : V, zs (O.erase x) (fun y =>
      P u (1) 9 (R x).card (R y).card (R x ∩ R y).card (if G.Adj x y then 1 else 0)) =
      B u (1) 9 (R x).card) :
    ∀ x ∈ O, ((R x).card=0 ∨ (R x).card=3 ∨ (R x).card=4 ∨ (R x).card=7) := by
  obtain ⟨U,F,m,_,_,f,a⟩ := avail 1 9 3 (by decide)
  have g := ((apply_record z₀) 3 U F m cl hr rc eo mx row
    ((zero_preference (zs := zs)) G F (f (by decide)) C 9) a
    (fun _ _ => .inl (by decide)) (fun _ _ _ _ _ => .inl (by decide))).1
  let Z := fun x => (if (3:ℕ)=3 ∧ ¬((R x).card=0 ∨ (R x).card=3 ∨ (R x).card=4 ∨ (R x).card=7) then (-1:ℤ) else 0)
  change 0 ≤ zs O Z at g
  have h (x : Fin n) (_ : x ∈ O) : 0 ≤ 0 - Z x := by unfold Z; split <;> decide
  have w := (zpos z₀) _ h
  rw [(zsub z₀),(zconst z₀)] at w
  have e : zs O (fun x => 0 - Z x) = 0 := by rw [(zsub z₀),(zconst z₀)]; omega
  intro x hx
  have t := (ztight z₀) _ h e x hx
  unfold Z at t
  by_contra b
  rw [if_pos (And.intro (show (3:ℕ)=3 from rfl) b)] at t
  omega

set_option maxHeartbeats 1800000 in
include z₀ in
lemma nine_edge_tests (avail : ∀ (p : ℤ) (r j : ℕ),
      ((p = -1 ∧ r = 4 ∧ j = 0) ∨
      (p = -1 ∧ r = 5 ∧ j = 0) ∨
      (p = -1 ∧ r = 6 ∧ j = 1) ∨
      (p = -1 ∧ r = 6 ∧ j = 2) ∨
      (p = -1 ∧ r = 7 ∧ j = 0) ∨
      (p = 1 ∧ r = 4 ∧ j = 0) ∨
      (p = 1 ∧ r = 5 ∧ j = 0) ∨
      (p = 1 ∧ r = 6 ∧ j = 0) ∨
      (p = 1 ∧ r = 7 ∧ j = 0) ∨
      (p = 1 ∧ r = 8 ∧ j = 0) ∨
      (p = 1 ∧ r = 9 ∧ j = 3) ∨
      (p = 1 ∧ r = 9 ∧ j = 4) ∨
      (p = 1 ∧ r = 9 ∧ j = 5) ∨
      (p = 1 ∧ r = 10 ∧ j = 0) ∨
      (p = 1 ∧ r = 11 ∧ j = 0) ∨
      (p = 1 ∧ r = 12 ∧ j = 0) ∨
      (p = 1 ∧ r = 13 ∧ j = 0) ∨
      (p = 1 ∧ r = 14 ∧ j = 0) ∨
      (p = 1 ∧ r = 15 ∧ j = 0)) →
    ∃ (U : ℕ → V) (F : ℕ → ℤ) (m : ℤ),
    0 < m ∧ (∀ d, 0 ≤ F d) ∧ (j>0 → ∀ d, F d = 0) ∧
    (∀ d, d<r → (j<4 ∨ (d=0 ∨ d=3 ∨ d=4 ∨ d=7)) → B (U d) p r d ≤ (if j=0 then (-1:ℤ) else if j=1 then (4250*(if d=0 then 1 else 0)-241)*m
        else if j=2 then (243-4250*(if d=0 then 1 else 0))*m
        else if j=3 ∧ ¬(d=0 ∨ d=3 ∨ d=4 ∨ d=7) then -1 else 0)) ∧
    (∀ d e c a : ℕ, d<r → e<r → c≤d → c≤e → d+e≤r+c → a≤1 → c+a<r →
      (j<4 ∨ (d=0 ∨ d=3 ∨ d=4 ∨ d=7)) → (j<4 ∨ (e=0 ∨ e=3 ∨ e=4 ∨ e=7)) → (j≠5 ∨ ¬(d=4 ∧ e=4 ∧ c=4 ∧ a=1)) →
      (if 4≤j ∧ (j≠4 ∨ ¬(d=4 ∧ e=4 ∧ a=1)) ∧ (d=e ∧ e=c ∨ a ≠ (c + (if d%2=1 ∨ e%2=1 then 1 else 0)) % 2) then (1:ℤ) else 0) ≤ P (U d) p r d e c a - (if d+1=r then F (c+a) - F e else 0) +
      (P (U e) p r e d c a - (if e+1=r then F (c+a) - F d else 0))))
    (cl : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → G.Adj i j)
    (hr : ∀ i j, j ∈ R i ↔ j ∈ C ∧ G.Adj i j)
    (rc : C.card = 9) (eo : ∀ i, i ∈ O ↔ i ∉ C)
    (mx : ∀ D : Finset (Fin n), (∀ i ∈ D, ∀ j ∈ D, i ≠ j → G.Adj i j) → D.card ≤ 9)
    (row : ∀ x ∈ O, ∀ u : V, zs (O.erase x) (fun y =>
      P u (1) 9 (R x).card (R y).card (R x ∩ R y).card (if G.Adj x y then 1 else 0)) =
      B u (1) 9 (R x).card)
    (sz : ∀ x ∈ O, ((R x).card=0 ∨ (R x).card=3 ∨ (R x).card=4 ∨ (R x).card=7))
    (j : ℕ) (hj : j=4 ∨ j=5)
    (special : ∀ x ∈ O, ∀ y ∈ O, x ≠ y → j ≠ 5 ∨
      ¬((R x).card = 4 ∧ (R y).card = 4 ∧ (R x ∩ R y).card = 4 ∧ G.Adj x y)) :
    ∀ x ∈ O, ∀ y ∈ O, x ≠ y →
      let d := (R x).card
      let e := (R y).card
      let c := (R x ∩ R y).card
      let a := if G.Adj x y then 1 else 0
      (j=4 ∧ d=4 ∧ e=4 ∧ a=1) ∨ (¬(d=e ∧ e=c) ∧ a=(c + (if d%2=1 ∨ e%2=1 then 1 else 0)) % 2) := by
  obtain ⟨U,F,m,_,_,f,a⟩ := avail 1 9 j (by rcases hj with rfl | rfl <;> decide)
  have w := ((apply_record z₀) j U F m cl hr rc eo mx row
    ((zero_preference (zs := zs)) G F (f (by omega)) C 9) a (fun x hx => .inr (sz x hx)) special).2
  have z (d : ℕ) : (if j=0 then (-1:ℤ) else if j=1 then (4250*(if d=0 then 1 else 0)-241)*m
        else if j=2 then (243-4250*(if d=0 then 1 else 0))*m
        else if j=3 ∧ ¬(d=0 ∨ d=3 ∨ d=4 ∨ d=7) then -1 else 0) = 0 := by
    rw [if_neg (by omega : j ≠ 0),if_neg (by omega : j ≠ 1),if_neg (by omega : j ≠ 2),
      if_neg (show ¬(j=3 ∧ ¬(d=0 ∨ d=3 ∨ d=4 ∨ d=7)) from fun h => by omega)]
  have e := w (by simp only [z,(zconst z₀),Int.mul_zero])
  intro x hx y hy ne d f0 c a0
  have h := e x hx y hy ne
  change (if 4≤j ∧ (j≠4 ∨ ¬(d=4 ∧ f0=4 ∧ a0=1)) ∧
    (d=f0 ∧ f0=c ∨ a0 ≠ (c + (if d%2=1 ∨ f0%2=1 then 1 else 0)) % 2) then (1:ℤ) else 0) = 0 at h
  by_cases hit : j=4 ∧ d=4 ∧ f0=4 ∧ a0=1
  · exact .inl hit
  right
  have aa : j≠4 ∨ ¬(d=4 ∧ f0=4 ∧ a0=1) := by
    by_cases u : j=4
    · exact .inr (fun t => hit ⟨u,t⟩)
    exact .inl u
  have u : ¬(d=f0 ∧ f0=c ∨ a0 ≠ (c + (if d%2=1 ∨ f0%2=1 then 1 else 0)) % 2) := by
    intro p
    rw [if_pos (And.intro (show 4≤j by omega) (And.intro aa p))] at h
    contradiction
  exact ⟨fun t => u (.inl t),Classical.byContradiction fun t => u (.inr t)⟩

end SpecialProfiles

section NineTraces

theorem nine_fill {n : ℕ} (hn : n = 256) (C : Finset (Fin n)) (hc : C.card = 9)
    (R : Fin n → Finset (Fin n)) (sub : ∀ x, R x ⊆ C)
    (sz : ∀ x, x ∉ C → (fun d : ℕ => d = 0 ∨ d = 3 ∨ d = 4 ∨ d = 7) (R x).card)
    (inj : ∀ x, x ∉ C → ∀ y, y ∉ C → R x = R y → x = y)
    (Y : Finset (Fin n)) (hy : Y ⊆ C) (sy : (Y.card = 0 ∨ Y.card = 3 ∨ Y.card = 4 ∨ Y.card = 7)) :
    ∃ y, y ∉ C ∧ R y = Y := by
  let nineCap : ℕ → ℕ → ℕ := fun r =>
    Nat.rec (motive := fun _ => ℕ → ℕ)
      (fun d => if d = 0 ∨ d = 3 ∨ d = 4 ∨ d = 7 then 1 else 0)
      (fun _ f d => f d + f (d+1)) r
  have nine_cap (C : Finset (Fin n)) (S : Finset (Finset (Fin n))) (d : ℕ)
      (hs : ∀ X ∈ S, X ⊆ C ∧ (fun d : ℕ => d = 0 ∨ d = 3 ∨ d = 4 ∨ d = 7) (X.card + d)) :
      S.card ≤ nineCap C.card d := by
    induction C using Finset.induction_on generalizing S d with
    | empty =>
      have g (X : Finset (Fin n)) (hx : X ∈ S) : X = ∅ :=
        Finset.eq_of_subset_of_card_le (hs X hx).1 (by simp)
      by_cases e : S.card = 0
      · omega
      obtain ⟨x,hx⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero e)
      have a := (hs x hx).2
      rw [g x hx,Finset.card_empty,Nat.zero_add] at a
      have u : S.card ≤ 1 := Finset.card_le_one.mpr
        (fun i hi j hj => (g i hi).trans (g j hj).symm)
      change S.card ≤ if d=0 ∨ d=3 ∨ d=4 ∨ d=7 then 1 else 0
      change d=0 ∨ d=3 ∨ d=4 ∨ d=7 at a
      rw [if_pos a]
      exact u
    | @insert x C hx ih =>
      let A := S.filter (fun X => x ∉ X)
      let B := S.filter (fun X => x ∈ X)
      let f := fun X : Finset (Fin n) => X.erase x
      have hA : A.card ≤ nineCap C.card d := by
        apply ih
        intro X h
        obtain ⟨m,g⟩ := Finset.mem_filter.mp h
        refine ⟨?_,(hs X m).2⟩
        exact fun i hi => (Finset.mem_insert.mp ((hs X m).1 hi)).resolve_left
          fun e => g (e ▸ hi)
      have hB : (B.image f).card ≤ nineCap C.card (d+1) := by
        apply ih
        intro Y h
        obtain ⟨X,u,rfl⟩ := Finset.mem_image.mp h
        obtain ⟨m,g⟩ := Finset.mem_filter.mp u
        refine ⟨?_,?_⟩
        · intro i hi
          obtain ⟨e,a⟩ := Finset.mem_erase.mp hi
          exact (Finset.mem_insert.mp ((hs X m).1 a)).resolve_left e
        · have p := Finset.card_pos.mpr ⟨x,g⟩
          unfold f
          rw [Finset.card_erase_of_mem g,show X.card-1+(d+1)=X.card+d by omega]
          exact (hs X m).2
      have inj : Set.InjOn f B := by
        intro i hi j hj e
        have a := (Finset.mem_filter.mp (show i ∈ B from hi)).2
        have b := (Finset.mem_filter.mp (show j ∈ B from hj)).2
        unfold f at e
        rw [← Finset.insert_erase a, e, Finset.insert_erase b]
      rw [Finset.card_image_of_injOn inj] at hB
      have t : B.card + A.card = S.card :=
        Finset.card_filter_add_card_filter_not (s := S) (fun X => x ∈ X)
      rw [Finset.card_insert_of_notMem hx]
      change S.card ≤ nineCap C.card d + nineCap C.card (d+1)
      omega
  let D := Finset.univ \ C
  have m (i : Fin n) : i ∈ D ↔ i ∉ C := by simp [D]
  have hD : D.card = 247 := by
    unfold D
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,
      Fintype.card_fin,hc,hn]
  have e : (D.image R).card = 247 := by
    rw [Finset.card_image_of_injOn (f := R) (s := D) ?_,hD]
    exact fun i hi j hj => inj i ((m i).mp hi) j ((m j).mp hj)
  have g : Y ∈ D.image R := by
    by_contra ny
    have b := nine_cap C (insert Y (D.image R)) 0 (by
      intro X hx
      rcases Finset.mem_insert.mp hx with rfl | h
      · exact ⟨hy,sy⟩
      obtain ⟨x,dx,rfl⟩ := Finset.mem_image.mp h
      exact ⟨sub x,sz x ((m x).mp dx)⟩)
    rw [Finset.card_insert_of_notMem ny,e,hc] at b
    have num : nineCap 9 0 = 247 := by unfold nineCap; decide +kernel
    omega
  obtain ⟨y,u,v⟩ := Finset.mem_image.mp g
  exact ⟨y,(m y).mp u,v⟩

/-- Every permutation of the nine points extends if the exterior profiles
are distinct and adjacency is determined by both sizes and the overlap. -/
lemma nine_lift {n : ℕ} (hn : n = 256) (G : SimpleGraph (Fin n))
    (C : Finset (Fin n)) (hc : C.card = 9)
    (cl : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → G.Adj x y)
    (R : Fin n → Finset (Fin n)) (hr : ∀ x i, i ∈ R x ↔ i ∈ C ∧ G.Adj x i)
    (sz : ∀ x, x ∉ C →
      ((R x).card = 0 ∨ (R x).card = 3 ∨ (R x).card = 4 ∨ (R x).card = 7))
    (inj : ∀ x, x ∉ C → ∀ y, y ∉ C → R x = R y → x = y)
    (adj : ∀ x y u v, x ∉ C → y ∉ C → u ∉ C → v ∉ C → x ≠ y → u ≠ v →
      (R x).card = (R u).card → (R y).card = (R v).card →
      (R x ∩ R y).card = (R u ∩ R v).card → (G.Adj x y ↔ G.Adj u v))
    (p : Fin n → Fin n) (pi : Function.Injective p)
    (pc : ∀ x, x ∈ C → p x ∈ C) :
    ∃ f : G ≃g G, ∀ x ∈ C, f x = p x := by
  have sub (x : Fin n) : R x ⊆ C := fun i hi => ((hr x i).mp hi).1
  have ex (x : Fin n) : ∃ y, (x ∈ C → y = p x) ∧
      (x ∉ C → y ∉ C ∧ R y = (R x).image p) := by
    by_cases h : x ∈ C
    · exact ⟨p x,fun _ => rfl,fun f => False.elim (f h)⟩
    have u : (R x).image p ⊆ C := by
      intro j hj
      obtain ⟨i,a,rfl⟩ := Finset.mem_image.mp hj
      exact pc i (sub x a)
    obtain ⟨y,d,eq⟩ := nine_fill hn C hc R sub sz inj _ u
      (by rw [Finset.card_image_of_injective _ pi]; exact sz x h)
    exact ⟨y,fun f => False.elim (h f),fun _ => ⟨d,eq⟩⟩
  let f := fun x => Classical.choose (ex x)
  have spec (x : Fin n) : (x ∈ C → f x = p x) ∧
      (x ∉ C → f x ∉ C ∧ R (f x) = (R x).image p) := Classical.choose_spec (ex x)
  have mem (x : Fin n) : f x ∈ C ↔ x ∈ C := by
    by_cases h : x ∈ C
    · rw [(spec x).1 h]
      exact iff_of_true (pc x h) h
    · exact iff_of_false ((spec x).2 h).1 h
  have fi : Function.Injective f := by
    intro x y e
    have m : x ∈ C ↔ y ∈ C := by rw [← mem x,e,mem]
    by_cases h : x ∈ C
    · rw [(spec x).1 h,(spec y).1 (m.mp h)] at e
      exact pi e
    have a := m.not.mp h
    apply inj x h y a
    have g := ((spec x).2 h).2
    rw [e,((spec y).2 a).2] at g
    ext i
    have im (D : Finset (Fin n)) : p i ∈ D.image p ↔ i ∈ D := by
      rw [Finset.mem_image]
      exact ⟨fun ⟨z,hz,t⟩ => pi t ▸ hz,fun t => ⟨i,t,rfl⟩⟩
    rw [← im (R x),← im (R y),g]
  have cross (x y : Fin n) (hx : x ∉ C) (hy : y ∈ C) :
      G.Adj (f x) (f y) ↔ G.Adj x y := by
    have q : f y ∈ R (f x) ↔ y ∈ R x := by
      rw [((spec x).2 hx).2,(spec y).1 hy]
      rw [Finset.mem_image]
      exact ⟨fun ⟨z,hz,t⟩ => pi t ▸ hz,fun t => ⟨y,t,rfl⟩⟩
    simpa only [hr,mem,hy,true_and] using q
  have edge (x y : Fin n) : G.Adj (f x) (f y) ↔ G.Adj x y := by
    by_cases e : x=y
    · subst y; simp
    have d : f x ≠ f y := fun k => e (fi k)
    by_cases hx : x ∈ C
    · by_cases hy : y ∈ C
      · exact iff_of_true (cl _ ((mem x).mpr hx) _ ((mem y).mpr hy) d) (cl _ hx _ hy e)
      · exact (G.adj_comm _ _).trans ((cross y x hy hx).trans (G.adj_comm _ _))
    by_cases hy : y ∈ C
    · exact cross x y hx hy
    obtain ⟨a,g⟩ := (spec x).2 hx
    obtain ⟨b,w⟩ := (spec y).2 hy
    apply adj _ _ _ _ a b hx hy d e
    · rw [g,Finset.card_image_of_injective _ pi]
    · rw [w,Finset.card_image_of_injective _ pi]
    · rw [g,w,← Finset.image_inter _ _ pi,Finset.card_image_of_injective _ pi]
  have bij := (Fintype.bijective_iff_injective_and_card f).mpr ⟨fi,rfl⟩
  exact ⟨RelIso.mk (Equiv.ofBijective f bij) (fun {x y} => edge x y),fun x => (spec x).1⟩

theorem no_rigid_256_nine_profiles {n : ℕ} (hn : n = 256) (G : SimpleGraph (Fin n))
    (C : Finset (Fin n)) (hc : C.card = 9)
    (cl : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → G.Adj x y)
    (R : Fin n → Finset (Fin n)) (hr : ∀ x i, i ∈ R x ↔ i ∈ C ∧ G.Adj x i)
    (sz : ∀ x, x ∉ C →
      ((R x).card = 0 ∨ (R x).card = 3 ∨ (R x).card = 4 ∨ (R x).card = 7))
    (inj : ∀ x, x ∉ C → ∀ y, y ∉ C → R x = R y → x = y)
    (par : ∀ x y, x ∉ C → y ∉ C → x ≠ y →
      (G.Adj x y ↔ ((R x ∩ R y).card +
        (if (R x).card % 2 = 1 ∨ (R y).card % 2 = 1 then 1 else 0)) % 2 = 1)) :
    ∃ f : G ≃g G, ∃ v, f v ≠ v := by
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < C.card by omega)
  obtain ⟨b,hb⟩ := Finset.card_pos.mp (show 0 < (C.erase a).card by
    rw [Finset.card_erase_of_mem ha]; omega)
  obtain ⟨e,m⟩ := Finset.mem_erase.mp hb
  let p := fun x => if x=a then b else if x=b then a else x
  have invol (x : Fin n) : p (p x) = x := by
    by_cases xa : x=a
    · simp [xa,p,e]
    by_cases xb : x=b
    · simp [xb,p,e]
    simp [p,xa,xb]
  have pi : Function.Injective p :=
    fun x y g => (invol x).symm.trans ((congrArg p g).trans (invol y))
  have pc (x : Fin n) (hx : x ∈ C) : p x ∈ C := by
    unfold p
    split
    · exact m
    · split <;> assumption
  obtain ⟨f,hf⟩ := nine_lift hn G C hc cl R hr sz inj (by
    intro x y u v hx hy hu hv xy uv s t r
    rw [par x y hx hy xy,par u v hu hv uv,s,t,r]) p pi pc
  exact ⟨f,a,by rw [hf a ha, show p a = b by simp [p]]; exact e⟩

end NineTraces

section RecoverTraces

open scoped Classical

variable {n : ℕ} {zs : Finset (Fin n) → (Fin n → ℤ) → ℤ}
  (z₀ : zs = fun C f => ((List.finRange n).map fun i => if i ∈ C then f i else 0).sum)

variable {r : ℕ} {G : SimpleGraph (Fin n)} {C O : Finset (Fin n)}
    {R : Fin n → Finset (Fin n)} {p : ℤ} {V : Type}
    {P : V → ℤ → ℕ → ℕ → ℕ → ℕ → ℕ → ℤ} {B : V → ℤ → ℕ → ℕ → ℤ}

set_option maxHeartbeats 1200000 in
include z₀ in
lemma nine_repeated (point : ∃ (u : V) (m : ℤ), 0 < m ∧ B u 1 9 4 ≤ -55*m ∧
    ∀ e c a : ℕ, (e=0 ∨ e=3 ∨ e=4 ∨ e=7) → c≤4 → c≤e → 4+e≤9+c → a≤1 →
      (e=4 ∧ a=1 ∨ (¬(4=e ∧ e=c) ∧ a=(c + (if 4%2=1 ∨ e%2=1 then 1 else 0)) % 2)) →
      -(if e≠4 ∧ a=1 then m else 0) ≤ P u 1 9 4 e c a)
    (pair : ∀ x ∈ O, ∀ y ∈ O, x ≠ y →
      let d := (R x).card
      let e := (R y).card
      let c := (R x ∩ R y).card
      let a := if G.Adj x y then 1 else 0
      ((4:ℕ)=4 ∧ d=4 ∧ e=4 ∧ a=1) ∨ (¬(d=e ∧ e=c) ∧ a=(c + (if d%2=1 ∨ e%2=1 then 1 else 0)) % 2))
    (sz : ∀ x ∈ O, ((R x).card=0 ∨ (R x).card=3 ∨ (R x).card=4 ∨ (R x).card=7))
    (data : ((∀ x, ((Finset.univ : Finset (Fin _)).val.countP (G.Adj x) : ℤ) = 120) ∧
  ∀ x y, x ≠ y →
    ((Finset.univ : Finset (Fin _)).val.countP (fun i => G.Adj x i ∧ G.Adj y i) : ℤ) =
    if G.Adj x y then 56 else 56))
    (cl : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → G.Adj i j)
    (hr : ∀ i j, j ∈ R i ↔ j ∈ C ∧ G.Adj i j)
    (rc : C.card = 9) (eo : ∀ i, i ∈ O ↔ i ∉ C)
    (mx : ∀ D : Finset (Fin n), (∀ i ∈ D, ∀ j ∈ D, i ≠ j → G.Adj i j) → D.card ≤ 9)
    (row : ∀ x ∈ O, ∀ u : V, zs (O.erase x) (fun y =>
      P u (1) 9 (R x).card (R y).card (R x ∩ R y).card (if G.Adj x y then 1 else 0)) =
      B u (1) 9 (R x).card)
    (x : Fin n) (hx : x ∈ O) (y : Fin n) (hy : y ∈ O) (ne : x ≠ y)
    (dx : (R x).card = 4) (same : R x = R y) : False := by
  obtain ⟨u,m,mp,ub,lb⟩ := point
  have common (z : Fin n) (hz : z ∈ O) (xz : x ≠ z) (ez : (R z).card ≠ 4)
      (g : G.Adj x z) : G.Adj y z := by
    have dy : (R y).card=4 := same ▸ dx
    have yz : y ≠ z := by intro e; subst z; contradiction
    have a := pair x hx z hz xz
    have b := pair y hy z hz yz
    have e : (if G.Adj x z then (1:ℕ) else 0) = (if G.Adj y z then 1 else 0) := by
      have c := (a.resolve_left (fun t => ez t.2.2.1)).2
      rw [same] at c
      exact c.trans (b.resolve_left (fun t => ez t.2.2.1)).2.symm
    rw [if_pos g] at e
    by_contra ny
    rw [if_neg ny] at e
    contradiction
  let f := fun z => if G.Adj x z ∧ G.Adj y z then (1:ℤ) else 0
  have mc : zs C f = 4 := by
    have t : C.filter (fun z => G.Adj x z ∧ G.Adj y z) = R x := by
      ext z
      have m : z ∈ R x ↔ z ∈ R y := by rw [same]
      simp only [Finset.mem_filter,hr] at m ⊢
      grind
    unfold f
    rw [(zcard z₀),t,dx]
    rfl
  have all : zs Finset.univ f = 56 := by
    unfold f
    rw [count_total (zu z₀),data.2 x y ne]
    split <;> rfl
  have total : zs (O.erase x) f = 52 := by
    have z : f x = 0 := by simp [f]
    rw [(zoutside z₀) eo ((eo x).mp hx),all,mc,z]
    rfl
  have bounds := (pair_limits cl hr rc eo mx).2
  have t (z : Fin n) (hz : z ∈ O.erase x) :
      (-m) * f z ≤ P u 1 9 (R x).card (R z).card (R x ∩ R z).card
        (if G.Adj x z then 1 else 0) := by
    obtain ⟨zx,v⟩ := Finset.mem_erase.mp hz
    have xz := Ne.symm zx
    obtain ⟨cd,ce,w,_⟩ := bounds x hx z v xz
    have a := pair x hx z v xz
    rw [dx] at cd w a ⊢
    have l := lb _ _ (if G.Adj x z then 1 else 0) (sz _ v) cd ce w
      (by split <;> decide) (a.imp_left (fun t => t.2.2))
    apply Int.le_trans _ l
    by_cases hit : (R z).card ≠ 4 ∧ G.Adj x z
    · have b := common z v xz hit.1 hit.2
      simp [f,hit.1,hit.2,b]
    have e : ¬((R z).card ≠ 4 ∧ (if G.Adj x z then (1:ℕ) else 0)=1) := by
      by_cases g : G.Adj x z <;> simp [g] at hit ⊢
      assumption
    rw [if_neg e]
    unfold f
    split <;> omega
  have g := (zle z₀) t
  rw [(zl z₀),total,row x hx,dx] at g
  omega

set_option maxHeartbeats 1500000 in
include z₀ in
lemma nine_rigidity_obstruction (avail : ∀ (p : ℤ) (r j : ℕ),
      ((p = -1 ∧ r = 4 ∧ j = 0) ∨
      (p = -1 ∧ r = 5 ∧ j = 0) ∨
      (p = -1 ∧ r = 6 ∧ j = 1) ∨
      (p = -1 ∧ r = 6 ∧ j = 2) ∨
      (p = -1 ∧ r = 7 ∧ j = 0) ∨
      (p = 1 ∧ r = 4 ∧ j = 0) ∨
      (p = 1 ∧ r = 5 ∧ j = 0) ∨
      (p = 1 ∧ r = 6 ∧ j = 0) ∨
      (p = 1 ∧ r = 7 ∧ j = 0) ∨
      (p = 1 ∧ r = 8 ∧ j = 0) ∨
      (p = 1 ∧ r = 9 ∧ j = 3) ∨
      (p = 1 ∧ r = 9 ∧ j = 4) ∨
      (p = 1 ∧ r = 9 ∧ j = 5) ∨
      (p = 1 ∧ r = 10 ∧ j = 0) ∨
      (p = 1 ∧ r = 11 ∧ j = 0) ∨
      (p = 1 ∧ r = 12 ∧ j = 0) ∨
      (p = 1 ∧ r = 13 ∧ j = 0) ∨
      (p = 1 ∧ r = 14 ∧ j = 0) ∨
      (p = 1 ∧ r = 15 ∧ j = 0)) →
    ∃ (U : ℕ → V) (F : ℕ → ℤ) (m : ℤ),
    0 < m ∧ (∀ d, 0 ≤ F d) ∧ (j>0 → ∀ d, F d = 0) ∧
    (∀ d, d<r → (j<4 ∨ (d=0 ∨ d=3 ∨ d=4 ∨ d=7)) → B (U d) p r d ≤ (if j=0 then (-1:ℤ) else if j=1 then (4250*(if d=0 then 1 else 0)-241)*m
        else if j=2 then (243-4250*(if d=0 then 1 else 0))*m
        else if j=3 ∧ ¬(d=0 ∨ d=3 ∨ d=4 ∨ d=7) then -1 else 0)) ∧
    (∀ d e c a : ℕ, d<r → e<r → c≤d → c≤e → d+e≤r+c → a≤1 → c+a<r →
      (j<4 ∨ (d=0 ∨ d=3 ∨ d=4 ∨ d=7)) → (j<4 ∨ (e=0 ∨ e=3 ∨ e=4 ∨ e=7)) → (j≠5 ∨ ¬(d=4 ∧ e=4 ∧ c=4 ∧ a=1)) →
      (if 4≤j ∧ (j≠4 ∨ ¬(d=4 ∧ e=4 ∧ a=1)) ∧ (d=e ∧ e=c ∨ a ≠ (c + (if d%2=1 ∨ e%2=1 then 1 else 0)) % 2) then (1:ℤ) else 0) ≤ P (U d) p r d e c a - (if d+1=r then F (c+a) - F e else 0) +
      (P (U e) p r e d c a - (if e+1=r then F (c+a) - F d else 0))))
    (point : ∃ (u : V) (m : ℤ), 0 < m ∧ B u 1 9 4 ≤ -55*m ∧
    ∀ e c a : ℕ, (e=0 ∨ e=3 ∨ e=4 ∨ e=7) → c≤4 → c≤e → 4+e≤9+c → a≤1 →
      (e=4 ∧ a=1 ∨ (¬(4=e ∧ e=c) ∧ a=(c + (if 4%2=1 ∨ e%2=1 then 1 else 0)) % 2)) →
      -(if e≠4 ∧ a=1 then m else 0) ≤ P u 1 9 4 e c a) (hn : n = 256) (data : ((∀ x, ((Finset.univ : Finset (Fin _)).val.countP (G.Adj x) : ℤ) = 120) ∧
  ∀ x y, x ≠ y →
    ((Finset.univ : Finset (Fin _)).val.countP (fun i => G.Adj x i ∧ G.Adj y i) : ℤ) =
    if G.Adj x y then 56 else 56))
    (cl : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → G.Adj i j)
    (hr : ∀ i j, j ∈ R i ↔ j ∈ C ∧ G.Adj i j)
    (rc : C.card = 9) (eo : ∀ i, i ∈ O ↔ i ∉ C)
    (mx : ∀ D : Finset (Fin n), (∀ i ∈ D, ∀ j ∈ D, i ≠ j → G.Adj i j) → D.card ≤ 9)
    (row : ∀ x ∈ O, ∀ u : V, zs (O.erase x) (fun y =>
      P u (1) 9 (R x).card (R y).card (R x ∩ R y).card (if G.Adj x y then 1 else 0)) =
      B u (1) 9 (R x).card) : (∃ f : G ≃g G, ∃ v, f v ≠ v) := by
  have sizes := (nine_sizes z₀) avail cl hr rc eo mx row
  have weak := (nine_edge_tests z₀) avail cl hr rc eo mx row sizes 4 (.inl rfl)
    (fun _ _ _ _ _ => .inl (by decide))
  have distinct (x : Fin n) (hx : x ∈ O) (y : Fin n) (hy : y ∈ O) (ne : x ≠ y) :
      ¬((R x).card = 4 ∧ (R y).card = 4 ∧ (R x ∩ R y).card = 4 ∧ G.Adj x y) := by
    rintro ⟨a,b,c,_⟩
    have t : R x ∩ R y = R x :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have s : R x ∩ R y = R y :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    exact (nine_repeated z₀) point weak sizes data cl hr rc eo mx row x hx y hy ne a (t.symm.trans s)
  have exactPair := (nine_edge_tests z₀) avail cl hr rc eo mx row sizes 5 (.inr rfl)
    (fun x hx y hy ne => .inr (distinct x hx y hy ne))
  apply no_rigid_256_nine_profiles hn G C rc cl R hr (fun x hx => sizes x ((eo x).mpr hx))
  · intro x hx y hy e
    by_contra ne
    have q := (exactPair x ((eo x).mpr hx) y ((eo y).mpr hy) ne).resolve_left
      (fun t => (by decide : (5:ℕ)≠4) t.1)
    apply q.1
    rw [e,Finset.inter_self]
    exact ⟨rfl,rfl⟩
  intro x y hx hy ne
  have q := (exactPair x ((eo x).mpr hx) y ((eo y).mpr hy) ne).resolve_left
    (fun t => (by decide : (5:ℕ)≠4) t.1)
  rw [← q.2]
  by_cases e : G.Adj x y <;> simp [e]

end RecoverTraces

section CertificateData

lemma scan_sound (b : ℕ) (p : ℕ → Bool)
    (h : Nat.rec (motive := fun _ => Bool) true (fun i r => p i && r) b = true)
    (x : ℕ) (a : x < b) : p x = true := by
  induction b with
  | zero => omega
  | succ b ih =>
    change (p b && Nat.rec (motive := fun _ => Bool) true (fun i r => p i && r) b) = true at h
    obtain ⟨e,u⟩ := Bool.and_eq_true _ _ |>.mp h
    by_cases t : x=b
    · exact t.symm ▸ e
    exact ih u (by omega)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
lemma score_dictionary :
    ∃ (E : ((ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) → ℤ → ℤ → ℤ → ℤ → ℤ) (M : ((ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) → ℤ → ℤ → ℤ → ℤ → ℤ) (P : ((ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) → ℤ → ℕ → ℕ → ℕ → ℕ → ℕ → ℤ) (B : ((ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) → ℤ → ℕ → ℕ → ℤ),
    (E = fun (u : ((ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ))) (p w q a : ℤ) =>
      u.1.1 * (1) + u.1.2.1 * (w) + u.1.2.2.1 * (q) +
      u.1.2.2.2.1 * (w*w) + u.1.2.2.2.2 * (w*q) + u.2.1.1 * (q*q) +
      u.2.1.2.1 * (w*(w*w)) + u.2.1.2.2.1 * (w*(w*q)) + u.2.1.2.2.2.1 * (w*(q*q)) +
      u.2.1.2.2.2.2 * (q*(q*q)) + u.2.2.1.1 * (a) + u.2.2.1.2.1 * (a*w) +
      u.2.2.1.2.2.1 * (a*q) + u.2.2.1.2.2.2.1 * (a*(w*w)) + u.2.2.1.2.2.2.2.1 * (a*(w*q)) +
      u.2.2.1.2.2.2.2.2 * (a*(q*q)) + u.2.2.2.1 * (a*(w*(w*q)) + p*(a*w^3)) + u.2.2.2.2.1 * (a*(w*(q*q)) - a*w^3) +
      u.2.2.2.2.2 * (a*(q*(q*q)) + p*(a*w^3))) ∧
    (M = fun (u : ((ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ))) (p r w s : ℤ) =>
      u.1.1 * (256) + u.1.2.1 * (s*r) + u.1.2.2.1 * (s*w) +
      u.1.2.2.2.1 * (256*r) + u.1.2.2.2.2 * (256*w) + u.2.1.1 * (256*r) +
      u.2.1.2.1 * (s * (-p*(r*r*r)+(1+p)*(r*r+r*r+r*r-2*r))) + u.2.1.2.2.1 * (s * (-p*(r*r*w)+(1+p)*(r*w+w*r+r*w-2*w))) + u.2.1.2.2.2.1 * (s * (-p*(r*w*w)+(1+p)*(w*w+w*w+r*r-2*r))) +
      u.2.1.2.2.2.2 * (s * (-p*(w*w*w)+(1+p)*(r*w+r*w+w*r-2*w))) + u.2.2.1.1 * (s) + u.2.2.1.2.1 * (0) +
      u.2.2.1.2.2.1 * (0) + u.2.2.1.2.2.2.1 * (s * (-p*(w*w)+(1+p)*r)) + u.2.2.1.2.2.2.2.1 * (s * (-p*(w*r)+(1+p)*w)) +
      u.2.2.1.2.2.2.2.2 * (s * (-p*(r*r)+(1+p)*r)) + u.2.2.2.1 * (0) + u.2.2.2.2.1 * (0) +
      u.2.2.2.2.2 * (0)) ∧
    (P = fun (u : ((ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ))) (p : ℤ) (r d e c a : ℕ) =>
      E u p (p*((r:ℤ)-2*e)) ((r:ℤ)-2*d-2*e+4*c) (p*(1-2*a))) ∧
    (B = fun (u : ((ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ))) (p : ℤ) (r d : ℕ) =>
      let w := p*((r:ℤ)-2*d)
      let b := 1-p*((r:ℤ)-1)
      M u p r w (16*p) -
        ((d:ℤ) * E u p b ((1+p)*(-p)-p*w) (-p) +
          ((r:ℤ)-d) * E u p b ((1+p)*p-p*w) p) - E u p w r 1) ∧
    (∀ (p : ℤ) (r j : ℕ),
      ((p = -1 ∧ r = 4 ∧ j = 0) ∨
      (p = -1 ∧ r = 5 ∧ j = 0) ∨
      (p = -1 ∧ r = 6 ∧ j = 1) ∨
      (p = -1 ∧ r = 6 ∧ j = 2) ∨
      (p = -1 ∧ r = 7 ∧ j = 0) ∨
      (p = 1 ∧ r = 4 ∧ j = 0) ∨
      (p = 1 ∧ r = 5 ∧ j = 0) ∨
      (p = 1 ∧ r = 6 ∧ j = 0) ∨
      (p = 1 ∧ r = 7 ∧ j = 0) ∨
      (p = 1 ∧ r = 8 ∧ j = 0) ∨
      (p = 1 ∧ r = 9 ∧ j = 3) ∨
      (p = 1 ∧ r = 9 ∧ j = 4) ∨
      (p = 1 ∧ r = 9 ∧ j = 5) ∨
      (p = 1 ∧ r = 10 ∧ j = 0) ∨
      (p = 1 ∧ r = 11 ∧ j = 0) ∨
      (p = 1 ∧ r = 12 ∧ j = 0) ∨
      (p = 1 ∧ r = 13 ∧ j = 0) ∨
      (p = 1 ∧ r = 14 ∧ j = 0) ∨
      (p = 1 ∧ r = 15 ∧ j = 0)) →
    ∃ (U : ℕ → ((ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ))) (F : ℕ → ℤ) (m : ℤ),
    0 < m ∧ (∀ d, 0 ≤ F d) ∧ (j>0 → ∀ d, F d = 0) ∧
    (∀ d, d<r → (j<4 ∨ (d=0 ∨ d=3 ∨ d=4 ∨ d=7)) → B (U d) p r d ≤ (if j=0 then (-1:ℤ) else if j=1 then (4250*(if d=0 then 1 else 0)-241)*m
        else if j=2 then (243-4250*(if d=0 then 1 else 0))*m
        else if j=3 ∧ ¬(d=0 ∨ d=3 ∨ d=4 ∨ d=7) then -1 else 0)) ∧
    (∀ d e c a : ℕ, d<r → e<r → c≤d → c≤e → d+e≤r+c → a≤1 → c+a<r →
      (j<4 ∨ (d=0 ∨ d=3 ∨ d=4 ∨ d=7)) → (j<4 ∨ (e=0 ∨ e=3 ∨ e=4 ∨ e=7)) → (j≠5 ∨ ¬(d=4 ∧ e=4 ∧ c=4 ∧ a=1)) →
      (if 4≤j ∧ (j≠4 ∨ ¬(d=4 ∧ e=4 ∧ a=1)) ∧ (d=e ∧ e=c ∨ a ≠ (c + (if d%2=1 ∨ e%2=1 then 1 else 0)) % 2) then (1:ℤ) else 0) ≤ P (U d) p r d e c a - (if d+1=r then F (c+a) - F e else 0) +
      (P (U e) p r e d c a - (if e+1=r then F (c+a) - F d else 0)))) ∧ (∃ (u : ((ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ))) (m : ℤ), 0 < m ∧ B u 1 9 4 ≤ -55*m ∧
    ∀ e c a : ℕ, (e=0 ∨ e=3 ∨ e=4 ∨ e=7) → c≤4 → c≤e → 4+e≤9+c → a≤1 →
      (e=4 ∧ a=1 ∨ (¬(4=e ∧ e=c) ∧ a=(c + (if 4%2=1 ∨ e%2=1 then 1 else 0)) % 2)) →
      -(if e≠4 ∧ a=1 then m else 0) ≤ P u 1 9 4 e c a) := by
  let E := fun (u : ((ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ))) (p w q a : ℤ) =>
      u.1.1 * (1) + u.1.2.1 * (w) + u.1.2.2.1 * (q) +
      u.1.2.2.2.1 * (w*w) + u.1.2.2.2.2 * (w*q) + u.2.1.1 * (q*q) +
      u.2.1.2.1 * (w*(w*w)) + u.2.1.2.2.1 * (w*(w*q)) + u.2.1.2.2.2.1 * (w*(q*q)) +
      u.2.1.2.2.2.2 * (q*(q*q)) + u.2.2.1.1 * (a) + u.2.2.1.2.1 * (a*w) +
      u.2.2.1.2.2.1 * (a*q) + u.2.2.1.2.2.2.1 * (a*(w*w)) + u.2.2.1.2.2.2.2.1 * (a*(w*q)) +
      u.2.2.1.2.2.2.2.2 * (a*(q*q)) + u.2.2.2.1 * (a*(w*(w*q)) + p*(a*w^3)) + u.2.2.2.2.1 * (a*(w*(q*q)) - a*w^3) +
      u.2.2.2.2.2 * (a*(q*(q*q)) + p*(a*w^3))
  let M := fun (u : ((ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ))) (p r w s : ℤ) =>
      u.1.1 * (256) + u.1.2.1 * (s*r) + u.1.2.2.1 * (s*w) +
      u.1.2.2.2.1 * (256*r) + u.1.2.2.2.2 * (256*w) + u.2.1.1 * (256*r) +
      u.2.1.2.1 * (s * (-p*(r*r*r)+(1+p)*(r*r+r*r+r*r-2*r))) + u.2.1.2.2.1 * (s * (-p*(r*r*w)+(1+p)*(r*w+w*r+r*w-2*w))) + u.2.1.2.2.2.1 * (s * (-p*(r*w*w)+(1+p)*(w*w+w*w+r*r-2*r))) +
      u.2.1.2.2.2.2 * (s * (-p*(w*w*w)+(1+p)*(r*w+r*w+w*r-2*w))) + u.2.2.1.1 * (s) + u.2.2.1.2.1 * (0) +
      u.2.2.1.2.2.1 * (0) + u.2.2.1.2.2.2.1 * (s * (-p*(w*w)+(1+p)*r)) + u.2.2.1.2.2.2.2.1 * (s * (-p*(w*r)+(1+p)*w)) +
      u.2.2.1.2.2.2.2.2 * (s * (-p*(r*r)+(1+p)*r)) + u.2.2.2.1 * (0) + u.2.2.2.2.1 * (0) +
      u.2.2.2.2.2 * (0)
  let P := fun (u : ((ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ))) (p : ℤ) (r d e c a : ℕ) =>
      E u p (p*((r:ℤ)-2*e)) ((r:ℤ)-2*d-2*e+4*c) (p*(1-2*a))
  let B := fun (u : ((ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ))) (p : ℤ) (r d : ℕ) =>
      let w := p*((r:ℤ)-2*d)
      let b := 1-p*((r:ℤ)-1)
      M u p r w (16*p) -
        ((d:ℤ) * E u p b ((1+p)*(-p)-p*w) (-p) +
          ((r:ℤ)-d) * E u p b ((1+p)*p-p*w) p) - E u p w r 1
  let allb := fun (b : ℕ) (test : ℕ → Bool) =>
    Nat.rec (motive := fun _ => Bool) true (fun i b => test i && b) b
  let check := fun (p : ℤ) (r j : ℕ) (U : ℕ → ((ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ))) (F : ℕ → ℤ) (m : ℤ) =>
    allb r (fun d => decide (¬(j<4 ∨ (d=0 ∨ d=3 ∨ d=4 ∨ d=7))) ||
      (decide (B (U d) p r d ≤ (if j=0 then (-1:ℤ) else if j=1 then (4250*(if d=0 then 1 else 0)-241)*m
        else if j=2 then (243-4250*(if d=0 then 1 else 0))*m
        else if j=3 ∧ ¬(d=0 ∨ d=3 ∨ d=4 ∨ d=7) then -1 else 0)) &&
        allb r (fun e => decide (¬(j<4 ∨ (e=0 ∨ e=3 ∨ e=4 ∨ e=7))) ||
          allb (d+1) (fun c => decide (e<c ∨ r+c<d+e) ||
            allb 2 (fun a => decide (r≤c+a ∨ ¬(j≠5 ∨ ¬(d=4 ∧ e=4 ∧ c=4 ∧ a=1))) ||
              decide ((if 4≤j ∧ (j≠4 ∨ ¬(d=4 ∧ e=4 ∧ a=1)) ∧ (d=e ∧ e=c ∨ a ≠ (c + (if d%2=1 ∨ e%2=1 then 1 else 0)) % 2) then (1:ℤ) else 0) ≤ P (U d) p r d e c a - (if d+1=r then F (c+a) - F e else 0) +
      (P (U e) p r e d c a - (if e+1=r then F (c+a) - F d else 0))))))))
  have scan (b : ℕ) (p : ℕ → Bool) (u : allb b p=true) (x : ℕ) (a : x<b) :
      p x=true := scan_sound b p u x a
  have sound (p : ℤ) (r j : ℕ) (U : ℕ → ((ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ))) (F : ℕ → ℤ) (m : ℤ)
      (v : check p r j U F m = true) :
      (∀ d, d<r → (j<4 ∨ (d=0 ∨ d=3 ∨ d=4 ∨ d=7)) → B (U d) p r d ≤ (if j=0 then (-1:ℤ) else if j=1 then (4250*(if d=0 then 1 else 0)-241)*m
        else if j=2 then (243-4250*(if d=0 then 1 else 0))*m
        else if j=3 ∧ ¬(d=0 ∨ d=3 ∨ d=4 ∨ d=7) then -1 else 0)) ∧
    (∀ d e c a : ℕ, d<r → e<r → c≤d → c≤e → d+e≤r+c → a≤1 → c+a<r →
      (j<4 ∨ (d=0 ∨ d=3 ∨ d=4 ∨ d=7)) → (j<4 ∨ (e=0 ∨ e=3 ∨ e=4 ∨ e=7)) → (j≠5 ∨ ¬(d=4 ∧ e=4 ∧ c=4 ∧ a=1)) →
      (if 4≤j ∧ (j≠4 ∨ ¬(d=4 ∧ e=4 ∧ a=1)) ∧ (d=e ∧ e=c ∨ a ≠ (c + (if d%2=1 ∨ e%2=1 then 1 else 0)) % 2) then (1:ℤ) else 0) ≤ P (U d) p r d e c a - (if d+1=r then F (c+a) - F e else 0) +
      (P (U e) p r e d c a - (if e+1=r then F (c+a) - F d else 0))) := by
    unfold check at v
    constructor
    · intro d a b
      have t := scan r _ v d a
      have g := (Bool.or_eq_true _ _ |>.mp t).resolve_left (fun f => of_decide_eq_true f b)
      exact of_decide_eq_true (Bool.and_eq_true _ _ |>.mp g).1
    intro d e c a hd he cd ce v0 ha va b k z
    have t := scan r _ v d hd
    have g := (Bool.or_eq_true _ _ |>.mp t).resolve_left (fun f => of_decide_eq_true f b)
    have i := scan r _ (Bool.and_eq_true _ _ |>.mp g).2 e he
    have o := (Bool.or_eq_true _ _ |>.mp i).resolve_left (fun f => of_decide_eq_true f k)
    have u := scan (d+1) (fun c => decide (e<c ∨ r+c<d+e) ||
            allb 2 (fun a => decide (r≤c+a ∨ ¬(j≠5 ∨ ¬(d=4 ∧ e=4 ∧ c=4 ∧ a=1))) ||
              decide ((if 4≤j ∧ (j≠4 ∨ ¬(d=4 ∧ e=4 ∧ a=1)) ∧ (d=e ∧ e=c ∨ a ≠ (c + (if d%2=1 ∨ e%2=1 then 1 else 0)) % 2) then (1:ℤ) else 0) ≤ P (U d) p r d e c a - (if d+1=r then F (c+a) - F e else 0) +
      (P (U e) p r e d c a - (if e+1=r then F (c+a) - F d else 0))))) o c (by omega)
    have w := (Bool.or_eq_true _ _ |>.mp u).resolve_left
      (fun f => by have := of_decide_eq_true f; omega)
    have q := scan 2 (fun a => decide (r≤c+a ∨ ¬(j≠5 ∨ ¬(d=4 ∧ e=4 ∧ c=4 ∧ a=1))) ||
              decide ((if 4≤j ∧ (j≠4 ∨ ¬(d=4 ∧ e=4 ∧ a=1)) ∧ (d=e ∧ e=c ∨ a ≠ (c + (if d%2=1 ∨ e%2=1 then 1 else 0)) % 2) then (1:ℤ) else 0) ≤ P (U d) p r d e c a - (if d+1=r then F (c+a) - F e else 0) +
      (P (U e) p r e d c a - (if e+1=r then F (c+a) - F d else 0)))) w a (by omega)
    exact of_decide_eq_true ((Bool.or_eq_true _ _ |>.mp q).resolve_left
      (fun f => by have := of_decide_eq_true f; exact this.elim (by omega) (fun y => y z)))
  let zero : ((ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) := ((0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 0), (0, 0, 0))
  refine ⟨E,M,P,B,rfl,rfl,rfl,rfl,?_,?_⟩
  · intro p r j shapes
    rcases shapes with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · let L : List ((ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) := [
    ((-5, 0, 0, 0, 0), (0, 0, 1, 0, 0), (0, 0, 0, 0, 0, 0), (0, 0, 0)),
    ((-3, -23, 0, -4, 0), (0, -1, 0, 0, 0), (0, -87, 0, -58, 15, 0), (7, 0, 0)),
    ((36, 0, 0, -15, 0), (0, -4, 0, -8, 0), (0, 58, 0, 29, 0, 0), (0, -4, 0)),
    ((191, -26, 0, -26, -131), (0, 0, -30, -18, 0), (0, -261, 0, 58, 0, -58), (0, -36, 0))]
      let U := fun i => (Nat.rec (motive := fun _ => List ((ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ))) L (fun _ t => t.tail) i).headD zero
      let F := (fun _ : ℕ => (0:ℤ))
      refine ⟨U,F,1,by decide,fun d => by unfold F; omega,fun _ _ => rfl,sound _ _ _ _ _ _ ?_⟩
      unfold check U F B P E M L zero allb
      decide +kernel
    · let L : List ((ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) := [
    ((-11, 0, 0, 0, 0), (0, 0, 1, 0, 0), (0, 0, 0, 0, 0, 0), (0, 0, 0)),
    ((-648, -193, 0, 58, 0), (0, 13, 0, 0, 3), (0, -268, 1596, -241, 732, 0), (48, 0, 8)),
    ((53, -217, 0, -123, 182), (60, -21, 13, 0, 41), (1151, -29, -489, -486, 316, -78), (5, 8, 90)),
    ((-80, -51, -407, 72, 365), (32, -4, 180, 0, -11), (-1395, 271, 0, 456, 499, 170), (0, -55, -38)),
    ((1690, 0, 0, 0, -401), (-165, 0, 0, 0, -224), (0, -5186, 0, 485, 0, 0), (0, -398, -64))]
      let U := fun i => (Nat.rec (motive := fun _ => List ((ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ))) L (fun _ t => t.tail) i).headD zero
      let F := (fun _ : ℕ => (0:ℤ))
      refine ⟨U,F,1,by decide,fun d => by unfold F; omega,fun _ _ => rfl,sound _ _ _ _ _ _ ?_⟩
      unfold check U F B P E M L zero allb
      decide +kernel
    · let L : List ((ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) := [
    ((6297781155840, 0, 0, 0, 0), (0, 29156394240, 0, 0, 0), (0, 0, 0, 0, 3561019200000, 0), (296751600000, 0, 0)),
    ((1232167034880, 0, 0, 71964759360, 0), (65786123520, 40090314720, 0, 0, -10120942080), (-3409630203168, 0, 0, -895413692376, 0, 744024695544), (48598784604, 210305566188, 0)),
    ((0, 5569717120, -13494589440, 79133760000, -35423297280), (0, 38174450720, -14338001280, 0, 0), (0, -122139901584, -524687224752, 75694498416, -344916633960, -54191427624), (-80853390792, 91604926188, 39566880000)),
    ((0, -71853454080, 0, 39566880000, -3373647360), (0, 37746803520, 1686823680, 0, 0), (0, 0, 0, 0, 108382855248, 0), (27095713812, -27095713812, 0)),
    ((-316535040000, 84005564160, 0, 0, -35423297280), (0, 18565488960, 17711648640, 0, 0), (0, 732839409504, 0, -75694498416, -344916633960, 54191427624), (192780102339, 33869642265, -20321785359)),
    ((0, 0, 0, 831657859756, 776412127736), (0, 167789685154, 134329797994, 0, 0), (0, 408402049220, 0, 1727730043420, 0, 0), (0, 194100321127, 70850675640))]
      let U := fun i => (Nat.rec (motive := fun _ => List ((ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ))) L (fun _ t => t.tail) i).headD zero
      let F := (fun _ : ℕ => (0:ℤ))
      refine ⟨U,F,486197821440,by decide,fun d => by unfold F; omega,fun _ _ => rfl,sound _ _ _ _ _ _ ?_⟩
      unfold check U F B P E M L zero allb
      decide +kernel
    · let L : List ((ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) := [
    ((-17931652079616, 0, 0, 0, 0), (0, 0, 83016907776, 0, 0), (0, 0, 0, 16980731136000, 0, 0), (-1415060928000, 0, 0)),
    ((-9884318244864, 276722092800, 0, 0, -1839877497600), (681605548800, 70048501824, 0, 0, -246391430400), (17903239707600, 0, -3360769704000, 3762812486700, 0, -1432698594300), (-361853066850, -644125235250, 0)),
    ((-664135262208, 780031411200, 0, 1204094716800, 169316064000), (-230601744000, 70048501824, 0, 138673224000, 84658032000), (4871450371200, 1294268280600, 1052682985800, -1195835418600, 847755385500, 303693073500), (293368908300, -246139349250, -132661962000)),
    ((0, 0, 0, 0, 1600919942400), (0, -83016907776, 461827843200, -115300872000, 0), (0, 0, 0, -1826793889200, -229715980200, 0), (152619111450, 151846536750, 0)),
    ((664135262208, 0, 0, -1204094716800, 169316064000), (230601744000, -427685410176, 230913921600, 831414988800, -315571953600), (9742900742400, -83177594200, -960892681400, -2457752359800, 847755385500, -303693073500), (-234270034650, 0, 50615512250)),
    ((0, 0, 0, 5193220482816, 12663885639168), (2550994943616, 3150045565824, 0, 0, -3067470849600), (0, -15253894896300, 0, 0, 529910346600, 12332760712200), (0, -6083468468775, 0))]
      let U := fun i => (Nat.rec (motive := fun _ => List ((ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ))) L (fun _ t => t.tail) i).headD zero
      let F := (fun _ : ℕ => (0:ℤ))
      refine ⟨U,F,1630150189056,by decide,fun d => by unfold F; omega,fun _ _ => rfl,sound _ _ _ _ _ _ ?_⟩
      unfold check U F B P E M L zero allb
      decide +kernel
    · let L : List ((ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) := [
    ((3117, 0, 0, 0, 0), (0, 8, 0, 0, 0), (0, 0, 0, 7290, 0, 0), (-521, 0, 0)),
    ((-7497, 2615, 0, 1686, 0), (0, 170, 0, 0, 0), (17664, -7262, 0, 0, 1279, -1429), (0, -350, 40)),
    ((-684, 0, -1564, 1414, 0), (0, 207, 0, -76, 0), (6710, -432, 906, -1899, 276, 72), (107, -14, 0)),
    ((-1011, -104, -134, 1463, -161), (0, 214, -27, 0, 0), (3071, 1269, 248, -2074, 474, 46), (226, 46, 0)),
    ((-546, 154, 294, 645, -254), (46, 95, -40, -46, 0), (-1795, 1018, -264, 659, 382, 0), (-118, 0, 0)),
    ((-959, 0, 0, 439, 1010), (0, 31, 50, 0, 0), (0, -3707, 0, 0, 595, 160), (-185, -253, 0)),
    ((-4080, 0, 0, 3633, 0), (0, 248, 0, 0, 0), (0, -7881, 0, 0, 0, 1230), (0, -1821, 0))]
      let U := fun i => (Nat.rec (motive := fun _ => List ((ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ))) L (fun _ t => t.tail) i).headD zero
      let F := (fun _ : ℕ => (0:ℤ))
      refine ⟨U,F,1,by decide,fun d => by unfold F; omega,fun _ _ => rfl,sound _ _ _ _ _ _ ?_⟩
      unfold check U F B P E M L zero allb
      decide +kernel
    · let L : List ((ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) := [
    ((-1, 0, 0, 0, 0), (0, 1, 0, 0, 0), (0, 0, 0, 0, 0, 0), (0, 0, 0)),
    ((62, 4, 0, -17, 0), (0, 4, 0, 0, 0), (0, 0, 0, 0, 0, 0), (0, 0, 0)),
    ((36, 0, 0, -9, 0), (0, 3, 0, -2, 0), (0, 7, -13, -5, 5, 0), (0, 0, 1)),
    ((75, 20, 0, 0, 40), (0, 0, -20, 0, 0), (0, -20, 0, 0, -20, 10), (0, 0, 5))]
      let U := fun i => (Nat.rec (motive := fun _ => List ((ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ))) L (fun _ t => t.tail) i).headD zero
      let F := (fun _ : ℕ => (0:ℤ))
      refine ⟨U,F,1,by decide,fun d => by unfold F; omega,fun _ _ => rfl,sound _ _ _ _ _ _ ?_⟩
      unfold check U F B P E M L zero allb
      decide +kernel
    · let L : List ((ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) := [
    ((-1, 0, 0, 0, 0), (0, 1, 0, 0, 0), (0, 0, 0, 0, 0, 0), (0, 0, 0)),
    ((78, 0, 0, -17, 0), (0, 6, 0, 0, 0), (0, 0, 0, 0, 0, 0), (0, 0, 0)),
    ((102, 0, 0, -34, 16), (15, 15, 0, -12, -1), (-97, 43, 66, 6, -21, 10), (0, 0, -3)),
    ((302, -168, 53, -63, -66), (0, 41, 0, -20, 3), (-2, 228, -80, -30, 51, -21), (-13, 0, 0)),
    ((882, -157, 0, 0, 192), (-32, 0, -71, 0, -4), (0, -215, 0, -14, 0, 128), (0, 0, 25))]
      let U := fun i => (Nat.rec (motive := fun _ => List ((ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ))) L (fun _ t => t.tail) i).headD zero
      let F := (fun _ : ℕ => (0:ℤ))
      refine ⟨U,F,1,by decide,fun d => by unfold F; omega,fun _ _ => rfl,sound _ _ _ _ _ _ ?_⟩
      unfold check U F B P E M L zero allb
      decide +kernel
    · let L : List ((ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) := [
    ((0, 0, 0, 0, 0), (0, 1, 0, 0, 0), (0, 0, 0, 0, 0, 0), (0, 0, 0)),
    ((-769, 0, 0, 0, 0), (0, 42, 0, 0, -2), (2584, 972, 0, 222, 0, -588), (0, 124, 0)),
    ((171, -74, 0, -116, -189), (325, 44, 107, -126, -12), (-629, -875, 1598, -36, -862, 567), (135, 27, -104)),
    ((1292, -855, 623, -95, -52), (21, 129, -47, -173, -9), (1557, -624, 701, -191, 50, -95), (-73, -236, -28)),
    ((-1185, -421, 0, 379, -422), (0, 110, -12, -222, 35), (-960, 0, -1907, -358, -629, -9), (-258, 0, 188)),
    ((4593, 0, 0, 0, 73), (-495, 0, 0, 108, -13), (0, 0, 773, -449, 0, 1066), (0, 29, 0))]
      let U := fun i => (Nat.rec (motive := fun _ => List ((ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ))) L (fun _ t => t.tail) i).headD zero
      let F := (fun _ : ℕ => (0:ℤ))
      refine ⟨U,F,1,by decide,fun d => by unfold F; omega,fun _ _ => rfl,sound _ _ _ _ _ _ ?_⟩
      unfold check U F B P E M L zero allb
      decide +kernel
    · let L : List ((ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) := [
    ((-1, 0, 0, 505, 0), (0, 5993, 0, 0, 0), (0, 10327, 0, 0, 0, 0), (2927, 0, 0)),
    ((16445, 0, 0, -2231, 0), (0, 2170, 0, 0, -1), (22096, 0, -10663, 2363, 0, -637), (811, -326, 0)),
    ((6320, 5612, 2058, -1562, -1286), (701, -390, 105, 0, -78), (1857, -1987, 2656, 2431, -3161, 981), (279, 850, -392)),
    ((6955, -6428, -1336, -503, 1603), (0, 174, -267, 0, 0), (1288, 0, -3131, -1381, 3131, 93), (0, -93, 0)),
    ((-4781, -2625, -2112, 1065, -1203), (468, 93, 115, -295, 173), (4935, 3723, 0, -2504, 325, 374), (-469, -388, 173)),
    ((-29450, -4971, 0, 3577, -1387), (5001, 795, 0, -1165, 323), (14630, -16410, 574, -4863, -3262, 4721), (-176, 0, 743)),
    ((-29433, -3043, 54234, -3685, 0), (29997, 2942, 0, 0, 3112), (0, -50105, 37174, -8593, 0, 33871), (0, 0, 4180))]
      let U := fun i => (Nat.rec (motive := fun _ => List ((ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ))) L (fun _ t => t.tail) i).headD zero
      let F := (fun i : ℕ => (((Nat.rec (motive := fun _ => List ℕ) [84851, 198395, 84851, 0, 84851, 169702, 84851] (fun _ t => t.tail) i).headD 0 : ℕ) : ℤ))
      refine ⟨U,F,1,by decide,fun d => by unfold F; omega,by omega,sound _ _ _ _ _ _ ?_⟩
      unfold check U F B P E M L zero allb
      decide +kernel
    · let L : List ((ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) := [
    ((-86871, -95104, 0, 25295, 0), (0, 57008, 0, 0, 0), (0, 0, 0, 0, 0, 0), (29257, 0, 0)),
    ((-10700, 52075, 20887, 0, 0), (0, 0, 0, 0, 0), (-29301, 79159, 0, 0, 0, 12083), (0, -187, -988)),
    ((1303, 14853, 8469, -791, 0), (2260, -745, 0, 0, -377), (0, 6876, -615, 3360, 8764, 2591), (-1408, -407, -269)),
    ((7643, 724, 0, -1823, 1741), (0, -181, -870, 0, 0), (-422, -2437, 922, 3480, 1861, 166), (-1161, -83, 0)),
    ((349, -5616, 0, 625, 2431), (0, 180, -1215, 0, 0), (0, 563, 0, -211, -330, 0), (-65, -83, 0)),
    ((-14039, 0, 10122, 3600, 920), (727, 0, -1250, -364, 0), (0, -13898, 0, -3374, 1040, 562), (1341, -447, 0)),
    ((-20594, -85506, 58984, 2040, -31779), (38192, 5527, 0, 0, 6365), (6754, -159611, 51040, -3782, -23015, 37860), (0, -4114, 5021)),
    ((-21148, -43699, 0, 0, -101663), (26637, 19667, 0, 0, 19927), (-143462, -275821, -8589, 0, -125413, 7269), (0, -37244, 0))]
      let U := fun i => (Nat.rec (motive := fun _ => List ((ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ))) L (fun _ t => t.tail) i).headD zero
      let F := (fun i : ℕ => (((Nat.rec (motive := fun _ => List ℕ) [312165, 938624, 312165, 0, 49663, 339835, 580344, 312165] (fun _ t => t.tail) i).headD 0 : ℕ) : ℤ))
      refine ⟨U,F,1,by decide,fun d => by unfold F; omega,by omega,sound _ _ _ _ _ _ ?_⟩
      unfold check U F B P E M L zero allb
      decide +kernel
    · let L : List ((ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) := [
    ((0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 0), (0, 0, 0)),
    ((0, 0, 0, -104286888738003963073782667668095908520, 0), (23418560926752570587270505496545438120, 25887144233354394759704508323982228800, 0, 0, 0), (66575425717989865214622425237619079728, 0, 0, -82590566470279122942044731344681275760, 0, 0), (0, 2690685162948317101153973210116689192, 166026691568006314731578275958389536)),
    ((0, -48743492767897152548289362625049903200, 0, -91071195363772913443932734348953252540, -22072096514712110872060330412634542592), (72132765252538149164271843831500809020, 33092505711418326452717726958773078198, 12485550418681306180546698622919157636, -19766771768258412658440708462100353306, 0), (0, 0, 0, -72417866831503634702438291764448772120, 52470668476593122918905236355490036376, 0), (-952787348042430328970742222705198729, -7209136384959228056953720002580563657, 622972555736148410455793435593457385)),
    ((146707175130768963935170732343926531008, -78245717938238162369883279945108393180, -13137973748333618993008199544633619932, -27646775766786824101999393227859541670, -36500627518100836552650676022864834724), (49334922460183617813107852062736108130, 10482634483367750081131279846918501611, 18277747079782826829285749175881456511, -11793877773904615625190226802055926655, -1993327019781395848219595950938332595), (-79689894882371759552036719830868264752, -158814761308303943320539425465016324348, 3775447749491699856805335413164742244, 40223953913129451503913050202631861638, -16771951895516341190883426529689345036, 6055263308660728314544745763835622718), (9822252816940737392050717682845364151, 2632675276603014207664141964244235149, -1993327019781395848219595950938332595)),
    ((89026021387297731630703685515173193356, -92309813309938619950643022703219270134, -19768269971802425078138766882199542, -337991850371839068101801362758803432, -1546018468213642497555410132706290544), (9800550754123219776970630851117594060, 3621783773012727388041138550804880210, 1565786738185444922633548899588490086, -9800550754123219776970630851117594060, 0), (-104104845167883547324292571887794981764, 99610516883728407761903036576627883018, 9262333883556068561339012211084311610, 9158276934106101829224966160428632604, -9224387529989516350387319277005345496, -4626002296384410055883737915182567744), (-37946353566552210951692934078966114, 4626002296384410055883737915182567744, 0)),
    ((0, -198814404875632685837698947714453156768, 0, 11061972785375541753860571077490587576, -2016863805908944432320650682799813704), (-1827242674997636384092247047364263680, 10376373016405358958634608332133789344, -1075173130518340562790169582612767384, -17773858833248803169849014654870924440, 0), (257799395676478308520198161825104796720, -12323594820084916765663873634197803552, -12926397141113969022896456970000234912, -63102825120399428708668100867833470060, -9695232867684818285152559827098868656, 12599310375509993448762121718935898124), (4172854948819754607274378243088412576, -3347305782741173336994645888570762636, 0)),
    ((-446436867175018152361251483819133258920, 61644663221868989044528499879772303684, 58246338703552828062397612907507484084, 76838966798332813752031768100395185588, -37154840830025529922902780913546739856), (9754169996073540942077354329384869444, 7576141422404635045621099246382474340, -16300717025206551426475319651951635020, -37205798699236982007805105699084149648, 0), (361976964929795837212773108154891131240, -165521423877416775199924246029114225756, 8534262317452626884270324021405608068, -55700292002880491419082579752232839320, -17426165207441034561135531420371250168, 53033829147596430440640460628285354856), (-4200927774778363952760982166881818900, -22779245648729352174950736932783987844, 0)),
    ((-467980796837750752870958482552480800240, 0, 0, 115053902312207909925890733076309412980, -192915473280700965438600888632480322216), (87425225609929173770365655393435795700, 29824356676345944622807858863561653636, 0, -52271609617704531003769541197193724540, 6317183473839426592454709048146150760), (672751761315050961971173336955910075360, -1078283909004264954129905700707443281120, 0, 0, -118372708289395731647635321864355743248, 159557990862467322934637499224936604720), (0, -56796606988715180948279299575332015016, 0)),
    ((0, -2006507009541309732835268607226982782404, 106634677948582843618809675690208382820, 311343416364876184269242259970678937252, 0), (1410532623257217247893343197180126148092, 275326289378744780796563409834200786852, 0, 0, 260378405635009958924585334764477122332), (0, -3146751871135066959758428147843637695824, 0, 0, -118191790462447297253932322955307865352, 1441617334778130415212501521279231817960), (0, 0, 270624588285670426035274632113701473336))]
      let U := fun i => (Nat.rec (motive := fun _ => List ((ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ))) L (fun _ t => t.tail) i).headD zero
      let F := (fun _ : ℕ => (0:ℤ))
      refine ⟨U,F,118906497606498049969498885707901929024000,by decide,fun d => by unfold F; omega,fun _ _ => rfl,sound _ _ _ _ _ _ ?_⟩
      unfold check U F B P E M L zero allb
      decide +kernel
    · let L : List ((ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) := [
    ((0, 0, 0, 10723991726855680, 0), (0, 9074146845800960, 0, 0, 0), (0, 0, 0, 0, 0, 0), (0, 0, 0)),
    ((0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 0), (0, 0, 0)),
    ((0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 0), (0, 0, 0)),
    ((-2096659991527858080, 4849524282761674008, 401891588943883416, -500246188894411970, 459296300561369180), (1413129524118520670, -225591943483273177, 587184295673431071, 110344896614685985, -273295297665793655), (-4426200631255737600, -1024708688536612800, 0, -825308887934608770, -40304702391645580, 2034134728553816630), (772387527441588975, 518322841216067545, -455190695802076535)),
    ((1728946654427879040, -859433672959472886, -554033624037354426, -127454512722211560, 0), (-195248531925043800, 76470822867078366, -420406008835589574, 312181287869797080, 38977585314917760), (1366603096028120160, 0, -1768742413038820800, -594473749803717840, 794302780165876800, 124355116018706160), (0, -7422360073952880, 38977585314917760)),
    ((0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 0), (0, 0, 0)),
    ((0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 0), (0, 0, 0)),
    ((0, 0, 0, 632757139815244500, 0), (4470162950846790540, 0, -696517399888205364, 0, 865691741209336020), (0, 0, 0, -1024178701239012060, -3399229251710139960, 3573741246796560420), (-1121823507022623300, 0, 894271119894083820)),
    ((0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 0), (0, 0, 0))]
      let U := fun i => (Nat.rec (motive := fun _ => List ((ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ))) L (fun _ t => t.tail) i).headD zero
      let F := (fun _ : ℕ => (0:ℤ))
      refine ⟨U,F,14967392760928419840,by decide,fun d => by unfold F; omega,fun _ _ => rfl,sound _ _ _ _ _ _ ?_⟩
      unfold check U F B P E M L zero allb
      decide +kernel
    · let L : List ((ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) := [
    ((0, 0, 0, 463875115048800, 0), (0, 392509712733600, 0, 0, 0), (0, 0, 0, 0, 0, 0), (0, 0, 0)),
    ((0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 0), (0, 0, 0)),
    ((0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 0), (0, 0, 0)),
    ((-139848571298478150, 215549049814574250, 0, -25889081945811436, 15600893593339908), (75341533670817750, -10214287473596513, 28879070985613989, 3158164679721975, -11875717154326725), (0, -60316694849224800, 0, -49973986258215075, 4621594541989950, 92685227133377025), (36660189319766775, 23229050514216750, -21991762932506325)),
    ((241240373108725950, -70497040166186600, 22831238612873250, -13606403123833718, -1256175937739688), (-14190878019200400, 4719802632167968, -21575062675133562, 14190878019200400, 0), (-31911414117912000, -33422257347035550, -124793617432399650, -28541144538298875, 40493235947569650, 9574434518416425), (0, 541611259763175, 3372015259393200)),
    ((0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 0), (0, 0, 0)),
    ((0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 0), (0, 0, 0)),
    ((0, 0, 0, 31179716138050200, 0), (210933984503377800, 0, -34819989105326040, 0, 41929572129391800), (0, 0, 0, -38787015278787825, -143412842999814150, 173035788040730475), (-52630253910822525, 0, 43107312456477675)),
    ((0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 0), (0, 0, 0))]
      let U := fun i => (Nat.rec (motive := fun _ => List ((ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ))) L (fun _ t => t.tail) i).headD zero
      let F := (fun _ : ℕ => (0:ℤ))
      refine ⟨U,F,647426929803494400,by decide,fun d => by unfold F; omega,fun _ _ => rfl,sound _ _ _ _ _ _ ?_⟩
      unfold check U F B P E M L zero allb
      decide +kernel
    · let L : List ((ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) := [
    ((-38, 0, 0, 5, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 0), (0, 0, 0)),
    ((9, 0, 0, 0, 0), (0, 1, 0, 0, 0), (0, 0, 0, 0, 0, 0), (0, 0, 0)),
    ((14, 487, 0, -48, 0), (4, 1, 0, 0, 0), (0, 0, -164, 38, 0, 0), (-2, 0, 0)),
    ((1674, 183, 96, -190, -75), (0, 19, 15, -1, 0), (112, -159, 0, 37, -42, -11), (9, 10, -3)),
    ((1493, -378, 151, -99, -101), (-28, 20, 13, 14, 0), (-52, 0, 32, 24, -35, -31), (10, 15, 0)),
    ((700, -689, -186, 0, 6), (55, 23, 6, -13, 0), (96, 35, -186, -41, 92, 56), (-7, -13, 0)),
    ((-561, -364, -221, 110, -143), (88, 13, 25, -10, 1), (172, -13, 0, -91, -72, 92), (0, -10, 1)),
    ((-1872, 185, 776, 472, -653), (444, 57, -57, -179, 0), (176, -1033, 1325, 115, -660, 445), (-84, -177, 0)),
    ((1991, -2276, 0, 402, -922), (1489, 203, 0, -137, 158), (2006, -5482, 417, -121, -891, 1595), (0, -81, 193)),
    ((3032, 0, 0, 1195, 0), (3474, 645, 0, 0, 722), (0, -5823, 1902, 349, -1045, 3312), (0, 0, 743))]
      let U := fun i => (Nat.rec (motive := fun _ => List ((ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ))) L (fun _ t => t.tail) i).headD zero
      let F := (fun _ : ℕ => (0:ℤ))
      refine ⟨U,F,1,by decide,fun d => by unfold F; omega,fun _ _ => rfl,sound _ _ _ _ _ _ ?_⟩
      unfold check U F B P E M L zero allb
      decide +kernel
    · let L : List ((ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) := [
    ((-30, 0, 0, 4, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 0), (0, 0, 0)),
    ((12, 0, 0, 0, 0), (0, 1, 0, 0, 0), (0, 0, 0, 0, 0, 0), (0, 0, 0)),
    ((3, 0, 0, 1, 0), (0, 1, 0, 0, 0), (0, 0, 0, 0, 0, 0), (0, 0, 0)),
    ((450, 36, -49, -23, 0), (1, 18, 7, 0, 0), (0, 0, -27, 21, -1, 0), (0, 2, 0)),
    ((1366, -37, 6, -146, 0), (0, 21, -1, 0, 0), (5, 112, -8, -52, -5, 7), (3, -2, 0)),
    ((1077, -570, 23, -20, -32), (-3, 23, 9, 3, 0), (50, -39, 4, -16, -9, 0), (5, 0, 0)),
    ((-140, -560, -33, 121, -22), (12, 19, 10, -4, 0), (-49, 0, 0, 5, 0, 10), (0, -6, 0)),
    ((-661, 0, 613, 205, -136), (178, 8, -23, -59, 0), (741, -117, 753, -5, -141, 171), (-40, -62, 0)),
    ((-1054, -257, 621, 627, -402), (534, 26, -51, -65, 49), (97, -489, 1054, 0, -677, 501), (-17, -53, 51)),
    ((1681, -654, -1034, 1424, -865), (1068, 177, 0, 0, 238), (0, -197, 120, -20, -1594, 1092), (0, -59, 232)),
    ((8806, 0, 0, 811, 0), (1648, 329, 0, 0, 321), (0, -1165, 1496, 0, 0, 2538), (0, 0, 440))]
      let U := fun i => (Nat.rec (motive := fun _ => List ((ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ))) L (fun _ t => t.tail) i).headD zero
      let F := (fun _ : ℕ => (0:ℤ))
      refine ⟨U,F,1,by decide,fun d => by unfold F; omega,fun _ _ => rfl,sound _ _ _ _ _ _ ?_⟩
      unfold check U F B P E M L zero allb
      decide +kernel
    · let L : List ((ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) := [
    ((-50, 0, 0, 7, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 0), (0, 0, 0)),
    ((14, 0, 0, 0, 0), (0, 1, 0, 0, 0), (0, 0, 0, 0, 0, 0), (0, 0, 0)),
    ((10, 0, 0, 2, 0), (0, 2, 0, 0, 0), (0, 0, 0, 0, 0, 0), (0, 0, 0)),
    ((2, 1246, 0, 0, 0), (0, 0, 19, -2, -1), (-170, 95, -355, 187, 87, 32), (-4, 0, 0)),
    ((1879, 599, 17, -314, 0), (45, 33, 14, 0, 1), (0, 0, 14, -65, 0, 69), (11, 0, 0)),
    ((2403, -463, 101, -176, -49), (-57, 29, -1, 29, 0), (106, 0, 172, -28, -122, -34), (18, 17, 0)),
    ((1089, -1167, 136, 102, -123), (106, 35, -2, -2, 5), (-62, -81, 136, -48, -158, 107), (-2, -14, 5)),
    ((-1310, -434, 393, 430, -195), (235, 9, -25, -44, 2), (306, -154, 244, -100, -315, 200), (0, -50, 2)),
    ((-2191, 0, 291, 921, -264), (557, -12, -38, -67, 25), (595, -154, 225, -433, -634, 510), (0, -78, 25)),
    ((22, -407, 323, 2542, -22), (882, 0, -210, -315, 6), (1425, 0, 1186, -722, -1457, 780), (0, -311, 6)),
    ((13555, -5418, 0, 3497, -620), (1465, 53, 0, 0, 197), (0, 0, 0, -2176, -1669, 2334), (0, -286, 265)),
    ((22630, 0, -4154, 3935, 0), (276, 365, 0, 0, 210), (-3503, 0, 0, 0, 0, 4475), (0, 0, 871))]
      let U := fun i => (Nat.rec (motive := fun _ => List ((ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ))) L (fun _ t => t.tail) i).headD zero
      let F := (fun _ : ℕ => (0:ℤ))
      refine ⟨U,F,1,by decide,fun d => by unfold F; omega,fun _ _ => rfl,sound _ _ _ _ _ _ ?_⟩
      unfold check U F B P E M L zero allb
      decide +kernel
    · let L : List ((ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) := [
    ((-40, 0, 0, 6, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 0), (0, 0, 0)),
    ((15, 0, 0, 0, 0), (0, 1, 0, 0, 0), (0, 0, 0, 0, 0, 0), (0, 0, 0)),
    ((-11, 0, 0, 8, 0), (14, 0, 0, 0, 0), (0, 0, 0, 0, 0, 16), (0, 0, 0)),
    ((7, 0, 0, 0, 0), (150, 3, 0, 0, 2), (211, 603, -183, 0, 0, 130), (-2, 10, 0)),
    ((196, 0, -89, 63, -69), (81, 6, 12, 0, 0), (-787, 779, 0, 0, 63, 80), (-15, 0, 0)),
    ((1358, -1907, -1843, 191, 698), (474, 65, 117, 43, -14), (-522, -1392, -1742, 185, 719, 476), (99, 42, -14)),
    ((1225, -3315, 2892, 488, -1322), (1068, 91, -92, -100, 65), (-309, -2717, 2948, 438, -1379, 1069), (-91, -101, 65)),
    ((1616, -974, 772, 115, -46), (54, 20, -28, -25, 0), (1289, -390, 695, 0, -102, 54), (-7, -26, 0)),
    ((-1009, -134, 195, 189, 36), (22, 0, 0, 0, 1), (203, 0, 0, 0, 52, 9), (12, 0, 2)),
    ((-1885, 0, 187, 328, 0), (14, 0, 18, 0, 1), (-386, 0, 0, -10, 119, 0), (19, -11, 0)),
    ((-651, -526, 0, 625, -21), (0, -1, 20, 0, 0), (-2671, 0, 0, -127, 0, 0), (54, -27, 0)),
    ((3001, 0, 182, 1336, -478), (0, 0, 0, 0, 23), (0, 0, -86, -411, -335, 265), (131, -161, 0)),
    ((18057, 0, 0, 3028, 0), (704, 51, 0, 0, 0), (0, 0, 0, -1495, 0, 3028), (1669, -76, 0))]
      let U := fun i => (Nat.rec (motive := fun _ => List ((ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ))) L (fun _ t => t.tail) i).headD zero
      let F := (fun _ : ℕ => (0:ℤ))
      refine ⟨U,F,1,by decide,fun d => by unfold F; omega,fun _ _ => rfl,sound _ _ _ _ _ _ ?_⟩
      unfold check U F B P E M L zero allb
      decide +kernel
    · let L : List ((ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) := [
    ((18, 0, 0, 0, 0), (0, 1, 0, 0, 0), (0, 0, 0, 0, 0, 0), (0, 0, 0)),
    ((-27, 0, 0, 7, 0), (0, 1, 0, 0, 0), (0, 0, 0, 0, 0, 0), (0, 0, 0)),
    ((-104, 0, 0, 17, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 0), (0, 0, 0)),
    ((-219, 0, 0, 35, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 0), (0, 0, 0)),
    ((12, -232, 0, 63, 0), (0, 5, 0, 0, 0), (0, 0, 0, 0, 0, 0), (0, 0, 0)),
    ((2793, -3847, 0, 639, 0), (27, 68, 3, 0, 0), (-61, 2674, 267, -437, 146, 0), (-51, 7, 0)),
    ((4752, -31318, -1393, 5262, 0), (8913, 659, 348, -258, 0), (0, -28207, -1233, 4554, -34, 8900), (325, -251, 0)),
    ((2021, -2199, 0, 332, 22), (0, 42, -5, -7, 0), (0, -5, 0, 0, -72, 0), (1, 0, 0)),
    ((415, -632, 0, 110, 0), (0, 13, 0, 0, 0), (0, 0, 0, 0, 0, 0), (0, 0, 0)),
    ((-408, -175, 0, 108, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 0), (0, 0, 0)),
    ((-290, -44, 0, 57, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 0), (0, 0, 0)),
    ((-219, 0, 0, 35, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 0), (0, 0, 0)),
    ((-235, 0, 0, 38, 0), (0, -1, 0, 0, 0), (0, 0, 0, 0, 0, 0), (0, 0, 0)),
    ((1946, 0, 0, 680, 0), (181, 1, 0, 0, 0), (0, 0, 0, 0, 0, 11), (0, -217, 0))]
      let U := fun i => (Nat.rec (motive := fun _ => List ((ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ))) L (fun _ t => t.tail) i).headD zero
      let F := (fun _ : ℕ => (0:ℤ))
      refine ⟨U,F,1,by decide,fun d => by unfold F; omega,fun _ _ => rfl,sound _ _ _ _ _ _ ?_⟩
      unfold check U F B P E M L zero allb
      decide +kernel
    · let L : List ((ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) := [
    ((-14, 0, 0, 3, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 0), (0, 0, 0)),
    ((-29, 0, 0, 6, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 0), (0, 0, 0)),
    ((-45, 0, 0, 9, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 0), (0, 0, 0)),
    ((-67, 0, 0, 13, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 0), (0, 0, 0)),
    ((-106, -14, 0, 25, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 0), (0, 0, 0)),
    ((7, -228, 0, 76, 0), (0, 2, 0, 0, 0), (0, 0, 0, 0, 0, 0), (0, 0, 0)),
    ((242, -1341, 0, 415, 0), (0, 39, 0, 0, 0), (0, 0, 0, 0, 0, 0), (0, 0, 0)),
    ((28674, -34987, 0, 6593, 0), (0, 726, 0, 0, 0), (0, 0, 0, 0, 0, 0), (0, 0, 0)),
    ((390, -520, 0, 105, 0), (0, 10, 0, 0, 0), (0, 0, 0, 0, 0, 0), (0, 0, 0)),
    ((-38, -163, 0, 62, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 0), (0, 0, 0)),
    ((-130, -40, 0, 38, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 0), (0, 0, 0)),
    ((-79, -14, 0, 20, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 0), (0, 0, 0)),
    ((-67, 0, 0, 13, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 0), (0, 0, 0)),
    ((-45, 0, 0, 9, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 0), (0, 0, 0)),
    ((-34, 0, 0, 7, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 0), (0, 0, 0))]
      let U := fun i => (Nat.rec (motive := fun _ => List ((ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ))) L (fun _ t => t.tail) i).headD zero
      let F := (fun _ : ℕ => (0:ℤ))
      refine ⟨U,F,1,by decide,fun d => by unfold F; omega,fun _ _ => rfl,sound _ _ _ _ _ _ ?_⟩
      unfold check U F B P E M L zero allb
      decide +kernel
  · let u : ((ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) := ((956572, 0, 0, -842743, -100418), (51917, -76106, 68084, -57306, 0), (-998688, 0, -99564, 963792, 0, 0), (67230, -5389, 0))
    let m : ℤ := 19944960
    refine ⟨u,m,by unfold m; decide +kernel,by unfold B E M u m; decide +kernel,?_⟩
    let check4 := fun (e c a : ℕ) => decide (¬(e=0 ∨ e=3 ∨ e=4 ∨ e=7) ∨ e<c ∨ 9+c<4+e ∨
      ¬(e=4 ∧ a=1 ∨ (¬(4=e ∧ e=c) ∧ a=(c + (if 4%2=1 ∨ e%2=1 then 1 else 0)) % 2)) ∨
      -(if e≠4 ∧ a=1 then m else 0) ≤ P u 1 9 4 e c a)
    have v : allb 8 (fun e => allb 5 (fun c => allb 2 (check4 e c))) = true := by
      unfold allb check4 P E u m
      decide +kernel
    intro e c a he hc ce le ha eg
    have z := scan 8 (fun e => allb 5 (fun c => allb 2 (check4 e c))) v e (by omega)
    have w := scan 5 (fun c => allb 2 (check4 e c)) z c (by omega)
    have y := scan 2 (check4 e c) w a (by omega)
    simp only [check4,decide_eq_true_eq] at y
    exact (((y.resolve_left (not_not.mpr he)).resolve_left (by omega)).resolve_left
      (by omega)).resolve_left (not_not.mpr eg)

end CertificateData

section OrderArithmetic

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
lemma order_arithmetic (k l m : ℤ) (hk : 0 < k) (h : k < 128)
    (hl : 0 ≤ l) (hu : l < k-1) (hm : 0 < m) (mu : m < k)
    (row : k*(k-l-1) = (255-k)*m)
    (edge : ∃ q v r, (0 ≤ q ∧ q ≤ l ∧
  l*q + (k-l-1)*v = (l-1)*l ∧
  l*q + 2*(k-l-1)*v + ((256 : ℤ)-2-2*k+2*1+l)*r = (k-2)*l ∧
  l*q^2 + 2*(k-l-1)*v^2 + ((256 : ℤ)-2-2*k+2*1+l)*r^2 + 2*l^2 =
    (k-m)*l + (l-m)*l*q + m*l^2))
    (nonedge : ∃ q v r, (0 ≤ q ∧ q ≤ m ∧
  m*q + (k-m-0)*v = (l-0)*m ∧
  m*q + 2*(k-m-0)*v + ((256 : ℤ)-2-2*k+2*0+m)*r = (k-2)*m ∧
  m*q^2 + 2*(k-m-0)*v^2 + ((256 : ℤ)-2-2*k+2*0+m)*r^2 + 2*m^2 =
    (k-m)*m + (l-m)*m*q + m*m^2)) :
    (k = 30 ∧ l = 14 ∧ m = 2) ∨ (k = 119 ∧ l = 54 ∧ m = 56) ∨
    (k = 120 ∧ l = 56 ∧ m = 56) := by
  let allb := fun (b : ℕ) (p : ℕ → Bool) =>
    Nat.rec (motive := fun _ => Bool) true (fun i r => p i && r) b
  let bad := fun (K L M e p : ℤ) (Q : ℕ) =>
    let q := (Q : ℤ)
    let d := K-p-e
    let z := 254-2*K+2*e+p
    let v := ((L-e)*p-p*q)/d
    let r := ((K-2)*p-p*q-2*d*v)/z
    decide (p*q+d*v ≠ (L-e)*p ∨ p*q+2*d*v+z*r ≠ (K-2)*p ∨
      p*q^2+2*d*v^2+z*r^2+2*p^2 ≠ (K-M)*p+(L-M)*p*q+M*p^2)
  let check := fun (K L : ℤ) =>
    let M := (K*(K-L-1))/(255-K)
    decide (K*(K-L-1) ≠ (255-K)*M ∨ M ≤ 0 ∨ K ≤ M ∨
      (K=30 ∧ L=14 ∧ M=2) ∨ (K=119 ∧ L=54 ∧ M=56) ∨ (K=120 ∧ L=56 ∧ M=56)) ||
      allb (M.toNat+1) (bad K L M 0 M) || allb (L.toNat+1) (bad K L M 1 L)
  have verified : allb 128 (fun i => allb (i-1) (fun j => check i j)) = true := by
    unfold allb check bad
    decide +kernel
  have matchP (p e : ℤ) (d : k-p-e ≠ 0) (z : 254-2*k+2*e+p ≠ 0)
      (data : ∃ q v r, (0 ≤ q ∧ q ≤ p ∧
  p*q + (k-p-e)*v = (l-e)*p ∧
  p*q + 2*(k-p-e)*v + ((256 : ℤ)-2-2*k+2*e+p)*r = (k-2)*p ∧
  p*q^2 + 2*(k-p-e)*v^2 + ((256 : ℤ)-2-2*k+2*e+p)*r^2 + 2*p^2 =
    (k-m)*p + (l-m)*p*q + m*p^2)) :
      allb (p.toNat+1) (bad k l m e p) ≠ true := by
    obtain ⟨q,v,r,hq,uq,A,B,C⟩ := data
    rw [show (256 : ℤ)-2=254 by rfl] at B C
    intro w
    have g := scan_sound (p.toNat+1) (bad k l m e p) w q.toNat (by omega)
    have u : ((l-e)*p-p*q)/(k-p-e) = v := by
      rw [show (l-e)*p-p*q=(k-p-e)*v by omega,Int.mul_ediv_cancel_left _ d]
    have t : ((k-2)*p-p*q-2*(k-p-e)*v)/(254-2*k+2*e+p) = r := by
      rw [show (k-2)*p-p*q-2*(k-p-e)*v=(254-2*k+2*e+p)*r by omega,
        Int.mul_ediv_cancel_left _ z]
    simp only [bad,Int.toNat_of_nonneg hq,u,t,decide_eq_true_eq] at g
    rcases g with a | a | a
    · exact a A
    · exact a B
    · exact a C
  have g := scan_sound 128 (fun i => allb (i-1) (fun j => check i j)) verified k.toNat (by omega)
  have e := scan_sound (k.toNat-1) (fun j => check k.toNat j) g l.toNat (by omega)
  rw [Int.toNat_of_nonneg (by omega : 0 ≤ k),Int.toNat_of_nonneg hl] at e
  have val : (k*(k-l-1))/(255-k) = m := by
    rw [row,Int.mul_ediv_cancel_left _ (by omega : 255-k ≠ 0)]
  simp only [check,val,Bool.or_eq_true,decide_eq_true_eq] at e
  rcases e with (g | g) | g
  · rcases g with g | g | g | g
    · exact False.elim (g row)
    · omega
    · omega
    · exact g
  · exact False.elim (matchP m 0 (by omega) (by omega) nonedge g)
  · exact False.elim (matchP l 1 (by omega) (by omega) edge g)

end OrderArithmetic

section SparseSide

open scoped Classical

variable {n : ℕ} {zs : Finset (Fin n) → (Fin n → ℤ) → ℤ}
  (z₀ : zs = fun C f => ((List.finRange n).map fun i => if i ∈ C then f i else 0).sum)

variable {G : SimpleGraph (Fin n)} {k l m : ℤ} {A : Fin n → Fin n → ℤ}

include z₀ in
lemma strict_intersection (ha : ∀ x i, A x i = if G.Adj x i then 1 else 0)
    (d : ((∀ x, ((Finset.univ : Finset (Fin _)).val.countP (G.Adj x) : ℤ) = k) ∧
  ∀ x y, x ≠ y →
    ((Finset.univ : Finset (Fin _)).val.countP (fun i => G.Adj x i ∧ G.Adj y i) : ℤ) =
    if G.Adj x y then l else m)) (rig : ¬(∃ f : G ≃g G, ∃ v, f v ≠ v))
    {x y : Fin n} (xy : x ≠ y) {p : ℤ}
    (ep : zs Finset.univ (fun i => A x i * A y i) = p) : p + A x y < k := by
  let f := fun i => A x i + A y i - 2*(A x i * A y i) -
    A x y * (if i=x then 1 else 0) - A x y * (if i=y then 1 else 0)
  have a (z : Fin n) : A z z = 0 := by simp [ha]
  have pos (i : Fin n) (_ : i ∈ Finset.univ) : 0 ≤ f i := by
    unfold f
    by_cases ix : i=x
    · subst i
      rw [a,entry_symm ha y x,if_pos rfl,if_neg xy]
      omega
    by_cases iy : i=y
    · subst i
      rw [a,if_pos rfl,if_neg (Ne.symm xy)]
      omega
    rw [if_neg ix,if_neg iy]
    rcases entry_binary ha x i with g | g <;> rcases entry_binary ha y i with t | t <;>
      rw [g,t] <;> omega
  have s := (zpos z₀) f pos
  have z : zs Finset.univ f = k + k - 2*p - A x y - A x y := by
    simp only [f,(zsub z₀),(zadd z₀),(zl z₀),(row_data z₀) ha d,ep,total_delta (zu z₀),Int.mul_one]
  by_contra h
  have t := (ztight z₀) f pos (by omega)
  apply rig
  apply twin_motion xy
  intro i ix iy
  have e := t i (Finset.mem_univ _)
  unfold f at e
  rw [if_neg ix,if_neg iy,ha x i,ha y i] at e
  by_cases g : G.Adj x i <;> by_cases b : G.Adj y i <;> simp [g,b] at e ⊢

include z₀ in
lemma degree_relation (ha : ∀ x i, A x i = if G.Adj x i then 1 else 0)
    (d : ((∀ x, ((Finset.univ : Finset (Fin _)).val.countP (G.Adj x) : ℤ) = k) ∧
  ∀ x y, x ≠ y →
    ((Finset.univ : Finset (Fin _)).val.countP (fun i => G.Adj x i ∧ G.Adj y i) : ℤ) =
    if G.Adj x y then l else m)) (hn : n = 256) (x : Fin n) :
    k*(k-l-1)=(255-k)*m := by
  have u := total_swap (zu z₀) (fun y i => A x i * A y i)
  have e (i : Fin n) : zs Finset.univ (fun y => A y i) = k := by
    simp only [entry_symm ha _ i,(row_data z₀) ha d]
  simp only [(point_gram z₀) ha d,(zadd z₀),total_const (zu z₀),(zl z₀),e,(zr z₀),(row_data z₀) ha d,total_delta (zu z₀)] at u
  rw [show (n : ℤ) = 256 by omega] at u
  grind only

include z₀ in
lemma sparse_three (hn : n = 256) (st : Stable3WL G) (rig : ¬(∃ f : G ≃g G, ∃ v, f v ≠ v))
    (d : ((∀ x, ((Finset.univ : Finset (Fin _)).val.countP (G.Adj x) : ℤ) = k) ∧
  ∀ x y, x ≠ y →
    ((Finset.univ : Finset (Fin _)).val.countP (fun i => G.Adj x i ∧ G.Adj y i) : ℤ) =
    if G.Adj x y then l else m)) (small : k < 128) :
    (k = 30 ∧ l = 14 ∧ m = 2) ∨ (k = 119 ∧ l = 54 ∧ m = 56) ∨
    (k = 120 ∧ l = 56 ∧ m = 56) := by
  let A := fun x y => if G.Adj x y then (1:ℤ) else 0
  have ha (x i : Fin n) : A x i = if G.Adj x i then 1 else 0 := rfl
  obtain ⟨⟨x,y,xy⟩,⟨a,b,ab,u⟩⟩ := motion_pair_types hn rig
  have edge : A x y = 1 := by simp [ha,xy]
  have non : A a b = 0 := by simp [ha,u]
  have el := (point_gram z₀) ha d x y
  rw [edge,if_neg (Ne.symm xy.ne)] at el
  have em := (point_gram z₀) ha d a b
  rw [non,if_neg (Ne.symm ab)] at em
  have s : zs Finset.univ (fun i => A x i * A y i) = l := by omega
  have t : zs Finset.univ (fun i => A a i * A b i) = m := by omega
  have p := (strict_intersection z₀) ha d rig xy.ne s
  have q := (strict_intersection z₀) ha d rig ab t
  have z := d.2 x y xy.ne
  rw [if_pos xy] at z
  have v := d.2 a b ab
  rw [if_neg u] at v
  have row := (degree_relation z₀) ha d hn x
  have hm : 0 < m := by
    have g := Int.mul_pos (show 0 < k by omega) (show 0 < k-l-1 by omega)
    rw [row] at g
    by_contra h
    have w : m=0 := by omega
    rw [w] at g
    omega
  obtain ⟨s₁,s₂,s₃,s₄,_⟩ := (parameter_pair z₀) ha d st xy.ne s (by omega)
  obtain ⟨t₁,t₂,t₃,t₄,_⟩ := (parameter_pair z₀) ha d st ab t (by omega)
  rw [edge,hn] at s₄
  rw [non,hn] at t₄
  exact order_arithmetic k l m (by omega) small (by omega) (by omega) hm (by omega) row
    ⟨s₁,s₂,s₃,s₄⟩ ⟨t₁,t₂,t₃,t₄⟩

end SparseSide

section DenseCases

open scoped Classical

variable {n : ℕ} {zs : Finset (Fin n) → (Fin n → ℤ) → ℤ}
  (z₀ : zs = fun C f => ((List.finRange n).map fun i => if i ∈ C then f i else 0).sum)

variable {G : SimpleGraph (Fin n)} {k l : ℤ}

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
include z₀ in
lemma dense_cases (hn : n = 256) (st : Stable3WL G) (rig : ¬(∃ f : G ≃g G, ∃ v, f v ≠ v))
    (d : ((∀ x, ((Finset.univ : Finset (Fin _)).val.countP (G.Adj x) : ℤ) = k) ∧
  ∀ x y, x ≠ y →
    ((Finset.univ : Finset (Fin _)).val.countP (fun i => G.Adj x i ∧ G.Adj y i) : ℤ) =
    if G.Adj x y then l else 56)) (v : (k=120 ∧ l=56) ∨ (k=119 ∧ l=54)) : False := by
  obtain ⟨p,H,p2,h,hg,branch⟩ := (choose_sign_matrix z₀) hn st d v
  obtain ⟨A,cl,mx⟩ := maximal_clique G
  obtain ⟨T,m,c⟩ := (dense_four_points z₀) hn st rig d v
  have lo : 4 ≤ A.card := m ▸ mx T c
  have max : (p=1 ∧ A.card≤15) ∨ (p= -1 ∧ A.card≤7) := by
    have r : ¬ ((k=120 ∧ l=56 ∧ 16 ≤ A.card) ∨ (k=119 ∧ l=54 ∧ 8 ≤ A.card)) :=
      fun g => rig (dense_large_motion hn st d A cl g)
    omega
  obtain ⟨E,M,P,B,eE,eM,eP,eB,avail,point⟩ := score_dictionary
  have rows (r : ℕ) (C O : Finset (Fin n)) (R : Fin n → Finset (Fin n))
      (cc : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → G.Adj i j)
      (hr : ∀ i j, j ∈ R i ↔ j ∈ C ∧ G.Adj i j)
      (rc : C.card = r) (eo : ∀ i, i ∈ O ↔ i ∉ C) (x : Fin n) (hx : x ∈ O)
      (u : ((ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ))) : zs (O.erase x) (fun y =>
      P u p r (R x).card (R y).card (R x ∩ R y).card (if G.Adj x y then 1 else 0)) =
      B u p r (R x).card :=
    (score_exterior z₀) h p2 hg cc hr rc eo eE eM eP eB x hx u
  have rem : (p=1 ∧ A.card=9) ∨ (p= -1 ∧ A.card=6) := by
    by_contra other
    apply (no_other_max z₀) avail p A.card _ ⟨A,rfl,cl⟩ (by omega) mx (rows A.card)
    rcases max with ⟨rfl,m⟩ | ⟨rfl,m⟩ <;> simp <;> omega
  let O := Finset.univ \ A
  let R := fun i => A.filter (G.Adj i)
  have eo (i : Fin n) : i ∈ O ↔ i ∉ A := by simp [O]
  have er (i j : Fin n) : j ∈ R i ↔ j ∈ A ∧ G.Adj i j := Finset.mem_filter
  rcases rem with ⟨rfl,u⟩ | ⟨rfl,u⟩
  · have sk : k=120 := by omega
    have sl : l=56 := by omega
    subst k
    subst l
    exact rig ((nine_rigidity_obstruction z₀) avail point hn d cl er u eo
      (fun D t => (mx D t).trans_eq u) (rows _ A O R cl er u eo))
  · exact (exclude_six z₀) avail hn cl er u eo
      (fun D t => (mx D t).trans_eq u) (rows _ A O R cl er u eo)

end DenseCases

section OrderExclusion

open scoped Classical

variable {n : ℕ} {zs : Finset (Fin n) → (Fin n → ℤ) → ℤ}
  (z₀ : zs = fun C f => ((List.finRange n).map fun i => if i ∈ C then f i else 0).sum)

variable {G : SimpleGraph (Fin n)} {k l m : ℤ}

include z₀ in
lemma sparse_side_motion (hn : n = 256) (st : Stable3WL G) (d : ((∀ x, ((Finset.univ : Finset (Fin _)).val.countP (G.Adj x) : ℤ) = k) ∧
  ∀ x y, x ≠ y →
    ((Finset.univ : Finset (Fin _)).val.countP (fun i => G.Adj x i ∧ G.Adj y i) : ℤ) =
    if G.Adj x y then l else m))
    (small : k < 128) : (∃ f : G ≃g G, ∃ v, f v ≠ v) := by
  by_contra rig
  rcases (sparse_three z₀) hn st rig d small with
      ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
    apply rig
    apply no_rigid_grid G
    · intro x
      have t := d.1 x
      omega
    intro x y e
    have t := d.2 x y e
    by_cases h : G.Adj x y
    · rw [if_pos h] at t ⊢
      omega
    · rw [if_neg h] at t ⊢
      omega
  · exact (dense_cases z₀) hn st rig d (Or.inr ⟨rfl,rfl⟩)
  · exact (dense_cases z₀) hn st rig d (Or.inl ⟨rfl,rfl⟩)

/-- Stability on ordered triples always leaves a nonidentity graph automorphism
at order 256. No regularity, clique, or model is supplied as input. -/
theorem no_rigid_256 (G : SimpleGraph (Fin 256)) (st : Stable3WL G) :
    ∃ (f : G ≃g G) (v : Fin 256), f v ≠ v := by
  let zs : Finset (Fin 256) → (Fin 256 → ℤ) → ℤ := fun C f => ((List.finRange 256).map fun i => if i ∈ C then f i else 0).sum
  have z₀ : zs = fun C f => ((List.finRange 256).map fun i => if i ∈ C then f i else 0).sum := rfl
  rcases motion_or_data rfl st with h | ⟨k,l,m,d⟩
  · exact h
  by_cases e : k < 128
  · exact (sparse_side_motion z₀) rfl st d e
  exact motion_flip ((sparse_side_motion z₀) rfl (stable_flip st) ((data_flip z₀) d) (by omega))

end OrderExclusion

section TraceDivisor

variable {n : ℕ} {zs : Finset (Fin n) → (Fin n → ℤ) → ℤ}
  (z₀ : zs = fun C f => ((List.finRange n).map fun i => if i ∈ C then f i else 0).sum)

variable {C : Finset (Fin n)} {A : Fin n → Fin n → ℤ} {a : ℤ}

/- A scaled idempotent has trace divisible by its scale. Eliminating a
nonzero diagonal entry keeps the calculation over the integers. -/
include z₀ in
lemma scaled_trace (C : Finset (Fin n)) (A : Fin n → Fin n → ℤ) (a : ℤ)
    (ha : ∀ i ∈ C, ∀ j ∈ C, zs C (fun u => A i u * A u j) = a * A i j) :
    ∃ z : ℤ, zs C (fun i => A i i) = a*z := by
  suffices step : ∀ k : ℕ, ∀ (D : Finset (Fin n)) (L : Fin n → Fin n → ℤ) (b : ℤ),
      D.card < k → (∀ i ∈ D, ∀ j ∈ D, zs D (fun u => L i u * L u j) = b * L i j) →
      ∃ z : ℤ, zs D (fun i => L i i) = b*z from
    step _ C A a (Nat.lt_succ_self _) ha
  intro k
  induction k with
  | zero => intro D L b h; omega
  | succ k ih =>
    intro D L b h t
    by_cases p : ∃ i ∈ D, L i i ≠ 0
    · obtain ⟨x,hx,hp⟩ := p
      let K := fun i j => L x x * L i j - L i x * L x j
      have u (i : Fin n) (hi : i ∈ D.erase x) (j : Fin n) (hj : j ∈ D.erase x) :
          zs (D.erase x) (fun z => K i z * K z j) = (b*L x x)*K i j := by
        have e (z : Fin n) : K i z * K z j =
            (L x x*L x x)*(L i z * L z j) - (L x x*L x j)*(L i z * L z x) -
            (L x x*L i x)*(L x z * L z j) + (L i x*L x j)*(L x z * L z x) := by
          unfold K
          grind only
        have iz := (Finset.mem_erase.mp hi).2
        have jz := (Finset.mem_erase.mp hj).2
        rw [(zremove z₀) D hx]
        have q : K x j = 0 := by unfold K; grind only
        rw [q,Int.mul_zero,Int.sub_zero]
        simp only [e,(zadd z₀),(zsub z₀),(zl z₀),t i iz j jz,t i iz x hx,t x hx j jz,t x hx x hx]
        unfold K
        grind only
      have sz : (D.erase x).card < k := by
        have m := Finset.card_pos.mpr ⟨x,hx⟩
        rw [Finset.card_erase_of_mem hx]
        omega
      obtain ⟨z,hz⟩ := ih _ K _ sz u
      rw [(zremove z₀) D hx] at hz
      have e : K x x = 0 := by simp [K]
      rw [e,Int.sub_zero] at hz
      have eq (i : Fin n) : K i i = L x x * L i i - L x i * L i x := by
        unfold K
        rw [Int.mul_comm (L i x)]
      simp only [eq,(zsub z₀),(zl z₀),t x hx x hx] at hz
      refine ⟨z+1,Int.eq_of_mul_eq_mul_left hp ?_⟩
      grind only
    · refine ⟨0,?_⟩
      have z (i : Fin n) (hi : i ∈ D) : L i i = 0 :=
        Classical.byContradiction fun g => p ⟨i,hi,g⟩
      rw [(zval z₀) _ 0 z,Int.mul_zero,Int.mul_zero]

include z₀ in
lemma marked_divisor (C E : Finset (Fin n)) (A : Fin n → Fin n → ℤ)
    (l α β t v d : ℤ) (sz : (C.card : ℤ)=l) (nz : l ≠ 0)
    (bit : ∀ x y, A x y * A x y = A x y)
    (row : ∀ x ∈ C, zs E (A x) = α)
    (col : ∀ y ∈ E, zs C (fun x => A x y) = β)
    (diag : ∀ x ∈ C, zs C (A x) = t)
    (cross : ∀ x ∈ C, ∀ y ∈ E, zs C (fun z => A x z * A z y) = v + d*A x y)
    (sum : l*v + d*β = t*β)
    (gram : ∀ x ∈ C, ∀ y ∈ C,
      zs E (fun i => A x i * A y i) + zs C (fun z => A x z * A z y) =
        (l-β)*(if y=x then 1 else 0) + (t-β)*A x y + (β-1)) :
    ∃ z : ℤ, α*(l-β) = (l-β + (t-β)*d - d*d)*z := by
  let F := fun x y => l*A x y - β
  let M := fun x y => l*zs E (fun i => A x i * A y i) - α*β
  let s := l-β + (t-β)*d - d*d
  have zero (u : Fin n) (hu : u ∈ E) : zs C (fun i => F i u) = 0 := by
    simp only [F,(zsub z₀),(zl z₀),(zconst z₀),col _ hu,sz,Int.sub_self]
  have eig (x : Fin n) (hx : x ∈ C) (u : Fin n) (hu : u ∈ E) :
      zs C (fun i => A x i * F i u) = d*F x u := by
    have e (i : Fin n) : A x i * F i u = l*(A x i * A i u) - β*A x i := by
      unfold F
      grind only
    simp only [e,(zsub z₀),(zl z₀),cross x hx u hu,diag x hx,F]
    grind only
  have square (x : Fin n) (hx : x ∈ C) (u : Fin n) (hu : u ∈ E) :
      zs C (fun i => zs C (fun z => A x z * A z i) * F i u) = d*(d*F x u) := by
    simp only [← (zr z₀)]
    rw [(zswap z₀)]
    have e (z : Fin n) (hz : z ∈ C) :
        zs C (fun i => A x z * A z i * F i u) = d*(A x z * F z u) := by
      simp only [Int.mul_assoc,(zl z₀),eig z hz u hu]
      grind only
    rw [(zext z₀) e,(zl z₀),eig x hx u hu]
  have action (x : Fin n) (hx : x ∈ C) (u : Fin n) (hu : u ∈ E) :
      zs C (fun i => M x i * F i u) = l*s*F x u := by
    have e (i : Fin n) (hi : i ∈ C) : M x i * F i u =
        l*((l-β)*((if i=x then 1 else 0)*F i u) + (t-β)*(A x i * F i u) +
          (β-1)*F i u - zs C (fun z => A x z*A z i)*F i u) - (α*β)*F i u := by
      have a := gram x hx i hi
      unfold M
      rw [show zs E (fun j => A x j * A i j) =
        (l-β)*(if i=x then 1 else 0) + (t-β)*A x i + (β-1) -
        zs C (fun z => A x z * A z i) by omega]
      grind only
    rw [(zext z₀) e]
    simp only [(zsub z₀),(zadd z₀),(zl z₀),(zdelta_on z₀) hx,eig x hx u hu,zero u hu,square x hx u hu]
    unfold s
    grind only
  have prod (x y : Fin n) (hy : y ∈ C) : M x y = zs E (fun u => F x u * A y u) := by
    have e (u : Fin n) : F x u * A y u = l*(A x u*A y u) - β*A y u := by
      unfold F; grind only
    simp only [M,e,(zsub z₀),(zl z₀),row _ hy,Int.mul_comm β α]
  have proj (x : Fin n) (hx : x ∈ C) (y : Fin n) (hy : y ∈ C) :
      zs C (fun i => M x i * M i y) = (l*s)*M x y := by
    rw [prod x y hy,← (zl z₀)]
    have a (i : Fin n) : M x i * M i y =
        zs E (fun u => M x i * (F i u * A y u)) := by rw [(zl z₀),← prod i y hy]
    simp only [a]
    rw [(zswap z₀)]
    apply (zext z₀)
    intro u hu
    simp only [← Int.mul_assoc,(zr z₀),action x hx u hu]
  have trace (i : Fin n) (hi : i ∈ C) : M i i = α*(l-β) := by
    simp only [M,bit,row i hi]; grind only
  obtain ⟨z,e⟩ := (scaled_trace z₀) C M (l*s) proj
  rw [(zval z₀) _ _ trace,sz,Int.mul_assoc l] at e
  exact ⟨z,Int.eq_of_mul_eq_mul_left nz e⟩

end TraceDivisor

section PairLinearization

open scoped Classical

variable {n : ℕ} {zs : Finset (Fin n) → (Fin n → ℤ) → ℤ}
  (z₀ : zs = fun C f => ((List.finRange n).map fun i => if i ∈ C then f i else 0).sum)

variable {k l m : ℤ} {G : SimpleGraph (Fin n)} {x y : Fin n}
    {A : Fin n → Fin n → ℤ} {T : Fin n → Fin n → Fin n → ℤ}

include z₀ in
lemma triple_form (ha : ∀ x i, A x i = if G.Adj x i then 1 else 0)
    (d : ((∀ x, ((Finset.univ : Finset (Fin _)).val.countP (G.Adj x) : ℤ) = k) ∧
  ∀ x y, x ≠ y →
    ((Finset.univ : Finset (Fin _)).val.countP (fun i => G.Adj x i ∧ G.Adj y i) : ℤ) =
    if G.Adj x y then l else m)) (st : Stable3WL G)
    (ht : ∀ a b c, T a b c = zs Finset.univ (fun i => A c i * (A a i * A b i)))
    (xy : x ≠ y) {e p q v r : ℤ} (adj : A x y = e) (pp : p = (l-m)*e+m)
    (nz : k-p-e ≠ 0)
    (unique : ∀ Q V R, (0 ≤ Q ∧ Q ≤ p ∧
  p*Q + (k-p-e)*V = (l-e)*p ∧
  p*Q + 2*(k-p-e)*V + ((n : ℤ)-2-2*k+2*e+p)*R = (k-2)*p ∧
  p*Q^2 + 2*(k-p-e)*V^2 + ((n : ℤ)-2-2*k+2*e+p)*R^2 + 2*p^2 =
    (k-m)*p + (l-m)*p*Q + m*p^2) → Q=q ∧ V=v ∧ R=r)
    (z : Fin n) :
    T x y z = r + (v-r)*(A x z + A y z) + (q-2*v+r)*(A x z * A y z) +
      (p-(r+(v-r)*e))*((if z=x then 1 else 0)+(if z=y then 1 else 0)) := by
  have ep : zs Finset.univ (fun i => A x i * A y i) = p := by
    rw [(point_gram z₀) ha d,if_neg (Ne.symm xy),adj,pp]
    grind only
  have di (i : Fin n) : A i i = 0 := by simp [ha]
  by_cases a : z=x
  · subst z
    have t : T x y x = p := by
      rw [ht]
      refine Eq.trans ?_ ep
      apply (zext z₀)
      intro i _
      rcases entry_binary ha x i with g | g <;> simp [g]
    rw [t,di,entry_symm ha y x,adj,if_pos rfl,if_neg xy]
    grind only
  by_cases b : z=y
  · subst z
    have t : T x y y = p := by
      rw [ht]
      refine Eq.trans ?_ ep
      apply (zext z₀)
      intro i _
      rcases entry_binary ha y i with g | g <;> simp [g]
    rw [t,di,adj,if_neg (Ne.symm xy),if_pos rfl]
    grind only
  obtain ⟨c,g,u,h,s⟩ := (parameter_pair z₀) ha d st xy ep (by rw [adj]; exact nz)
  rw [adj] at h
  obtain ⟨rfl,rfl,rfl⟩ := unique _ _ _ h
  rw [ht,s z a b,if_neg a,if_neg b]
  rcases entry_binary ha x z with w | w <;> rcases entry_binary ha y z with f | f <;>
    rw [w,f] <;> simp
  omega

include z₀ in
lemma pair_pair_count (A : Fin n → Fin n → ℤ) (T : Fin n → Fin n → Fin n → ℤ)
    (ht : ∀ a b c, T a b c = zs Finset.univ (fun i => A c i * (A a i * A b i)))
    (x y a b : Fin n) (u v w z : ℤ)
    (h : ∀ i, T x y i = u + v*(A x i + A y i) + w*(A x i * A y i) +
      z*((if i=x then 1 else 0)+(if i=y then 1 else 0))) :
    zs Finset.univ (fun i => T x y i * (A a i * A b i)) =
      u * zs Finset.univ (fun i => A a i * A b i) + v * (T a b x + T a b y) +
      w * zs Finset.univ (fun i => A x i * A y i * (A a i * A b i)) +
      z * (A a x*A b x + A a y*A b y) := by
  let F := fun i => A a i * A b i
  have e (i : Fin n) : T x y i * F i = u*F i + v*(A x i*F i + A y i*F i) +
      w*(A x i*A y i*F i) +
      z*((if i=x then 1 else 0)*F i + (if i=y then 1 else 0)*F i) := by
    rw [h]
    grind only
  change zs Finset.univ (fun i => T x y i * F i) = _
  simp only [e,(zadd z₀),(zl z₀),total_single (zu z₀),ht a b]
  rfl

include z₀ in
lemma pair_symmetric (ha : ∀ x i, A x i = if G.Adj x i then 1 else 0)
    (ht : ∀ a b c, T a b c = zs Finset.univ (fun i => A c i * (A a i * A b i)))
    (x y a b : Fin n) :
    zs Finset.univ (fun i => T x y i * (A a i * A b i)) =
    zs Finset.univ (fun i => T a b i * (A x i * A y i)) := by
  simp only [ht]
  refine Eq.trans (sign_symmetric_sum (zu z₀) (entry_symm ha)
    (fun i => A x i * A y i) (fun i => A a i * A b i)) ?_
  exact (zext z₀) fun i _ => Int.mul_comm _ _

include z₀ in
lemma opposite_counts (ha : ∀ x i, A x i = if G.Adj x i then 1 else 0)
    (data : ((∀ x, ((Finset.univ : Finset (Fin _)).val.countP (G.Adj x) : ℤ) = k) ∧
  ∀ x y, x ≠ y →
    ((Finset.univ : Finset (Fin _)).val.countP (fun i => G.Adj x i ∧ G.Adj y i) : ℤ) =
    if G.Adj x y then l else m))
    (ht : ∀ a b c, T a b c = zs Finset.univ (fun i => A c i * (A a i * A b i)))
    {i j : Fin n} (ij : G.Adj i j) (jx : G.Adj j x) (ix : G.Adj i x)
    (iy : G.Adj i y) (jy : j ≠ y) (nj : ¬ G.Adj j y) (xy : x ≠ y)
    (a b c t : ℤ)
    (e : ∀ z, T i x z = b + (c-b)*(A i z+A x z) + (t-2*c+b)*(A i z*A x z) +
      (l-c)*((if z=i then 1 else 0)+(if z=x then 1 else 0)))
    (g : ∀ z, T j y z = a + (b-a)*(A j z+A y z) + (c-2*b+a)*(A j z*A y z) +
      (m-a)*((if z=j then 1 else 0)+(if z=y then 1 else 0))) :
    let W := zs Finset.univ (fun z => A i z * A x z * (A j z * A y z))
    let u := A x y
    b*m + (c-b)*(c + b + (c-b)*u) + (t-2*c+b)*W + (l-c)*(1+u) =
    a*l + (b-a)*(t + c + (t-c)*u) + (c-2*b+a)*W + (m-a)*(1+u) := by
  intro W u
  have bit {a b : Fin n} (h : G.Adj a b) : A a b = 1 := by simp [ha,h]
  have p : zs Finset.univ (fun z => A i z * A x z) = l := by
    rw [(point_gram z₀) ha data,bit ix,if_neg (Ne.symm ix.ne)]
    omega
  have q : zs Finset.univ (fun z => A j z * A y z) = m := by
    rw [(point_gram z₀) ha data,show A j y = 0 by simp [ha,nj],if_neg (Ne.symm jy)]
    omega
  have f : zs Finset.univ (fun z => A j z * A y z * (A i z * A x z)) = W :=
    (zext z₀) fun z _ => Int.mul_comm _ _
  have yx : A y x = u := entry_symm ha y x
  have p1 : T j y i = c := by
    rw [g,bit ij.symm,bit iy.symm,if_neg ij.ne,if_neg iy.ne]; omega
  have p2 : T j y x = b + (c-b)*u := by
    rw [g,bit jx,yx,if_neg (Ne.symm jx.ne),if_neg xy]; grind only
  have q1 : T i x j = t := by
    rw [e,bit ij,bit jx.symm,if_neg (Ne.symm ij.ne),if_neg jx.ne]; omega
  have q2 : T i x y = c + (t-c)*u := by
    rw [e,bit iy,if_neg (Ne.symm iy.ne),if_neg (Ne.symm xy)]
    unfold u; grind only
  have o := (pair_symmetric z₀) ha ht i x j y
  rw [(pair_pair_count z₀) A T ht i x j y _ _ _ _ e, (pair_pair_count z₀) A T ht j y i x _ _ _ _ g,
    p,q,p1,p2,q1,q2,f,bit ij.symm,bit iy.symm,bit jx,yx,bit ij,bit jx.symm,bit iy] at o
  simp only [Int.one_mul,← Int.add_assoc] at o ⊢
  exact o

end PairLinearization

section EdgeSubconstituent

open scoped Classical

variable {n : ℕ} {zs : Finset (Fin n) → (Fin n → ℤ) → ℤ}
  (z₀ : zs = fun C f => ((List.finRange n).map fun i => if i ∈ C then f i else 0).sum)

variable {k l m : ℤ} {G : SimpleGraph (Fin n)}
    {A : Fin n → Fin n → ℤ}

/- The rows on the common neighborhood of an edge have one more
integrality constraint than either single vertex subconstituent. -/
set_option maxHeartbeats 1800000 in
include z₀ in
lemma edge_subconstituent (ha : ∀ x i, A x i = if G.Adj x i then 1 else 0)
    (data : ((∀ x, ((Finset.univ : Finset (Fin _)).val.countP (G.Adj x) : ℤ) = k) ∧
  ∀ x y, x ≠ y →
    ((Finset.univ : Finset (Fin _)).val.countP (fun i => G.Adj x i ∧ G.Adj y i) : ℤ) =
    if G.Adj x y then l else m)) (st : Stable3WL G)
    {i j : Fin n} (ij : G.Adj i j) (a b c t v d : ℤ)
    (nz : l ≠ 0) (nz1 : k-l-1 ≠ 0) (nz0 : k-m-0 ≠ 0)
    (edge : ∀ q h r, (0 ≤ q ∧ q ≤ l ∧
  l*q + (k-l-1)*h = (l-1)*l ∧
  l*q + 2*(k-l-1)*h + ((n : ℤ)-2-2*k+2*1+l)*r = (k-2)*l ∧
  l*q^2 + 2*(k-l-1)*h^2 + ((n : ℤ)-2-2*k+2*1+l)*r^2 + 2*l^2 =
    (k-m)*l + (l-m)*l*q + m*l^2) → q=t ∧ h=c ∧ r=b)
    (non : ∀ q h r, (0 ≤ q ∧ q ≤ m ∧
  m*q + (k-m-0)*h = (l-0)*m ∧
  m*q + 2*(k-m-0)*h + ((n : ℤ)-2-2*k+2*0+m)*r = (k-2)*m ∧
  m*q^2 + 2*(k-m-0)*h^2 + ((n : ℤ)-2-2*k+2*0+m)*r^2 + 2*m^2 =
    (k-m)*m + (l-m)*m*q + m*m^2) → q=c ∧ h=b ∧ r=a)
    (mixed : ∀ u W : ℤ, (u=0 ∨ u=1) →
      b*m + (c-b)*(c+b+(c-b)*u) + (t-2*c+b)*W + (l-c)*(1+u) =
      a*l + (b-a)*(t+c+(t-c)*u) + (c-2*b+a)*W + (m-a)*(1+u) → W=v+d*u)
    (roweq : l*v + d*c = t*c) :
    ∃ z : ℤ, (l-1-t)*(l-c) = (l-c + (t-c)*d - d*d)*z := by
  let T := fun x y z => zs Finset.univ (fun u => A z u * (A x u * A y u))
  have ht (x y z : Fin n) : T x y z =
      zs Finset.univ (fun u => A z u * (A x u * A y u)) := rfl
  have bits (x y : Fin n) : A x y * A x y = A x y := by
    rcases entry_binary ha x y with e | e <;> simp [e]
  have hit {x y : Fin n} (e : G.Adj x y) : A x y = 1 := by simp [ha,e]
  have miss {x y : Fin n} (e : ¬G.Adj x y) : A x y = 0 := by simp [ha,e]
  have te {x y : Fin n} (u : G.Adj x y) (z : Fin n) :
      T x y z = b + (c-b)*(A x z + A y z) + (t-2*c+b)*(A x z*A y z) +
        (l-c)*((if z=x then 1 else 0)+(if z=y then 1 else 0)) := by
    rw [(triple_form z₀) ha data st ht u.ne (hit u) (by omega) nz1 edge]
    grind only
  have tn {x y : Fin n} (u : x ≠ y) (w : ¬G.Adj x y) (z : Fin n) :
      T x y z = a + (b-a)*(A x z + A y z) + (c-2*b+a)*(A x z*A y z) +
        (m-a)*((if z=x then 1 else 0)+(if z=y then 1 else 0)) := by
    rw [(triple_form z₀) ha data st ht u (miss w) (by omega) nz0 non]
    grind only
  let N := Finset.univ.filter (G.Adj i)
  let C := Finset.univ.filter (fun x => G.Adj i x ∧ G.Adj j x)
  let E := N.erase j \ C
  have mn (x : Fin n) : x ∈ N ↔ G.Adj i x := by simp [N]
  have mc (x : Fin n) : x ∈ C ↔ G.Adj i x ∧ G.Adj j x := by simp [C]
  have me (x : Fin n) (u : x ∈ E) : G.Adj i x ∧ j ≠ x ∧ ¬G.Adj j x := by
    obtain ⟨v,f⟩ := Finset.mem_sdiff.mp u
    obtain ⟨e,g⟩ := Finset.mem_erase.mp v
    have w := (mn x).mp g
    exact ⟨w,Ne.symm e,fun m => f ((mc _).mpr ⟨w,m⟩)⟩
  have sub : C ⊆ N.erase j := by
    intro x hx
    obtain ⟨v,w⟩ := (mc x).mp hx
    exact Finset.mem_erase.mpr ⟨Ne.symm w.ne,(mn x).mpr v⟩
  have sz : (C.card : ℤ) = l := by
    have h := data.2 i j ij.ne
    rw [if_pos ij,Multiset.countP_eq_card_filter,← Finset.filter_val] at h
    exact h
  have sn (f : Fin n → ℤ) :
      zs E f = zs Finset.univ (fun z => A i z * f z) - f j - zs C f := by
    unfold E
    rw [(zminus z₀) _ _ sub,(zremove z₀) _ ((mn j).mpr ij)]
    simp only [ha,(zfilter z₀),N]
  have sc (f : Fin n → ℤ) :
      zs C f = zs Finset.univ (fun z => f z * (A i z * A j z)) := by
    rw [← (zcut z₀)]
    apply (zext z₀)
    intro z _
    by_cases z1 : G.Adj i z <;> by_cases z2 : G.Adj j z <;> simp [mc,ha,z1,z2]
  have dc (x : Fin n) (hx : x ∈ C) : zs C (A x) = t := by
    obtain ⟨ix,jx⟩ := (mc _).mp hx
    rw [sc,← ht i j x,te ij,hit ix,hit jx,if_neg (Ne.symm ix.ne),if_neg (Ne.symm jx.ne)]
    omega
  apply (marked_divisor z₀) C E A l (l-1-t) c t v d sz nz bits _ _ dc _ roweq
  · intro x hx y hy
    obtain ⟨ix,jx⟩ := (mc _).mp hx
    obtain ⟨iy,jy⟩ := (mc _).mp hy
    have tc : zs Finset.univ (fun z => A i z * (A x z * A y z)) = T i x y := by
      rw [ht]
      exact (zext z₀) fun z _ => by grind only
    have sym : zs C (fun z => A x z * A z y) = zs C (fun z => A x z * A y z) :=
      (zext z₀) fun z _ => by rw [entry_symm ha z y]
    rw [sn,sym,tc,te ix,hit jx.symm,hit jy.symm,hit iy,if_neg (Ne.symm iy.ne)]
    by_cases e : y=x
    · subst y
      rw [if_pos rfl,miss (show ¬G.Adj x x from fun t => t.ne rfl)]
      grind only
    rw [if_neg e]
    grind only
  · intro x hx
    obtain ⟨ix,jx⟩ := (mc _).mp hx
    rw [sn,dc x hx,(point_gram z₀) ha data,hit jx.symm,hit ix,if_neg (Ne.symm ix.ne)]
    omega
  · intro y hy
    obtain ⟨iy,jy,ny⟩ := me _ hy
    simp only [entry_symm ha _ y]
    rw [sc,← ht i j y,te ij,hit iy,miss ny,if_neg (Ne.symm iy.ne),if_neg (Ne.symm jy)]
    omega
  · intro x hx y hy
    obtain ⟨ix,jx⟩ := (mc _).mp hx
    obtain ⟨iy,jy,ny⟩ := me _ hy
    have ne : x ≠ y := fun e => ny (e ▸ jx)
    have q := (opposite_counts z₀) ha data ht ij jx ix iy jy ny ne a b c t (te ix) (tn jy ny)
    rw [sc]
    refine Eq.trans ?_ (mixed _ _ (entry_binary ha x y) q)
    apply (zext z₀)
    intro z _
    rw [entry_symm ha z y]
    grind only

end EdgeSubconstituent

section FourFamilies

lemma bad_multiple (a b : ℤ) (g : a % b ≠ 0) : ∀ z : ℤ, a ≠ b*z := by
  intro z h
  apply g
  rw [h,Int.mul_emod_right]

lemma profile_kernel (n : ℕ) (k l m e p x y z : ℤ)
    (d : k-p-e ≠ 0) (t : (n : ℤ)-2-2*k+2*e+p ≠ 0)
    (test : Nat.rec (motive := fun _ => Bool) true (fun i w =>
        (let q := (i : ℤ)
         let a := k-p-e
         let b := (n : ℤ)-2-2*k+2*e+p
         let v := ((l-e)*p-p*q)/a
         let r := ((k-2)*p-p*q-2*a*v)/b
         decide (p*q+a*v ≠ (l-e)*p ∨ p*q+2*a*v+b*r ≠ (k-2)*p ∨
           p*q^2+2*a*v^2+b*r^2+2*p^2 ≠ (k-m)*p+(l-m)*p*q+m*p^2 ∨
           (q=x ∧ v=y ∧ r=z))) && w) (p.toNat+1) = true) :
    ∀ q v r, (0 ≤ q ∧ q ≤ p ∧
  p*q + (k-p-e)*v = (l-e)*p ∧
  p*q + 2*(k-p-e)*v + ((n : ℤ)-2-2*k+2*e+p)*r = (k-2)*p ∧
  p*q^2 + 2*(k-p-e)*v^2 + ((n : ℤ)-2-2*k+2*e+p)*r^2 + 2*p^2 =
    (k-m)*p + (l-m)*p*q + m*p^2) → q=x ∧ v=y ∧ r=z := by
  rintro q v r ⟨lo,hi,h1,h2,h3⟩
  let f := fun i : ℕ =>
    let u := (i : ℤ)
    let a := k-p-e
    let b := (n : ℤ)-2-2*k+2*e+p
    let j := ((l-e)*p-p*u)/a
    let s := ((k-2)*p-p*u-2*a*j)/b
    decide (p*u+a*j ≠ (l-e)*p ∨ p*u+2*a*j+b*s ≠ (k-2)*p ∨
      p*u^2+2*a*j^2+b*s^2+2*p^2 ≠ (k-m)*p+(l-m)*p*u+m*p^2 ∨
      (u=x ∧ j=y ∧ s=z))
  have g := scan_sound (p.toNat+1) f test q.toNat (by omega)
  have u : ((l-e)*p-p*q)/(k-p-e) = v := by
    rw [show (l-e)*p-p*q=(k-p-e)*v by omega,Int.mul_ediv_cancel_left _ d]
  have a : ((k-2)*p-p*q-2*(k-p-e)*v)/((n : ℤ)-2-2*k+2*e+p) = r := by
    rw [show (k-2)*p-p*q-2*(k-p-e)*v=((n : ℤ)-2-2*k+2*e+p)*r by omega,
      Int.mul_ediv_cancel_left _ t]
  simp only [f,Int.toNat_of_nonneg lo,u,a,decide_eq_true_eq] at g
  exact (((g.resolve_left (not_not.mpr h1)).resolve_left (not_not.mpr h2)).resolve_left
    (not_not.mpr h3))

set_option maxHeartbeats 3500000 in
lemma rank_numbers (n : ℕ) (k l m : ℤ)
    (h : (n=676 ∧ k=250 ∧ l=96 ∧ m=90) ∨
      (n=900 ∧ k=261 ∧ l=84 ∧ m=72) ∨
      (n=961 ∧ k=320 ∧ l=99 ∧ m=110) ∨
      (n=1369 ∧ k=576 ∧ l=245 ∧ m=240)) :
    ∃ a b c t v d : ℤ, l ≠ 0 ∧ k-l-1 ≠ 0 ∧ k-m-0 ≠ 0 ∧
    (∀ q h r, (0 ≤ q ∧ q ≤ l ∧
  l*q + (k-l-1)*h = (l-1)*l ∧
  l*q + 2*(k-l-1)*h + ((n : ℤ)-2-2*k+2*1+l)*r = (k-2)*l ∧
  l*q^2 + 2*(k-l-1)*h^2 + ((n : ℤ)-2-2*k+2*1+l)*r^2 + 2*l^2 =
    (k-m)*l + (l-m)*l*q + m*l^2) → q=t ∧ h=c ∧ r=b) ∧
    (∀ q h r, (0 ≤ q ∧ q ≤ m ∧
  m*q + (k-m-0)*h = (l-0)*m ∧
  m*q + 2*(k-m-0)*h + ((n : ℤ)-2-2*k+2*0+m)*r = (k-2)*m ∧
  m*q^2 + 2*(k-m-0)*h^2 + ((n : ℤ)-2-2*k+2*0+m)*r^2 + 2*m^2 =
    (k-m)*m + (l-m)*m*q + m*m^2) → q=c ∧ h=b ∧ r=a) ∧
    (∀ u W : ℤ, (u=0 ∨ u=1) →
      b*m + (c-b)*(c+b+(c-b)*u) + (t-2*c+b)*W + (l-c)*(1+u) =
      a*l + (b-a)*(t+c+(t-c)*u) + (c-2*b+a)*W + (m-a)*(1+u) → W=v+d*u) ∧
    l*v + d*c = t*c ∧
    ∀ z : ℤ, (l-1-t)*(l-c) ≠ (l-c + (t-c)*d - d*d)*z := by
  rcases h with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
  · refine ⟨30,36,32,44,14,2,by decide,by decide,by decide,?_,?_,?_,by decide,?_⟩
    · exact profile_kernel 676 250 96 90 1 96 44 32 36
        (by decide) (by decide) (by decide +kernel)
    · exact profile_kernel 676 250 96 90 0 90 32 36 30
        (by decide) (by decide) (by decide +kernel)
    · rintro e W (rfl|rfl) h <;> omega
    · exact bad_multiple _ _ (by decide +kernel)
  · refine ⟨18,24,21,39,9,3,by decide,by decide,by decide,?_,?_,?_,by decide,?_⟩
    · exact profile_kernel 900 261 84 72 1 84 39 21 24
        (by decide) (by decide) (by decide +kernel)
    · exact profile_kernel 900 261 84 72 0 72 21 24 18
        (by decide) (by decide) (by decide +kernel)
    · rintro e W (rfl|rfl) h <;> omega
    · exact bad_multiple _ _ (by decide +kernel)
  · refine ⟨40,33,36,18,8,-4,by decide,by decide,by decide,?_,?_,?_,by decide,?_⟩
    · exact profile_kernel 961 320 99 110 1 99 18 36 33
        (by decide) (by decide) (by decide +kernel)
    · exact profile_kernel 961 320 99 110 0 110 36 33 40
        (by decide) (by decide) (by decide +kernel)
    · rintro e W (rfl|rfl) h <;> omega
    · exact bad_multiple _ _ (by decide +kernel)
  · refine ⟨96,105,98,112,44,2,by decide,by decide,by decide,?_,?_,?_,by decide,?_⟩
    · exact profile_kernel 1369 576 245 240 1 245 112 98 105
        (by decide) (by decide) (by decide +kernel)
    · exact profile_kernel 1369 576 245 240 0 240 98 105 96
        (by decide) (by decide) (by decide +kernel)
    · rintro e W (rfl|rfl) h <;> omega
    · exact bad_multiple _ _ (by decide +kernel)

end FourFamilies

section LatinSquareTypes

open scoped Classical

variable {n : ℕ} {zs : Finset (Fin n) → (Fin n → ℤ) → ℤ}
  (z₀ : zs = fun C f => ((List.finRange n).map fun i => if i ∈ C then f i else 0).sum)

variable {G : SimpleGraph (Fin n)} {k l m : ℤ}

include z₀ in
lemma impossible_parameters (h : (n=676 ∧ k=250 ∧ l=96 ∧ m=90) ∨
      (n=900 ∧ k=261 ∧ l=84 ∧ m=72) ∨
      (n=961 ∧ k=320 ∧ l=99 ∧ m=110) ∨
      (n=1369 ∧ k=576 ∧ l=245 ∧ m=240)) (data : ((∀ x, ((Finset.univ : Finset (Fin _)).val.countP (G.Adj x) : ℤ) = k) ∧
  ∀ x y, x ≠ y →
    ((Finset.univ : Finset (Fin _)).val.countP (fun i => G.Adj x i ∧ G.Adj y i) : ℤ) =
    if G.Adj x y then l else m))
    (st : Stable3WL G) : False := by
  let A := fun i j => if G.Adj i j then (1:ℤ) else 0
  have ha (i j : Fin n) : A i j = if G.Adj i j then 1 else 0 := rfl
  let i : Fin n := ⟨0, by omega⟩
  have nz : zs Finset.univ (A i) ≠ 0 := by rw [(row_data z₀) ha data]; omega
  obtain ⟨j,_,e⟩ := (zany z₀) (A i) nz
  have aij : G.Adj i j := Classical.byContradiction fun u => e (by simp [ha,u])
  obtain ⟨a,b,c,t,v,d,o,p,q,ex,ey,f,s,w⟩ := rank_numbers n k l m h
  obtain ⟨z,eq⟩ := (edge_subconstituent z₀) ha data st aij a b c t v d o p q ex ey f s
  exact w z eq

/-- The selected parameter sets cannot occur in a stable graph. -/
theorem no_stable_four_families (G : SimpleGraph (Fin n)) (k l m : ℤ)
    (h : (n=676 ∧ k=250 ∧ l=96 ∧ m=90) ∨
      (n=900 ∧ k=261 ∧ l=84 ∧ m=72) ∨
      (n=961 ∧ k=320 ∧ l=99 ∧ m=110) ∨
      (n=1369 ∧ k=576 ∧ l=245 ∧ m=240)) (data : ((∀ x, ((Finset.univ : Finset (Fin _)).val.countP (G.Adj x) : ℤ) = k) ∧
  ∀ x y, x ≠ y →
    ((Finset.univ : Finset (Fin _)).val.countP (fun i => G.Adj x i ∧ G.Adj y i) : ℤ) =
    if G.Adj x y then l else m)) :
    ¬Stable3WL G := by
  let zs : Finset (Fin n) → (Fin n → ℤ) → ℤ :=
    fun C f => ((List.finRange n).map fun i => if i ∈ C then f i else 0).sum
  have z₀ : zs = fun C f => ((List.finRange n).map fun i => if i ∈ C then f i else 0).sum := rfl
  exact (impossible_parameters z₀) h data

end LatinSquareTypes

section BinaryCharacters

variable {k : ℕ} {S : (Fin k → ℤ) → ℤ} {P : Fin k → Fin k → Fin k}
    {A : Fin k → Fin k → ℤ}

lemma sum_involution (hs : ∀ f, S f = ((List.finRange k).map f).sum)
    (g : Fin k → Fin k) (h : ∀ i, g (g i) = i) (f : Fin k → ℤ) :
    S (fun i => f (g i)) = S f := by
  have t (i : Fin k) : S (fun j => (if j = g i then 1 else 0) * f j) = f (g i) :=
    total_single hs (g i) f
  have e (i j : Fin k) : (if j = g i then 1 else 0) * f j =
      (if i = g j then 1 else 0) * f j := by
    have u : j = g i ↔ i = g j :=
      ⟨fun r => by rw [r,h],fun r => by rw [r,h]⟩
    simp only [u]
  have w := total_swap hs (fun i j => (if j = g i then 1 else 0) * f j)
  have b (j : Fin k) : S (fun i => (if j=g i then 1 else 0)*f j) = f j := by
    have p (i : Fin k) := e i j
    simp only [p,total_right hs,total_delta hs,Int.one_mul]
  simp only [t,b] at w
  exact w

lemma binary_fourier (hs : ∀ f, S f = ((List.finRange k).map f).sum)
    (inv : ∀ i j, P i (P i j) = j) {f g : Fin k → ℤ}
    (sq : ∀ i, f i * f i = 1) (a : ∀ i j, f (P i j) = f i * f j)
    (b : ∀ i j, g (P i j) = g i * g j)
    (h : S (fun j => f j * g j) ≠ 0) : f = g := by
  funext i
  have e := sum_involution hs (P i) (inv i) (fun j => f j*g j)
  have m (j : Fin k) : f (P i j) * g (P i j) = (f i*g i)*(f j*g j) := by
    rw [a,b]; grind only
  simp only [m,total_left hs] at e
  have w : f i * g i = 1 := Int.eq_of_mul_eq_mul_right h (e.trans (Int.one_mul _).symm)
  have := sq i
  grind only

lemma binary_resolution (hs : ∀ f, S f = ((List.finRange k).map f).sum)
    (sq : ∀ i j, A i j * A i j = 1)
    (o : ∀ i j, i ≠ j → S (fun u => A i u * A j u) = 0) (j : Fin k) :
    ∀ i, S (fun u => A u j * A u i) = (k:ℤ)*(if i=j then 1 else 0) := by
  let L := fun i => S (fun u => A u j * A u i)
  have full (u v : Fin k) : S (fun i => A u i * A v i) =
      (k:ℤ)*(if v=u then 1 else 0) := by
    by_cases e : v=u
    · subst v; simp only [sq,total_const hs,if_true]
    rw [o u v (Ne.symm e),if_neg e,Int.mul_zero]
  have z (u : Fin k) : S (fun i => A u i * L i) = (k:ℤ) * A u j := by
    have p (i : Fin k) : A u i * L i = S (fun v => A v j * (A u i * A v i)) := by
      unfold L
      rw [← total_left hs]
      apply congrArg S
      funext v
      grind only
    simp only [p]
    rw [total_swap hs]
    have e (v : Fin k) :
        S (fun i => A v j * (A u i * A v i)) =
        (k:ℤ) * ((if v=u then 1 else 0) * A v j) := by
      rw [total_left hs,full]; grind only
    simp only [e,total_left hs,total_single hs]
  have norm : S (fun i => L i ^ 2) = (k:ℤ)*k := by
    have e (i : Fin k) : L i ^ 2 = S (fun u => A u j * (A u i * L i)) := by
      simp only [← Int.mul_assoc,total_right hs]
      exact int_sq (L i)
    have u (v : Fin k) : S (fun i => A v j * (A v i * L i)) = k := by
      rw [total_left hs,z]
      have := sq v j
      grind only
    simp only [e]
    rw [total_swap hs]
    simp only [u,total_const hs]
  have diag : L j = k := by simp only [L,sq,total_const hs,Int.mul_one]
  let F := fun i => L i ^ 2 - ((k:ℤ)*k)*(if i=j then 1 else 0)
  have nn (i : Fin k) : 0 ≤ F i := by
    by_cases b : i=j
    · subst i; simp [F,diag,int_sq]
    simpa [F,b] using Int.sq_nonneg (L i)
  have zero : S F = 0 := by
    simp only [F,total_sub hs,total_left hs,total_delta hs,norm,Int.mul_one,Int.sub_self]
  intro i
  by_cases b : i=j
  · rw [b,if_pos rfl,Int.mul_one]
    exact diag
  have e := total_vanish hs F nn zero i
  simp only [F,if_neg b,Int.mul_zero,Int.sub_zero,int_sq,Int.mul_eq_zero] at e
  rw [if_neg b,Int.mul_zero]
  exact e.elim id id

lemma complete_characters (hs : ∀ f, S f = ((List.finRange k).map f).sum)
    (inv : ∀ i j, P i (P i j) = j)
    (sq : ∀ i j, A i j * A i j = 1) (inj : Function.Injective A)
    (mul : ∀ x i j, A x (P i j) = A x i * A x j)
    (f : Fin k → ℤ) (mf : ∀ i j, f (P i j) = f i * f j)
    (i : Fin k) (fi : f i ≠ 0) : ∃ y, A y = f := by
  have o (x y : Fin k) (ne : x ≠ y) : S (fun j => A x j * A y j) = 0 := by
    by_contra t
    exact ne (inj (binary_fourier hs inv (sq x) (mul x) (mul y) t))
  have b := binary_resolution hs sq o i
  have all : S (fun x => A x i * S (fun j => A x j * f j)) = (k:ℤ)*f i := by
    have e (x : Fin k) : A x i * S (fun j => A x j * f j) =
        S (fun j => A x i * A x j * f j) := by simp only [Int.mul_assoc,total_left hs]
    simp only [e]
    rw [total_swap hs]
    simp only [total_right hs,b]
    simp only [Int.mul_assoc,total_left hs,total_single hs]
  by_contra ne
  have z (x : Fin k) : S (fun j => A x j * f j) = 0 := by
    by_contra u
    exact ne ⟨x,binary_fourier hs inv (sq x) (mul x) mf u⟩
  simp only [z,Int.mul_zero,total_const hs] at all
  exact Int.mul_ne_zero (show (k:ℤ) ≠ 0 by have := i.isLt; omega) fi all.symm

end BinaryCharacters

section IncidenceCharacters

open scoped Classical

variable {n : ℕ} {k : ℕ} {I D : Type}

/-- A nonconstant symmetric array of local characters preserves every
choice of block signs. The local tables need not be supplied as bases. -/
theorem character_motion (G : SimpleGraph (Fin n))
    (lab : (I × Fin k) ≃ Fin n) (g : I → Fin k)
    (P : Fin k → Fin k → Fin k → Fin k)
    (A : I → Fin k → Fin k → ℤ) (b : I → I → ℤ)
    (inv : ∀ l i j, P l i (P l i j) = j)
    (sgn : ∀ t x j, A t x j * A t x j = 1)
    (mul : ∀ t x i j, A t x (P (g t) i j) = A t x i * A t x j)
    (row : ∀ t u x y, (if G.Adj (lab (t,x)) (lab (u,y)) then (-1:ℤ) else 1) =
      b t u * A t x (g u) * A u y (g t))
    (ε : Fin k → Fin k → ℤ)
    (es : ∀ i j, ε i j = ε j i)
    (eq : ∀ i j, ε i j * ε i j = 1)
    (em : ∀ l i j, ε l (P l i j) = ε l i * ε l j)
    (active : ∃ t j, ε (g t) j ≠ 1) : (∃ f : G ≃g G, ∃ v, f v ≠ v) := by
  by_contra rig
  have inj (t : I) : Function.Injective (A t) := by
    intro x y e
    by_contra ne
    have d : lab (t,x) ≠ lab (t,y) := fun u => ne (congrArg Prod.snd (lab.injective u))
    apply rig
    apply twin_motion d
    intro z _ _
    obtain ⟨⟨u,i⟩,rfl⟩ := lab.surjective z
    have w := row t u x i
    rw [e,← row t u y i] at w
    split at w <;> split at w <;> grind
  let S := fun f : Fin k → ℤ => ((List.finRange k).map f).sum
  have hs (f : Fin k → ℤ) : S f = ((List.finRange k).map f).sum := rfl
  have existsRow (t : I) (x : Fin k) :
      ∃ y, A t y = fun j => ε (g t) j * A t x j := by
    apply complete_characters hs (inv (g t)) (sgn t) (inj t) (mul t) _ _ (g t)
    · exact Int.mul_ne_zero
        (fun h => by have a := eq (g t) (g t); rw [h] at a; contradiction)
        (fun h => by have a := sgn t x (g t); rw [h] at a; contradiction)
    · intro i j
      rw [em,mul]
      grind only
  let f := fun t x => Classical.choose (existsRow t x)
  have mov (t : I) (x j : Fin k) : A t (f t x) j = ε (g t) j * A t x j :=
    congrFun (Classical.choose_spec (existsRow t x)) j
  have flip (t : I) (x : Fin k) : f t (f t x) = x := by
    apply inj
    funext i
    rw [mov,mov,← Int.mul_assoc,eq,Int.one_mul]
  let σ := fun i => lab ((lab.symm i).1, f (lab.symm i).1 (lab.symm i).2)
  have step (t : I) (x : Fin k) : σ (lab (t,x)) = lab (t,f t x) := by simp [σ]
  have invσ (i : Fin n) : σ (σ i) = i := by
    obtain ⟨⟨t,x⟩,rfl⟩ := lab.surjective i
    simp only [σ,Equiv.symm_apply_apply,flip]
  have edge (i j : Fin n) : G.Adj (σ i) (σ j) ↔ G.Adj i j := by
    obtain ⟨⟨t,x⟩,rfl⟩ := lab.surjective i
    obtain ⟨⟨u,y⟩,rfl⟩ := lab.surjective j
    rw [step,step]
    have e := row t u (f t x) (f u y)
    rw [mov,mov,es (g u) (g t)] at e
    have a := row t u x y
    have w := eq (g t) (g u)
    have e' : (if G.Adj (lab (t,f t x)) (lab (u,f u y)) then (-1:ℤ) else 1) =
        (if G.Adj (lab (t,x)) (lab (u,y)) then (-1:ℤ) else 1) := by
      rw [e,a]; grind only
    split at e' <;> split at e' <;> grind
  obtain ⟨t,j,r⟩ := active
  apply rig
  refine ⟨RelIso.mk ⟨σ,σ,invσ,invσ⟩ (fun {i j} => edge i j), lab (t,j),?_⟩
  change σ (lab (t,j)) ≠ lab (t,j)
  rw [step]
  intro h
  have a := mov t j j
  rw [show f t j = j from congrArg Prod.snd (lab.injective h)] at a
  apply r
  exact Int.eq_of_mul_eq_mul_right
    (show A t j j ≠ 0 from fun h => by have e := sgn t j j; rw [h] at e; contradiction)
    (a.symm.trans (Int.one_mul _).symm)

/-- Over the binary field the intersection vector of two members has
the same coordinates from both sides. Any coordinate that occurs on an
intersection supplies the characters in the preceding result. -/
theorem binary_incidence_motion (G : SimpleGraph (Fin n))
    (lab : (I × Fin k) ≃ Fin n) (g : I → Fin k)
    (P : Fin k → Fin k → Fin k → Fin k)
    (A : I → Fin k → Fin k → ℤ) (b : I → I → ℤ)
    (inv : ∀ l i j, P l i (P l i j) = j)
    (sgn : ∀ t x j, A t x j * A t x j = 1)
    (mul : ∀ t x i j, A t x (P (g t) i j) = A t x i * A t x j)
    (row : ∀ t u x y, (if G.Adj (lab (t,x)) (lab (u,y)) then (-1:ℤ) else 1) =
      b t u * A t x (g u) * A u y (g t))
    (v : Fin k → Fin k → D → Bool)
    (sym : ∀ i j, v i j = v j i)
    (binary : ∀ l i j d, v l (P l i j) d = Bool.xor (v l i d) (v l j d))
    (active : ∃ t j d, v (g t) j d = true) : (∃ f : G ≃g G, ∃ v, f v ≠ v) := by
  obtain ⟨t,j,d,e⟩ := active
  let ε := fun i j => if v i j d then (-1:ℤ) else 1
  apply character_motion G lab g P A b inv sgn mul row ε
  · intro i j
    unfold ε
    rw [sym i j]
  · intro i j
    unfold ε
    split <;> decide
  · intro l i j
    unfold ε
    rw [binary]
    cases v l i d <;> cases v l j d <;> decide
  · exact ⟨t,j,by simp [ε,e]⟩

/-- This also works after a change of the origin by a fixed bit. -/
theorem binary_quotient_motion (G : SimpleGraph (Fin n))
    (lab : (I × Fin k) ≃ Fin n) (g : I → Fin k)
    (P : Fin k → Fin k → Fin k → Fin k)
    (A : I → Fin k → Fin k → ℤ) (b : I → I → ℤ)
    (inv : ∀ l i j, P l i (P l i j) = j)
    (sgn : ∀ t x j, A t x j * A t x j = 1)
    (mul : ∀ t x i j, A t x (P (g t) i j) = A t x i * A t x j)
    (row : ∀ t u x y, (if G.Adj (lab (t,x)) (lab (u,y)) then (-1:ℤ) else 1) =
      b t u * A t x (g u) * A u y (g t))
    (q : Fin k → Bool) (w : Bool)
    (lin : ∀ l i j, q (P l i j) = Bool.xor w (Bool.xor (q l) (Bool.xor (q i) (q j))))
    (sur : ∀ r : Bool, ∃ j, q j = r) (t : I) : (∃ f : G ≃g G, ∃ v, f v ≠ v) := by
  let v := fun i j (_ : Unit) => Bool.xor w (Bool.xor (q i) (q j))
  apply binary_incidence_motion G lab g P A b inv sgn mul row v
  · intro i j
    funext u
    unfold v
    cases q i <;> cases q j <;> rfl
  · intro l i j _
    unfold v
    rw [lin]
    cases w <;> cases q l <;> cases q i <;> cases q j <;> decide
  · obtain ⟨j,hj⟩ := sur (!(Bool.xor w (q (g t))))
    refine ⟨t,j,(),?_⟩
    unfold v
    rw [hj]
    cases w <;> cases q (g t) <;> decide

end IncidenceCharacters

section AnnihilatorCounts

open scoped Classical

variable {n : ℕ} {zs : Finset (Fin n) → (Fin n → ℤ) → ℤ}
  (z₀ : zs = fun C f => ((List.finRange n).map fun i => if i ∈ C then f i else 0).sum)

variable {K L B : Finset (Fin n)}

include z₀ in
lemma character_product_bound (op : Fin n → Fin n → Fin n)
    (inv : ∀ x y, op x (op x y) = y)
    (distance : ∀ x y z, op (op x z) (op y z) = op x y)
    (ks : K ⊆ B) (ls : L ⊆ B)
    (k : ∀ x ∈ K, ∀ y ∈ K, op x y ∈ K)
    (l : ∀ x ∈ L, ∀ y ∈ L, op x y ∈ L)
    (b : ∀ x ∈ B, ∀ y ∈ B, op x y ∈ B) :
    (K.card : ℤ) * L.card ≤ (B.card : ℤ)*(K ∩ L).card := by
  let U := fun z => K.filter fun x => op x z ∈ L
  have cnt (z : Fin n) : (U z).card ≤ (K ∩ L).card := by
    by_cases e : (U z).card=0
    · omega
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero e)
    obtain ⟨a,c⟩ := Finset.mem_filter.mp hv
    have inc : (U z).image (op v) ⊆ K ∩ L := by
      intro t ht
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨d,g⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_inter.mpr ⟨k _ a _ d,by rw [← distance v x z]; exact l _ c _ g⟩
    have inj : Function.Injective (op v) :=
      fun i j h => (inv v i).symm.trans ((congrArg (op v) h).trans (inv v j))
    rw [← Finset.card_image_of_injective (U z) inj]
    exact Finset.card_le_card inc
  have val (x : Fin n) : zs Finset.univ (fun z => if op x z ∈ L then 1 else 0) =
      (L.card : ℤ) :=
    (sum_involution (zu z₀) _ (inv x) (fun i => if i ∈ L then 1 else 0)).trans (total_set (zu z₀) L)
  have t : zs Finset.univ (fun z => (U z).card) = (K.card : ℤ)*L.card := by
    have f (z : Fin n) : ((U z).card : ℤ) =
        zs K (fun x => if op x z ∈ L then 1 else 0) := ((zcard z₀) _ _).symm
    simp only [f]
    rw [(zswap z₀),(zval z₀) _ _ (fun i _ => val i)]
  rw [← t,← total_set (zu z₀) B,← (zr z₀)]
  apply (zle z₀)
  intro z _
  by_cases m : z ∈ B
  · rw [if_pos m,Int.one_mul]
    exact Int.ofNat_le.mpr (cnt z)
  have e : (U z).card = 0 := by
    by_contra ne
    obtain ⟨y,hy⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero ne)
    obtain ⟨d,g⟩ := Finset.mem_filter.mp hy
    apply m
    rw [← inv y z]
    exact b _ (ks d) _ (ls g)
  rw [e,if_neg m]
  simp

include z₀ in
lemma period_size (P : Fin n → Fin n → Fin n) (f : Fin n → ℤ)
    (inv : ∀ x y, P x (P x y) = y) (com : ∀ x y, P x y = P y x)
    (dist : ∀ x y z, P (P x z) (P y z) = P x y)
    (sq : ∀ i, f i * f i = 1)
    (h : ∀ x, x ∈ K ↔ ∀ y, f (P x y) = f x * f y)
    (bad : ∃ x y, f (P x y) ≠ f x * f y) :
    4 * (K.card : ℤ) ≤ n := by
  obtain ⟨x,y,ne⟩ := bad
  have closed (a : Fin n) (ha : a ∈ K) (b : Fin n) (hb : b ∈ K) : P a b ∈ K := by
    apply (h _).mpr
    intro z
    have e : P (P a b) z = P a (P b z) := by
      rw [← dist a (P b z) b,com (P b z) b,inv]
    rw [e,(h a).mp ha,(h b).mp hb,(h a).mp ha]
    grind only
  have nx : x ∉ K := fun v => ne (((h x).mp v) y)
  have ny : y ∉ K := by
    intro v
    apply ne
    rw [com,(h y).mp v,Int.mul_comm]
  have nz : P x y ∉ K := by
    intro v
    have q := (h _).mp v y
    rw [com (P x y) y,com x y,inv] at q
    rw [com y x] at q
    have t := sq y
    apply ne
    grind only
  have a (u v : Fin n) (s : v ∉ K) (r : u ∈ K) : P v u ∉ K := by
    intro t
    apply s
    rw [← inv u v,com u v]
    exact closed _ r _ t
  have d (u v t : Fin n) (s : P u v ∉ K) (r : P u t ∈ K) : P v t ∉ K := by
    intro q
    apply s
    rw [← dist u v t]
    exact closed _ r _ q
  let w := fun i => if i ∈ K then (1:ℤ) else 0
  have point (i : Fin n) (_ : i ∈ Finset.univ) :
      w i + w (P x i) + w (P y i) + w (P (P x y) i) ≤ 1 := by
    have ey : P y (P x y) ∉ K := by rw [com x y,inv]; exact nx
    by_cases m : i ∈ K
    · simp [w,m,a _ _ nx m,a _ _ ny m,a _ _ nz m]
    by_cases g : P x i ∈ K
    · simp [w,m,g,d _ _ i nz g,d _ _ i (show P x (P x y) ∉ K by rw [inv]; exact ny) g]
    by_cases k : P y i ∈ K
    · simp [w,m,g,k,d _ _ i ey k]
    simp [w,m,g,k]
    split <;> decide
  have total := (zle z₀) point
  have eq (v : Fin n) := sum_involution (zu z₀) (P v) (inv v) w
  have hw : zs Finset.univ w = K.card := total_set (zu z₀) K
  simp only [(zadd z₀),eq,hw,total_const (zu z₀)] at total
  omega

lemma product_tangent (a b c : ℤ) (u : 0 < a) (v : 0 ≤ b) (w : 0 ≤ c)
    (h : a*a ≤ b*c) : 45*a ≤ 8*(b+8*c) := by
  by_contra t
  have y := Int.mul_self_le_mul_self (show 0 ≤ 8*(b+8*c) by omega)
    (show 8*(b+8*c) ≤ 45*a by omega)
  have e : 8*(b+8*c)*(8*(b+8*c)) = 64*((b-8*c)^2) + 2048*(b*c) := by grind only
  have r : 45*a*(45*a) = 2025*(a*a) := by grind only
  have p := Int.sq_nonneg (b-8*c)
  have q := Int.mul_pos u u
  omega

include z₀ in
lemma incidence_upper (s : Fin n → Finset (Fin n)) (T Z : Finset (Fin n))
    (small : ∀ i ∈ T, i ∉ Z →
      4 * (((Finset.univ.filter (fun x => i ∈ s x)).card) : ℤ) ≤ n) :
    4 * zs Finset.univ (fun x => ((T ∩ s x).card : ℤ)) ≤
      (n:ℤ) * T.card + 3*n*(T ∩ Z).card := by
  have cols (x : Fin n) : ((T ∩ s x).card : ℤ) =
      zs T (fun i => if i ∈ s x then 1 else 0) := by
    rw [(zcard z₀)]
    congr 1
  have row (i : Fin n) (hi : i ∈ T) : 4 *
      zs Finset.univ (fun x => if i ∈ s x then 1 else 0) ≤
      (n:ℤ) + (3*(n:ℤ))*(if i ∈ Z then 1 else 0) := by
    rw [(zcard z₀)]
    by_cases a : i ∈ Z
    · have u := Finset.card_filter_le Finset.univ (fun x => i ∈ s x)
      rw [Finset.card_univ,Fintype.card_fin] at u
      rw [if_pos a]; omega
    rw [if_neg a]
    have := small i hi a
    omega
  have t : T.filter (fun i => i ∈ Z) = T ∩ Z := by ext; simp
  have le := (zle z₀) row
  rw [(zl z₀),(zadd z₀),(zconst z₀),(zl z₀),(zcard z₀),t,Int.mul_comm (T.card:ℤ)] at le
  simp only [cols]
  rw [(zswap z₀)]
  exact le

include z₀ in
lemma sparse_character (op : Fin n → Fin n → Fin n)
    (inv : ∀ x y, op x (op x y) = y)
    (dist : ∀ x y z, op (op x z) (op y z) = op x y)
    (A : Fin n → Finset (Fin n)) (B : Fin n → Fin n → Finset (Fin n)) (o : Fin n)
    (size : ∀ x, 7 ≤ (A x).card ∧ n ≤ 8*(A x).card)
    (cls : ∀ x, ∀ i ∈ A x, ∀ j ∈ A x, op i j ∈ A x)
    (more : ∀ x y, A x ⊆ B x y ∧ A y ⊆ B x y ∧
      ∀ i ∈ B x y, ∀ j ∈ B x y, op i j ∈ B x y)
    (few : ∀ x i, i ∉ A x →
      4 * (((Finset.univ.filter (fun y => i ∈ B x y)).card) : ℤ) ≤ n) :
    ∃ i, i ≠ o ∧ ∀ x, i ∈ A x := by
  by_contra none
  obtain ⟨x,_,low⟩ := choose_min (fun _ : Fin n => True) (fun y => ((A y).card : ℤ))
    (by intro y; omega) ⟨o,trivial⟩
  let a := ((A x).card : ℤ)
  have u : 7 ≤ a ∧ (n:ℤ) ≤ 8*a := by have := size x; unfold a; omega
  have ub := (incidence_upper z₀) (B x) Finset.univ (A x) (fun i _ => few x i)
  simp only [Finset.univ_inter,Finset.card_univ,Fintype.card_fin] at ub
  have u0 (i : Fin n) (_ : i ∈ A x) (e : i ∉ ({o} : Finset (Fin n))) :
      4 * ((Finset.univ.filter (fun y => i ∈ A y)).card : ℤ) ≤ n := by
    obtain ⟨z,hz⟩ : ∃ z, i ∉ A z :=
      Classical.byContradiction fun h => none ⟨i,fun t => e (by simp [t]),
        fun y => Classical.byContradiction fun hy => h ⟨y,hy⟩⟩
    have le : (Finset.univ.filter (fun y => i ∈ A y)) ⊆
        (Finset.univ.filter (fun y => i ∈ B z y)) := by
      intro y hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(more z y).2.1 (Finset.mem_filter.mp hy).2⟩
    have c := Finset.card_le_card le
    have t := few z i hz
    omega
  have ua := (incidence_upper z₀) A (A x) {o} u0
  have b : ((A x ∩ {o}).card : ℤ) ≤ 1 := by
    have := Finset.card_le_card (Finset.inter_subset_right (s₁ := A x) (s₂ := ({o} : Finset (Fin n))))
    rw [Finset.card_singleton] at this
    omega
  have point (y : Fin n) (_ : y ∈ Finset.univ) :
      45*a ≤ 8*(((B x y).card:ℤ)+8*((A x ∩ A y).card:ℤ)) := by
    obtain ⟨i,j,g⟩ := more x y
    apply product_tangent _ _ _ (by omega) (by omega) (by omega)
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_left (low y trivial) (by omega : 0 ≤ a))
      ((character_product_bound z₀) op inv dist i j (cls x) (cls y) g)
  have z := (zle z₀) point
  rw [total_const (zu z₀),(zl z₀),(zadd z₀),(zl z₀)] at z
  have h := Int.mul_le_mul_of_nonneg_left b (by omega : 0 ≤ 3*(n:ℤ))
  have en : (n:ℤ) * (45*a) ≤ (n:ℤ)*(2*(n:ℤ)+22*a+48) := by
    have e : (n:ℤ)*(2*(n:ℤ)+22*a+48) =
        2*((n:ℤ)*n)+2*(3*(n:ℤ)*a)+16*((n:ℤ)*a)+16*(3*n*1) := by grind only
    rw [e]
    unfold a at *
    omega
  have f := Int.le_of_mul_le_mul_left en (by have := o.isLt; omega)
  omega

end AnnihilatorCounts

section LocalToGlobal

open scoped Classical

variable {n : ℕ} {zs : Finset (Fin n) → (Fin n → ℤ) → ℤ}
  (z₀ : zs = fun C f => ((List.finRange n).map fun i => if i ∈ C then f i else 0).sum)

variable {P : Fin n → Fin n → Fin n → Fin n}

include z₀ in
lemma local_character_count
    (op : Fin n → Fin n → Fin n) (o : Fin n)
    (inv : ∀ x y, op x (op x y) = y)
    (dist : ∀ x y z, op (op x z) (op y z) = op x y)
    (qinv : ∀ i x y, P i x (P i x y) = y)
    (qs : ∀ i x y, P i x y = P x i y)
    (qc : ∀ i x y, P i x y = P i y x)
    (qd : ∀ i x y z, P i (P i x z) (P i y z) = P i x y)
    (H : Fin n → Fin n → ℤ) (sg : ∀ i j, H i j * H i j = 1)
    (hh : ∀ i j x, H (op i j) x = H i x * H j x)
    (size : ∀ x,
      let L := Finset.univ.filter (fun i =>
        ∀ y z, H i (P x y z) = H i x * H i y * H i z)
      7 ≤ L.card ∧ n ≤ 8 * L.card) :
    ∃ i, i ≠ o ∧ ∀ x y z, H i (P x y z) = H i x * H i y * H i z := by
  let A := fun x => Finset.univ.filter fun i =>
    ∀ y z, H i (P x y z) = H i x * H i y * H i z
  let B := fun x y => Finset.univ.filter fun i =>
    ∀ z, H i (P x y z) = H i x * H i y * H i z
  have al (x i : Fin n) : i ∈ A x ↔ ∀ y z, H i (P x y z) = H i x * H i y * H i z := by
    simp only [A,Finset.mem_filter,Finset.mem_univ,true_and]
  have bl (x y i : Fin n) : i ∈ B x y ↔ ∀ z, H i (P x y z) = H i x * H i y * H i z := by
    simp only [B,Finset.mem_filter,Finset.mem_univ,true_and]
  have cls (x y : Fin n) (i : Fin n) (hi : i ∈ B x y) (j : Fin n) (hj : j ∈ B x y) :
      op i j ∈ B x y := by
    apply (bl x y _).mpr
    intro z
    simp only [hh,(bl x y _).mp hi z,(bl x y _).mp hj z]
    grind only
  have m (x y : Fin n) : A x ⊆ B x y ∧ A y ⊆ B x y := by
    refine ⟨fun i h => (bl _ _ _).mpr ((al _ _).mp h y),?_⟩
    intro i h
    apply (bl _ _ _).mpr
    intro z
    rw [qs,(al _ _).mp h x z,Int.mul_comm (H i y) (H i x)]
  have s (x : Fin n) (i : Fin n) (a : i ∈ A x) (j : Fin n) (b : j ∈ A x) :
      op i j ∈ A x := by
    apply (al _ _).mpr
    intro y
    exact (bl _ _ _).mp (cls x y i ((m x y).1 a) j ((m x y).1 b))
  have p (x i : Fin n) (u : i ∉ A x) :
      4 * (((Finset.univ.filter (fun y => i ∈ B x y)).card) : ℤ) ≤ n := by
    let f := fun z => H i x * H i z
    have t (y z : Fin n) : H i (P x y z) = H i x * H i y * H i z ↔
        f (P x y z) = f y * f z := by
      have q := sg i x
      unfold f
      constructor
      · intro e; rw [e]; grind only
      · intro e
        apply Int.eq_of_mul_eq_mul_left (show H i x ≠ 0 by intro r; rw [r] at q; contradiction)
        rw [e]; grind only
    apply (period_size z₀) (P x) f (qinv x) (qc x) (qd x)
    · intro y
      unfold f
      have a := sg i x
      have b := sg i y
      grind only
    · intro y
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,bl,t]
    · by_contra e
      exact u ((al x i).mpr fun y z => (t y z).mpr
        (Classical.byContradiction fun ne => e ⟨y,z,ne⟩))
  obtain ⟨i,ne,valid⟩ := (sparse_character z₀) op inv dist A B o size s
    (fun x y => ⟨(m x y).1,(m x y).2,cls x y⟩) p
  exact ⟨i,ne,fun x => (al x i).mp (valid x)⟩

/-- A local abundance of binary characters forces a motion, in any order. -/
theorem plentiful_characters {m : ℕ} {I : Type} (G : SimpleGraph (Fin m))
    (op : Fin n → Fin n → Fin n) (o : Fin n)
    (inv : ∀ x y, op x (op x y) = y)
    (dist : ∀ x y z, op (op x z) (op y z) = op x y)
    (qinv : ∀ i x y, P i x (P i x y) = y)
    (qs : ∀ i x y, P i x y = P x i y)
    (qc : ∀ i x y, P i x y = P i y x)
    (qd : ∀ i x y z, P i (P i x z) (P i y z) = P i x y)
    (H : Fin n → Fin n → ℤ) (sg : ∀ i j, H i j * H i j = 1)
    (hh : ∀ i j x, H (op i j) x = H i x * H j x)
    (size : ∀ x,
      let L := Finset.univ.filter (fun i =>
        ∀ y z, H i (P x y z) = H i x * H i y * H i z)
      7 ≤ L.card ∧ n ≤ 8 * L.card)
    (nontrivial : ∀ i, i ≠ o → ∃ x y, H i x ≠ H i y)
    (lab : (I × Fin n) ≃ Fin m) (g : I → Fin n)
    (A : I → Fin n → Fin n → ℤ) (b : I → I → ℤ)
    (sgn : ∀ t x j, A t x j * A t x j = 1)
    (mul : ∀ t x i j, A t x (P (g t) i j) = A t x i * A t x j)
    (row : ∀ t u x y, (if G.Adj (lab (t,x)) (lab (u,y)) then (-1:ℤ) else 1) =
      b t u * A t x (g u) * A u y (g t))
    (t : I) : (∃ f : G ≃g G, ∃ v, f v ≠ v) := by
  let zs : Finset (Fin n) → (Fin n → ℤ) → ℤ :=
    fun C f => ((List.finRange n).map fun i => if i ∈ C then f i else 0).sum
  have z₀ : zs = fun C f => ((List.finRange n).map fun i => if i ∈ C then f i else 0).sum := rfl
  obtain ⟨i,ne,gg⟩ := (local_character_count z₀) op o inv dist qinv qs qc qd H sg hh size
  let ε := fun x y => H i x * H i y
  apply character_motion G lab g P A b qinv sgn mul row ε
  · intro x y; exact Int.mul_comm _ _
  · intro x y
    unfold ε
    have a := sg i x
    have b := sg i y
    grind only
  · intro x y z
    unfold ε
    rw [gg]
    grind only
  · obtain ⟨x,y,d⟩ := nontrivial i ne
    by_contra h
    have w (z : Fin n) : H i (g t) * H i z = 1 :=
      Classical.byContradiction fun e => h ⟨t,z,e⟩
    apply d
    apply Int.eq_of_mul_eq_mul_left (show H i (g t) ≠ 0 by
      intro e
      have u := sg i (g t)
      rw [e] at u
      contradiction)
    rw [w,w]

end LocalToGlobal

section CoordinateTables

lemma scan_complete (b : ℕ) (p : ℕ → Bool) (h : ∀ i, i<b → p i=true) :
    Nat.rec (motive := fun _ => Bool) true (fun i r => p i && r) b=true := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change (p b && Nat.rec (motive := fun _ => Bool) true (fun i r => p i && r) b) = true
    exact (Bool.and_eq_true _ _).mpr ⟨h b (by omega),ih (fun i hi => h i (by omega))⟩

lemma xor_small {x y : ℕ} (a : x < 32) (b : y < 32) : x ^^^ y < 32 :=
  Nat.xor_lt_two_pow (n := 5) a b

lemma table_force (A : ℕ → ℕ) (rule : ∀ x y z h : ℕ, x<32 → y<32 → z<32 → h<32 → x ^^^ y = z →
      let w := A x ^^^ A y ^^^ A z
      (A h=w ∨ A (h ^^^ x)=w ^^^ A x ∨ A (h ^^^ y)=w ^^^ A y ∨ A (h ^^^ z)=w ^^^ A z) →
      A h=w ∧ A (h ^^^ x)=w ^^^ A x ∧ A (h ^^^ y)=w ^^^ A y ∧ A (h ^^^ z)=w ^^^ A z)
    (S : ℕ → ℕ × ℕ) (ok : ∀ i, (S i).1 < 32 ∧ A (S i).1 = (S i).2)
    (i j k t h : ℕ)
    (u : h<32) (e : (S i).1 ^^^ (S j).1 = (S k).1)
    (link :
      let w := (S i).2 ^^^ (S j).2 ^^^ (S k).2
      (S t) = (h,w) ∨ S t = (h ^^^ (S i).1,w ^^^ (S i).2) ∨
      S t = (h ^^^ (S j).1,w ^^^ (S j).2) ∨ S t = (h ^^^ (S k).1,w ^^^ (S k).2)) :
    let w := (S i).2 ^^^ (S j).2 ^^^ (S k).2
    A h=w ∧ A (h ^^^ (S i).1)=w ^^^ (S i).2 ∧
      A (h ^^^ (S j).1)=w ^^^ (S j).2 ∧ A (h ^^^ (S k).1)=w ^^^ (S k).2 := by
  have a := rule _ _ _ h (ok i).1 (ok j).1 (ok k).1 u e
  simp only [(ok i).2,(ok j).2,(ok k).2] at a
  apply a
  have st := (ok t).2
  rcases link with d | d | d | d <;> rw [d] at st
  · exact .inl st
  · exact .inr (.inl st)
  · exact .inr (.inr (.inl st))
  · exact .inr (.inr (.inr st))

lemma table_conflict (A : ℕ → ℕ)
    (inj : ∀ i j, i<32 → j<32 → A i = A j → i=j)
    (S : ℕ → ℕ × ℕ) (ok : ∀ i, (S i).1 < 32 ∧ A (S i).1 = (S i).2) (i j : ℕ)
    (bad : ¬((S i).1 = (S j).1 ↔ (S i).2 = (S j).2)) : False := by
  apply bad
  rw [← (ok i).2,← (ok j).2]
  exact ⟨congrArg A,inj _ _ (ok i).1 (ok j).1⟩

/- Acyclic implication tables for two normalized coordinate charts.
Every use of a stored state is checked against a strictly earlier row. -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 9000 in
theorem separate_charts (A : ℕ → ℕ)
    (bound : ∀ i, i<32 → A i<32)
    (inj : ∀ i j, i<32 → j<32 → A i = A j → i=j)
    (rule : ∀ x y z h : ℕ, x<32 → y<32 → z<32 → h<32 → x ^^^ y = z →
      let w := A x ^^^ A y ^^^ A z
      (A h=w ∨ A (h ^^^ x)=w ^^^ A x ∨ A (h ^^^ y)=w ^^^ A y ∨ A (h ^^^ z)=w ^^^ A z) →
      A h=w ∧ A (h ^^^ x)=w ^^^ A x ∧ A (h ^^^ y)=w ^^^ A y ∧ A (h ^^^ z)=w ^^^ A z)
    (base : (A 0 = 0 ∧ A 1 = 1 ∧ A 2 = 2 ∧ A 3 = 7 ∧ A 4 = 4 ∧ A 5 = 5 ∧ A 6 = 6 ∧ A 7 = 3 ∧ A 8 = 8 ∧ A 12 = 13 ∧ A 9 = 9 ∧ A 13 = 12 ∧ A 10 = 16 ∧ A 16 = 10) ∨
            (A 0 = 0 ∧ A 1 = 1 ∧ A 2 = 2 ∧ A 3 = 7 ∧ A 4 = 4 ∧ A 5 = 5 ∧ A 6 = 6 ∧ A 7 = 3 ∧ A 8 = 8 ∧ A 12 = 28 ∧ A 16 = 16 ∧ A 20 = 20 ∧ A 24 = 24 ∧ A 28 = 12)) :
    A 12 = 28 ∧
    (∀ x y, x<32 → y<32 →
      let d := A x ^^^ A y ^^^ A (x ^^^ y)
      d=0 ∨ d=4 ∨ d=16 ∨ d=20) ∧
    (∀ x, x<32 → x%4 ≠ 0 →
      (∃ i, i<32 ∧ A x ^^^ A i ^^^ A (x ^^^ i) = 16) ∧
      ∃ j, j<32 ∧ (A x ^^^ A j ^^^ A (x ^^^ j) = 4 ∨ A x ^^^ A j ^^^ A (x ^^^ j) = 20)) := by
  let allb := fun (n : ℕ) (p : ℕ → Bool) =>
    Nat.rec (motive := fun _ => Bool) true (fun i r => p i && r) n
  let cell := fun (U i : ℕ) => ((U >>> (10*i)) % 32, ((U >>> (10*i))/32) % 32)
  let put := fun (U x y : ℕ) => 1024*U + 32*y + x
  let push := fun (U i j k h w : ℕ) =>
    let S := cell U
    put (put (put (put U (h ^^^ (S k).1) (w ^^^ (S k).2))
      (h ^^^ (S j).1) (w ^^^ (S j).2))
      (h ^^^ (S i).1) (w ^^^ (S i).2)) h w
  let read := fun (page stride slot mask : ℕ) => (page >>> (stride*slot)) &&& mask
  let state := fun k => read 0xce6314a421c62103398c52908718841080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000067318a5210e310819cc62948438c4208400ca539c6231840000000000000000000000000000000000000000000000000000000000000000000000000003398c52908718840ce6314a421c621042006529ce3118c21d6b7b8c56b080000000000000000000000000000000000000000000000000000000000000019cc62948438c42067318a5210e310821003294e7188c610eb5bdc62b58434a56b1894a1000000000000000000000000000000000000000000000000000003398c52908718840ce6314a421c621042006529ce3118c21d6b7b8c56b08694ad63129421e775a3390800000000000000000000000000000000000000000067318a5210e310819cc62948438c4208400ca539c6231843ad6f718ad610d295ac6252843ceeb467211dec62d6840000000000000000000000000000003398c52908718840ce6314a421c621042006529ce3118c21d6b7b8c56b08694ad63129421e775a33908ef6316b421f5bf78c5e7080000000000000000000067318a5210e310819cc62948438c4208400ca539c6231843ad6f718ad610d295ac6252843ceeb467211dec62d6843eb7ef18bce10dbfce294840000000000ce6314a421c62103398c52908718841080194a738c4630875adee315ac21a52b58c4a50879dd68ce423bd8c5ad087d6fde3179c21b7f9c52908bfe313bc200000000000000000000000000000019cc62948438c42067318a5210e310821003294e7188c610eb5bdc62b58434a56b1894a10f3bad19c8477b18b5a107ad9cfee7784000000000000000000003398c52908718840ce6314a421c621042006529ce3118c21d6b7b8c56b08694ad63129421e775a33908ef6316b420f5b39fdcef086feef56b4a000000000067318a5210e310819cc62948438c4208400ca539c6231843ad6f718ad610d295ac6252843ceeb467211dec62d6841eb673fb9de10dfddead6945bf8cbce10000000000000000000000000000000000000000000000000000000000000003398c52908718840ce6314a421c621042006529ce3118c21d6b7b8c56b08295ef37b3bd28000000000000000000000000000000000000000000000000000067318a5210e310819cc62948438c4208400ca539c6231843ad6f718ad61052bde6f677a51cee3252840000000000000000000000000000000000000000000ce6314a421c62103398c52908718841080194a738c4630875adee315ac20a57bcdecef4a39dc64a5085e76b042420000000000000000000000000000000019cc62948438c42067318a5210e310821003294e7188c610eb5bdc62b58414af79bd9de9473b8c94a10bced608484d69399de9400000000000000000000ce6314a421c62103398c52908718841080194a738c4630875adee315ac20a57bcdecef4a39dc64a5085e76b042426b49ccef4a7d6bffbd5ad2800000000019cc62948438c42067318a5210e310821003294e7188c610eb5bdc62b58414af79bd9de9473b8c94a10bced608484d69399de94fad7ff7ab5a536feb4c6213398c52908718840ce6314a421c621042006529ce3118c21d6b7b8c56b08295ef37b3bd28e77192942179dac10909ad2733bd29f5affef56b4a6dfd698c423f7ad56b4a0000000000000000000067318a5210e310819cc62948438c4208400ca539c6231843ad6f718ad61052bde6f677a51cee3252842f3b58212135a4e677a51eb5bdce294840000000000ce6314a421c62103398c52908718841080194a738c4630875adee315ac20a57bcdecef4a39dc64a5085e76b042426b49ccef4a3d6b7b9c52909bfb7b6b5299cc62948438c42067318a5210e310821003294e7188c610eb5bdc62b58414af79bd9de9473b8c94a10bced608484d69399de947ad6f738a52137f6f6d6a53fbd68a5210000000000000000000000000000000000000000000000000000000000000000000000000003398c52908718840ce6314a421c621042006529ce3118c217698db5f6ead00000000000000000000000000000000000000000000000000000000000000000000000000067318a5210e310819cc62948438c4208400ca539c6231842cd38f4eec97f000000000000000000000000000000000000000000000000000000000000000000000000000ce6314a421c62103398c52908718841080194a738c463084da217dfd9bbc0000000000000000000000000000000000000000000000000000000000000000000000000019cc62948438c42067318a5210e310821003294e7188c61093467f2bb67ec000000000000000000000000000000000000000000000000000000000000000000000000003398c52908718840ce6314a421c621042006529ce3118c20d6f7ace463080000000000000000000000000000000000000000000000000000000000000019cc62948438c42067318a5210e310821003294e7188c6106b7bd67231843f5bdebf1094a000000000000000000000000000000000000000000000000000000000000003398c52908718840ce6314a421c621042006529ce3118c20d6f7ace463087ab6957433ade0000000000000000000000000000000000000000000000000000000000000067318a5210e310819cc62948438c4208400ca539c6231841adef59c8c610dd673aecc673800000000000000000000000000000000000000000000000000000000000000ce6314a421c62103398c52908718841080194a738c4630835bdeb3918c21aacad5f1c6f580000000000000000000000000000000000000000000000000000000000000000000000019cc62948438c42067318a5210e310821003294e7188c6106b7bd67231842b5000000000000000000000000000000000000000000000000000000000000003398c52908718840ce6314a421c621042006529ce3118c20d6f7ace463083ea71d572b6bc0000000000000000000000000000000000000000000000000000000000000067318a5210e310819cc62948438c4208400ca539c6231841adef59c8c610754c6aba73dec00000000000000000000000000000000000000000000000000000000000000ce6314a421c62103398c52908718841080194a738c4630835bdeb3918c20ba8cf57da5ed0000000000000000000000000000000000000000000000000000000000000019cc62948438c42067318a5210e310821003294e7188c6106b7bd672318415510aaabdfff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003398c52908718840ce6314a421c621042005d200000000000000000000000000000000000000000000000000000000000000000000000000000000000019cc62948438c42067318a5210e310821002e9eb5bdc62b5840000000000000000000000000000000000000000000000000000000000000000000000000003398c52908718840ce6314a421c621042005d3d6b7b8c56b080cfa7666ed0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000067318a5210e310819cc62948438c4208400ba66d00000000000000000000000000000000000000000000000000000000000000000000000000000000003398c52908718840ce6314a421c621042005d336d62213d6d9eb4000000000000000000000000000000000000000000000000000000000000000000000000000000000067318a5210e310819cc62948438c4208400ba66d8c4c67bd37f780000000000000000000000000000000000000000000000000000000000000000000000000000000000003398c52908718840ce6314a421c621042005d2d6f7ace4630800000000000000000000000000000000000000000000000000000000000000000000000000067318a5210e310819cc62948438c4208400ba5adef59c8c610319ef4dfde00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003398c52908718840ce6314a421c6210420059200000000000000000000000000000000000000000000000000000000000000000000000000000000000019cc62948438c42067318a5210e310821002c9eb5bdc62b5840000000000000000000000000000000000000000000000000000000000000000000000000003398c52908718840ce6314a421c62104200593d6b7b8c56b08085b5e6cff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000067318a5210e310819cc62948438c4208400b264d00000000000000000000000000000000000000000000000000000000000000000000000000000000003398c52908718840ce6314a421c6210420059326d6233b9cdb6fe000000000000000000000000000000000000000000000000000000000000000000000000000000000067318a5210e310819cc62948438c4208400b264d8c4e372932fec0000000000000000000000000000000000000000000000000000000000000000000000000000000000003398c52908718840ce6314a421c62104200592d6f7ace4630800000000000000000000000000000000000000000000000000000000000000000000000000067318a5210e310819cc62948438c4208400b25adef59c8c61038dca4cbfb00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003398c52908718840ce6314a421c621042004d200000000000000000000000000000000000000000000000000000000000000000000000000000000000019cc62948438c42067318a5210e31082100269eb5bdc62b5840000000000000000000000000000000000000000000000000000000000000000000000000003398c52908718840ce6314a421c621042004d3d6b7b8c56b081c7e566eaf0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000067318a5210e310819cc62948438c42084009a6ed00000000000000000000000000000000000000000000000000000000000000000000000000000000003398c52908718840ce6314a421c621042004d376d62632dedbfbc000000000000000000000000000000000000000000000000000000000000000000000000000000000067318a5210e310819cc62948438c42084009a6ed8c4425ad33d680000000000000000000000000000000000000000000000000000000000000000000000000000000000003398c52908718840ce6314a421c621042004d2d6f7ace4630800000000000000000000000000000000000000000000000000000000000000000000000000067318a5210e310819cc62948438c42084009a5adef59c8c6101096b4cf5a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003398c52908718840ce6314a421c6210420049200000000000000000000000000000000000000000000000000000000000000000000000000000000000019cc62948438c42067318a5210e31082100249eb5bdc62b5840000000000000000000000000000000000000000000000000000000000000000000000000003398c52908718840ce6314a421c62104200493d6b7b8c56b0818df7e64bd8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000067318a5210e310819cc62948438c4208400926cd00000000000000000000000000000000000000000000000000000000000000000000000000000000003398c52908718840ce6314a421c6210420049366d6271a94d97f6000000000000000000000000000000000000000000000000000000000000000000000000000000000067318a5210e310819cc62948438c4208400926cd8c46753936dfc0000000000000000000000000000000000000000000000000000000000000000000000000000000000003398c52908718840ce6314a421c62104200492d6f7ace4630800000000000000000000000000000000000000000000000000000000000000000000000000067318a5210e310819cc62948438c4208400925adef59c8c61019d4e4db7f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000003398c52908718840ce6314a421c62104200252ce6735ac200000000000000000000000000000000000000000000000000000000000000000000000000019cc62948438c42067318a5210e3108210012967339ad610eb5bdce69484000000000000000000000000000000000000000000000000000000000000000ce6314a421c62103398c52908718841080094b399cd6b0875adee734a421f8def1f98ce70000000000000000000000000000000000000000000000000000000000000019cc62948438c42067318a5210e3108210012967339ad610eb5bdce694843d1b4a3a38deb000000000000000000000000000000000000000000000000000000000000003398c52908718840ce6314a421c62104200252ce6735ac21d6b7b9cd29086e339c76212940000000000000000000000000000000000000000000000000000000000000067318a5210e310819cc62948438c42084004a59cce6b5843ad6f739a5210d46568f8675bc000000000000000000000000000000000000000000000000000000000000000000000000ce6314a421c62103398c52908718841080094b399cd6b0875adee734a421188000000000000000000000000000000000000000000000000000000000000019cc62948438c42067318a5210e3108210012967339ad610eb5bdce694841f138e2bb4bda000000000000000000000000000000000000000000000000000000000000003398c52908718840ce6314a421c62104200252ce6735ac21d6b7b9cd29083a26345d7bffe0000000000000000000000000000000000000000000000000000000000000067318a5210e310819cc62948438c42084004a59cce6b5843ad6f739a52105c4678be56d7800000000000000000000000000000000000000000000000000000000000000ce6314a421c62103398c52908718841080094b399cd6b0875adee734a420a8885154e7bd80000000000000000000000000000000000000000000000000000000000000000000000000067318a5210e310819cc62948438c42084004a59cce6b5842ed19dca6cf5e000000000000000000000000000000000000000000000000000000000000000000000000000ce6314a421c62103398c52908718841080094b399cd6b0859a213dedb6f60000000000000000000000000000000000000000000000000000000000000000000000000019cc62948438c42067318a5210e3108210012967339ad6109b4e3539b7f68000000000000000000000000000000000000000000000000000000000000000000000000003398c52908718840ce6314a421c62104200252ce6735ac212698cb5b65ff80000000000000000000000000000000000000000000000000000000000000000000000000067318a5210e310819cc62948438c42084004a59cce6b5841adef59c8c610000000000000000000000000000000000000000000000000000000000000003398c52908718840ce6314a421c62104200252ce6735ac20d6f7ace46308694ad63129420000000000000000000000000000000000000000000000000000067318a5210e310819cc62948438c42084004a59cce6b5841adef59c8c610d295ac6252841deef677a50000000000000000000000000000000000000000000ce6314a421c62103398c52908718841080094b399cd6b0835bdeb3918c21a52b58c4a5083bddecef4a5e76b042420000000000000000000000000000000019cc62948438c42067318a5210e3108210012967339ad6106b7bd672318434a56b1894a1077bbd9de94bced608484f39ad9de9400000000000000000000ce6314a421c62103398c52908718841080094b399cd6b0835bdeb3918c21a52b58c4a5083bddecef4a5e76b0424279cd6cef4a7d7b7f9c5290800000000019cc62948438c42067318a5210e3108210012967339ad6106b7bd672318434a56b1894a1077bbd9de94bced608484f39ad9de94faf6ff38a52117fef6d6a53398c52908718840ce6314a421c62104200252ce6735ac20d6f7ace46308694ad63129420ef77b3bd2979dac10909e735b3bd29f5edfe714a422ffdedad4a3f6ad14a420000000000000000000067318a5210e310819cc62948438c42084004a59cce6b5841adef59c8c610d295ac6252841deef677a52f3b5821213ce6b677a51ebdfddead6940000000000ce6314a421c62103398c52908718841080094b399cd6b0835bdeb3918c21a52b58c4a5083bddecef4a5e76b0424279cd6cef4a3d7bfbbd5ad28b7b5a631099cc62948438c42067318a5210e3108210012967339ad6106b7bd672318434a56b1894a1077bbd9de94bced608484f39ad9de947af7f77ab5a516f6b4c6213fb56ab5a5000000000000000000000000000000000000000000000000000000000000000ce6314a421c62103398c52908718841080094b399cd6b0835bdeb3918c20a5339ad5ad08000000000000000000000000000000000000000000000000000019cc62948438c42067318a5210e3108210012967339ad6106b7bd672318414a6735ab5a10739ad19c840000000000000000000000000000000000000000003398c52908718840ce6314a421c62104200252ce6735ac20d6f7ace46308294ce6b56b420e735a33909ef339294200000000000000000000000000000019cc62948438c42067318a5210e3108210012967339ad6106b7bd672318414a6735ab5a10739ad19c84f799c94a10fadfbc62f384000000000000000000003398c52908718840ce6314a421c62104200252ce6735ac20d6f7ace46308294ce6b56b420e735a33909ef33929421f5bf78c5e7082ffef56b4a000000000067318a5210e310819cc62948438c42084004a59cce6b5841adef59c8c6105299cd6ad6841ce6b467213de67252843eb7ef18bce105ffdead694dbd089de10000000000000000000000000000000ce6314a421c62103398c52908718841080094b399cd6b0835bdeb3918c20a5339ad5ad0839cd68ce427bcce4a5083d6ce7f73bc20000000000000000000019cc62948438c42067318a5210e3108210012967339ad6106b7bd672318414a6735ab5a10739ad19c84f799c94a107ad9cfee778416f738a52100000000003398c52908718840ce6314a421c62104200252ce6735ac20d6f7ace46308294ce6b56b420e735a33909ef33929420f5b39fdcef082dee714a426fece5e70800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005420a635296b10819cc62948438c4208400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a8414c6a52d62103398c529087188410800a84a58c6b4000000000000000000000000000000000000000000000000000000000000000000000000000005420a635296b10819cc62948438c420840054252c635aaae765433dfec00000000000000000000000000000000000000000000000000000000000000000000000000000a8414c6a52d62103398c529087188410800a84a58c6b515deca877bbd80000000000000000000000000000000000000000000000000000000000000000001508298d4a5ac42067318a5210e3108210015094b18d6a2bbd950ef77b756f6cf3df 539 k 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  let head := fun k => read 0xbb89b38dab8aab60ab20a30ba2e0a2a001e1a260a22001a1a1e0a1a0a160994b992098e0016198a098600121982097e097a097608f558f208ee08ea08e60864a862085e085a085607d4d7d207ce074d174a07460742073e06bcd6ba06b606351632062e062a062605a4d5a2059e051d151a05160512050e048cd48a04860405140203fe03fa03f60374d2f512f202ee02ea02e60264a262025e025a02560252024e024a024601c4a1c201be01ba0138b1360132000e112e012a000a1126012200a0b09e009a0006109600920002108e000cb00a000600020 16 k 65535
  let act := fun i => read 0x82801850070650031e0102802422402400000000050428018d0070e50030e010340242841aa0000000006800000000478000000007f300242e40380000000006000000000378000000005f30a006c40340000000005840090850070e01211e0101802422423800000000070800908d0070601210e01038a0068409e0000000004800000000040000000000e00000000018000000000280000000008000000000060000000000800000000008d00f1cd00c1001e38e01a0c038b841a600000000078900f1c500c1801e39e01a0000000001400000000018c4c20350559298407e0a91003c7c401c0000000008884c203d0539a98406e0a50000000000800000000008900e2cd00c1801c58e01a0803c78414600000000098d00e2c500c1001c59e01a00000000010000000000700000000009000000000180000000002c00000000050000000000d000000000100000000001c00000000030501334b0062802669202600000000014000000000a0a01334300b060266c20d10000000002800000000018201337b0082c0266f203000000000008000000000b0701337300d2ca008e200e0000000001c00000000008e0133430882202669213000000000010000000000c1201334b089080147520bf0000000002400000000098000000000e00000000022000000000400000000007800000000120000000001a0000000003000000000059610e4890678c1b6cc20cd0c081b841960000000004000000000070000000004284081b24024000000000680000000017000000000068e1006c401c00000000010000000000f00000000046580359c401c000000000500000000014000000000029610068418a0000000002000000000110000000004a18081b24294000000000600000000016000000000400000000006c000000000f0000000001d0000000000a00000000018000000000d000000000190000000003084445d2419230741d0831d3111769061d218f1c20c16037118417aa0a0b0482ec91d16a905ca60223520b700000000040000000000b0000000000b04048fd211e00000000010000000000d80000000014000000000100000000001c0000000009800000000010000000000400000000028000000000c00000000009420223120b10000000003000000000078000000002946048f9211e000000000440000000001800000000240000000003e00000000088000000001080000000005000000000460000000007800000000030000000001c4c23f1120b514350ea4166588fc5482bc50d8389056a61246920244024cc2422c88499a4845930923090121a2009aa0a14840137c13e000000000200000000014222009ba09d3840135c1360000000005000000000082402c61a02234058c1c0480000000026400000000161c02c60a02244058c3c0480000000001000000000011c2009fa097444013dc12a000000000280000000003242009ea093344013fc1220000000004800000000130000000001c0000000004400000000080000000000f000000000240000000003400000000060000000000b1201c91202e54025124244c046a2e8020900e4490172401679611a54050e240500000000002800000000151602870600e4c02cf2422400000000058000000000906a809760125c050ee40200000000000800000000170602876601c5d5012c40340000000001800000000021e02870611448050e24220000000000300000000004260287161141802cf240500000000005000000000140000000001e00000000048000000000880000000010000000000260000000003800000000068000000000c0e11c8fa008342611dc0106044a3a8020708e4bf004000941b21140012836c32870050f08234000000000b0a01618a0102002c33c02438058648628000000000e000000000020012832c12868058788070000000000d000000000891c00460c23868050fc8078000000000c1c00237201e2002871c0247805870820c000000000f020161a21140402c34c32800250648050000000000a0000000000a0000000002000000000038000000000600000000012000000000100000000001800000000021a1a22ea08b4024cc2422800458908088008b123051000982721220000000003000259148090840004b04f1e01a22208c0000000003c00000000010008b1330d10a78016a0870000000003800000000008004c13b0d11278017a0850000000003400260908088004c1230512001a23208a000000000400181114809083c008b050001162621220000000002c000000000300000000009000000000100000000001c000000000500000000005000000000080000000000c10a810a8488215021d08d189022fa0814824cd24048002506d8650004a0d908a1c0143c207d0000000002c28058628040800b0cf0090e01619218a000000000380025065825000000000011a0161e201c0000000003438008c18470000000003c9a0143f201e0000000003028050e68040e0011b900f1e0161c20730000000003c08058698650100b0d108a00094192014000000000280000000002800000000080000000000e00000000018000000000480000000004000000000060000000000840688bf81ed30923490c4001162460a20022c484044002609c8488000000000c1080009609e0012c8a404878068888230000000000f001162661a20000000000851e005f81dc000000000e000982761a20000000000431e005b81d4000000000d000982460a200130484044800688c82280000000010107801160a000c088a404800458988488000000000b0000000000c000000000240000000004000000000070000000001400000000014000000000200000000003042a043e19a0854085c3444a408bb81c5009230908a1201619a0101002c31c02470050f081b4000000000b000941b21140012836c32838058648628000000000e000000000691c00460c23868058788070000000000d000000000020012832c12868050fc8078000000000c020161a21140402c34c3287805870818c000000000f1c00237201e1002873c02400250648050000000000a0000000000a000000000200000000003800000000060000000001200000000010000000000180000000002121a22fa06b4c248c2431000259148090840004b04f000982721220000000003000458908088008b1230511e01a22208c0000000003c00000000008004c13b0d11278017a0670000000003800000000010008b1330d10a78016a065000000000340181114809083c008b0502001a23208a0000000004000260908088004c123051001162621220000000002c000000000300000000009000000000100000000001c000000000500000000005000000000080000000000c10a810e84682150215091109022ea06144248d2422848058668040400b0c70091c0143c205d0000000002c002506d8650004a0d908a0e01619218a0000000003838008c18470000000002c9a0161e201c000000000340025065825000000000011a0143f201e0000000003008058698650100b0d108a1e0161c20530000000003c48050e28040e0011b900f00094192014000000000280000000002800000000080000000000e00000000018000000000480000000004000000000060000000000860688bb816d109334908a1080009609e0012c8a4048002609c8488000000000c001162460a20022c48404478068888230000000000f000982761a20000000000431e005b815c000000000e001162661a20000000000851e005f8154000000000d107801160a000c088a4048800688c82280000000010000982460a20013048404400458988488000000000b0000000000c000000000240000000004000000000070000000001400000000014000000000200000000003042a042e1a20854087c3346a408bf814520933090121a01e39a0182003c71c03488029508134000000000f1201e38a0183003c73c0340000000001800000000121a1a207a039203440dc06e000000000100000000011121a206a035303440fc066900295c804000000000011201c59a01830038b1c03420078f080c400000000041a01c58a01820038b3c03400000000028000000000e000000000120000000003000000000058000000000a0000000001a00000000020000000000380000000006221809ba04b3830135c0920000000002800000000141a1809aa0474830137c08a0000000001800000000171c00260a02244004c3c0480000000003800000000022400261a02234004c1c0480000000010c00000000011c1809ea041443013fc07e000000000200000000009241809fa03d343013dc0760000000005000000000130000000001c0000000004400000000080000000000f000000000240000000003400000000060000000000b301108ba00854039124230b0072448460e00944900a0c02871601854050e2401c0000000003000000000152a0167960181802cf2401c000000000200000000018100287760120c050ee4038000000000400000000003060167f60122002cfe40380000000000800000000021e02870611248050e2423800000000028000000000a260287161144c02cf242240000000005800000000140000000001e00000000048000000000880000000010000000000260000000003800000000068000000000c3611c8ea008202611fc0106844a3e8021b08e4b7004201246121184824cd2431090499848621109234908c24a008861925004cd2404c000000000200000000014280147160165c04cd8405e00000000040000000001704a008f60105804cde401c0000000003800000000160ea008e60181c028ee401c0000000001000000000011c0266861124404cd2421c000000000280000000003240266961120d4011840360000000005000000000130000000001c0000000004400000000080000000000f000000000240000000003400000000060000000000b1021c95202d50115824056296a35480a61011189013800000000080000000002c0000000012820247e909800000000022000000000640000000007800000000080000000000e000000000600000000000800000000020000000001c0000000004c0000000006980111a9010800000000180000000000c000000000a230247c9098000000000200000000006c00000000120000000001f00000000044000000000840000000002800000000230000000003c00000000018000000000e0b11f8a90128a1a87120239847e22403e28661d48075610e48900c8e1b8ac201790081b8402a0000000002000000000110000000004284081b2402400000000058000000001500000000048440359e401c000000000500000000014000000000468c081be401c00000000010000000000f000000000020e10068401e0000000004000000000070000000000618081b2421c000000000680000000017000000000400000000006c000000000f0000000001d0000000000a00000000018000000000d000000000190000000003060445da402740631d0804611117490068e1d31c200b34c202d400e10069108040044f2170ca1c02233619e4004466423c18078f0804000000000011e02232210c0000000000840088c28058b01118f00c088005ee00509000bf431c60088c684380000000003088005ee0030000000004458078e48490800f1c300a0000000001c000000000406006904849000000000040000000001e0000000003400000000040000000000b00000000014000000000240000000006000000000070000000000c000000000149003a658088355333f000a800a79619a 43 i 8796093022207
  let refs : ℕ := 0xd07712d888204e6ef2568001c64ed3198ec4aa1449e69641c674b29888f24e1440568000d44c23198ec4aaa519e69642ca6f50c23e03930405169151d819731d9f0bc5b44aea4a81dc1b50c23e03857c45169152ca89731d9f0bee040aea4a81d81a00c295b38590451a7d92ca3f131d9f0bee040aea4a82ca5e00c295b39304051a7d91d01b131d9f0bc5b44aea4a81c674f2d784a05614424e6c00d44ed3198c24aaa519e69640d074229787025682f04e6c01c64ed3198ec4aa1449e6964
  let answers : ℕ := 0x5b9ac7a9389dab4bca30dfbbcfeb28198a438820db9acfa9389dab4bca305fbbc7eb28198a4388205f9ac7e9389dab4bca30dbbbcfab28198a438820df9acfe9389dab4bca305bbbc7ab28198a4388205bbac7ab389dab4bca30df9bcfe928198a438820dbbacfab389dab4bca305f9bc7e928198a4388205fbac7eb389dab4bca30db9bcfa928198a438820dfbacfeb389dab4bca305b9bc7a928198a438820
  let link := fun (k a U : ℕ) =>
    if a%2=1 then
      let j := (a >>> 1) &&& 4095
      decide (j<k ∧ state j=U)
    else
      let i := (a >>> 1) &&& 63
      let j := (a >>> 7) &&& 63
      decide (¬((cell U i).1 = (cell U j).1 ↔ (cell U i).2 = (cell U j).2))
  let step := fun (n U op : ℕ) =>
    let S := cell U
    let h := (op >>> 14) &&& 31
    let i := (op >>> 19) &&& 63
    let j := (op >>> 25) &&& 63
    let k := (op >>> 31) &&& 63
    let t := (op >>> 37) &&& 63
    if (op >>> 13)%2=1 then
      let w := (S i).2 ^^^ (S j).2 ^^^ (S k).2
      decide (h<32 ∧ (S i).1 ^^^ (S j).1 = (S k).1 ∧
        (S t = (h,w) ∨ S t = (h ^^^ (S i).1,w ^^^ (S i).2) ∨
          S t = (h ^^^ (S j).1,w ^^^ (S j).2) ∨ S t = (h ^^^ (S k).1,w ^^^ (S k).2))) &&
        link n op (push U i j k h w)
    else link n op U
  let row := fun k =>
    let h := head k % 64
    let a := head k / 64
    let U := state k
    if h=33 then
      decide (a<8) && allb 32 (fun x => decide (cell U (read refs 6 (32*a+x) 63) =
        (x,read answers 5 (32*a+x) 31)))
    else if h=32 then step k U (act a)
    else decide (h<32) && allb 32 (fun y => step k (put U h y) (act (a+y)))
  have scan (p : ℕ → Bool) (v : allb 32 p = true) (x : ℕ) (u : x<32) :
      p x=true := scan_sound 32 p v x u
  let Valid := fun U => ∀ i, (cell U i).1 < 32 ∧ A (cell U i).1 = (cell U i).2
  have seed : Valid 0 := by
    have e : A 0 = 0 := base.elim (fun z => z.1) (fun z => z.1)
    intro i
    simp [cell,e]
  have cons (U : ℕ) (ok : Valid U) (x y : ℕ) (hx : x<32) (e : A x = y) :
      Valid (put U x y) := by
    have hy : y < 32 := e ▸ bound _ hx
    intro i
    cases i with
    | zero =>
      have he : cell (put U x y) 0 = (x,y) := by
        unfold cell put
        simp only [Nat.mul_zero,Nat.shiftRight_zero,Prod.mk.injEq]
        omega
      rw [he]
      exact ⟨hx,e⟩
    | succ i =>
      have hi : (put U x y) >>> 10 = U := by
        rw [Nat.shiftRight_eq_div_pow,show 2^10=1024 by rfl]
        unfold put
        omega
      have he : cell (put U x y) (i+1) = cell U i := by
        unfold cell
        rw [show 10*(i+1)=10+10*i by omega,Nat.shiftRight_add,hi]
      rw [he]
      exact ok i
  let End := ∃ i, i<8 ∧ ∀ x, x<32 → A x = read answers 5 (32*i+x) 31
  have tableDone (U a : ℕ) (ok : Valid U)
      (e : (decide (a<8) && allb 32 (fun x => decide (cell U (read refs 6 (32*a+x) 63) =
        (x,read answers 5 (32*a+x) 31)))) = true) : End := by
    obtain ⟨first,eq⟩ := (Bool.and_eq_true _ _).mp e
    refine ⟨a,of_decide_eq_true first,?_⟩
    intro x hx
    have z := of_decide_eq_true (scan (fun x => decide (cell U (read refs 6 (32*a+x) 63) =
        (x,read answers 5 (32*a+x) 31))) eq x hx)
    have p := (ok (read refs 6 (32*a+x) 63)).2
    rw [z] at p
    exact p
  have linkStep (k a U : ℕ) (pr : ∀ i, i<k → Valid (state i) → End)
      (ok : Valid U) (c : link k a U = true) : End := by
    unfold link at c
    split at c
    · have q := of_decide_eq_true c
      apply pr _ q.1
      rw [q.2]
      exact ok
    · exact False.elim (table_conflict A inj (cell U) ok _ _ (of_decide_eq_true c))
  have forward (n U op : ℕ) (pr : ∀ i, i<n → Valid (state i) → End)
      (ok : Valid U) (c : step n U op = true) : End := by
    let S := cell U
    let h := (op >>> 14) &&& 31
    let i := (op >>> 19) &&& 63
    let j := (op >>> 25) &&& 63
    let k := (op >>> 31) &&& 63
    let t := (op >>> 37) &&& 63
    let w := (S i).2 ^^^ (S j).2 ^^^ (S k).2
    change (if (op >>> 13)%2=1 then
      decide (h<32 ∧ (S i).1 ^^^ (S j).1 = (S k).1 ∧
        (S t = (h,w) ∨ S t = (h ^^^ (S i).1,w ^^^ (S i).2) ∨
          S t = (h ^^^ (S j).1,w ^^^ (S j).2) ∨ S t = (h ^^^ (S k).1,w ^^^ (S k).2))) &&
        link n op (push U i j k h w)
    else link n op U) = true at c
    split at c
    · obtain ⟨test,q⟩ := (Bool.and_eq_true _ _).mp c
      obtain ⟨hh,e,r⟩ := of_decide_eq_true test
      obtain ⟨b,c,f,g⟩ := table_force A rule S ok i j k t h hh e r
      apply linkStep _ _ _ pr _ q
      exact cons _ (cons _ (cons _ (cons _ ok _ _ (xor_small hh (ok k).1) g)
        _ _ (xor_small hh (ok j).1) f) _ _ (xor_small hh (ok i).1) c) _ _ hh b
    · exact linkStep _ _ _ pr ok c
  have replay : allb 108 row = true := by
    unfold row step link push cell put state act head read refs answers allb
    decide +kernel
  have sound (fuel : ℕ) : ∀ k, k<fuel → k<108 → Valid (state k) → End := by
    induction fuel with
    | zero => intro k f; omega
    | succ f ih =>
      intro k small kb ok
      have pr (i : ℕ) (hi : i<k) := ih i (by omega) (by omega)
      have t := scan_sound 108 row replay k kb
      let h := head k % 64
      let a := head k / 64
      let U := state k
      change (if h=33 then
        decide (a<8) && allb 32 (fun x => decide (cell U (read refs 6 (32*a+x) 63) =
          (x,read answers 5 (32*a+x) 31)))
        else if h=32 then step k U (act a)
        else decide (h<32) && allb 32 (fun y => step k (put U h y) (act (a+y)))) = true at t
      split at t
      · exact tableDone U a ok t
      split at t
      · exact forward _ _ _ pr ok t
      obtain ⟨g,s⟩ := (Bool.and_eq_true _ _).mp t
      have hh := of_decide_eq_true g
      have v := scan (fun y => step k (put U h y) (act (a+y))) s _ (bound h hh)
      exact forward _ _ _ pr (cons U ok h _ hh rfl) v
  have known : End := by
    rcases base with base | base
    · let U := (put (put (put (put (put (put (put (put (put (put (put (put (put (put 0 16 10) 10 16) 13 12) 9 9) 12 13) 8 8) 7 3) 6 6) 5 5) 4 4) 3 7) 2 2) 1 1) 0 0)
      have initial : state 4 = U := by
        unfold U state read put
        decide +kernel
      apply sound 108 4 (by decide) (by decide)
      rw [initial]
      obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h12,h9,h13,h10,h16⟩ := base
      exact (cons _ (cons _ (cons _ (cons _ (cons _ (cons _ (cons _ (cons _ (cons _ (cons _ (cons _ (cons _ (cons _ (cons _ seed 16 10 (by decide) h16) 10 16 (by decide) h10) 13 12 (by decide) h13) 9 9 (by decide) h9) 12 13 (by decide) h12) 8 8 (by decide) h8) 7 3 (by decide) h7) 6 6 (by decide) h6) 5 5 (by decide) h5) 4 4 (by decide) h4) 3 7 (by decide) h3) 2 2 (by decide) h2) 1 1 (by decide) h1) 0 0 (by decide) h0)
    · let U := (put (put (put (put (put (put (put (put (put (put (put (put (put (put 0 28 12) 24 24) 20 20) 16 16) 12 28) 8 8) 7 3) 6 6) 5 5) 4 4) 3 7) 2 2) 1 1) 0 0)
      have initial : state 107 = U := by
        unfold U state read put
        decide +kernel
      apply sound 108 107 (by decide) (by decide)
      rw [initial]
      obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h12,h16,h20,h24,h28⟩ := base
      exact (cons _ (cons _ (cons _ (cons _ (cons _ (cons _ (cons _ (cons _ (cons _ (cons _ (cons _ (cons _ (cons _ (cons _ seed 28 12 (by decide) h28) 24 24 (by decide) h24) 20 20 (by decide) h20) 16 16 (by decide) h16) 12 28 (by decide) h12) 8 8 (by decide) h8) 7 3 (by decide) h7) 6 6 (by decide) h6) 5 5 (by decide) h5) 4 4 (by decide) h4) 3 7 (by decide) h3) 2 2 (by decide) h2) 1 1 (by decide) h1) 0 0 (by decide) h0)
  let D := fun i x y => read answers 5 (32*i+x) 31 ^^^ read answers 5 (32*i+y) 31 ^^^
    read answers 5 (32*i+(x ^^^ y)) 31
  let rowGood := fun i x =>
        allb 32 (fun y => decide (D i x y=0 ∨ D i x y=4 ∨ D i x y=16 ∨ D i x y=20)) &&
        (decide (x%4=0) ||
          (!allb 32 (fun y => decide (D i x y≠16)) &&
           !allb 32 (fun y => decide (D i x y≠4 ∧ D i x y≠20))))
  let check := fun i => decide (read answers 5 (32*i+12) 31=28) && allb 32 (rowGood i)
  have table : allb 8 check = true := by
    unfold check rowGood D read answers allb
    decide +kernel
  obtain ⟨i,hi,cover⟩ := known
  have good := scan_sound 8 check table i hi
  unfold check at good
  obtain ⟨first,rows⟩ := Bool.and_eq_true _ _ |>.mp good
  have matchRow (x y : ℕ) (a : x<32) (b : y<32) :
      A x ^^^ A y ^^^ A (x ^^^ y) = D i x y := by
    rw [cover _ a,cover _ b,cover _ (xor_small a b)]
  refine ⟨(cover 12 (by decide)).trans (of_decide_eq_true first),?_,?_⟩
  · intro x y hx hy
    have row := scan (rowGood i) rows x hx
    unfold rowGood at row
    have q := (Bool.and_eq_true _ _ |>.mp row).1
    have b := of_decide_eq_true (scan (fun y => decide (D i x y=0 ∨ D i x y=4 ∨
      D i x y=16 ∨ D i x y=20)) q y hy)
    simpa only [matchRow x y hx hy] using b
  intro x hx h
  have row := scan (rowGood i) rows x hx
  unfold rowGood at row
  have q := (Bool.and_eq_true _ _ |>.mp row).2
  have t := (Bool.or_eq_true _ _ |>.mp q).resolve_left (fun f => h (of_decide_eq_true f))
  obtain ⟨u,v⟩ := Bool.and_eq_true _ _ |>.mp t
  constructor
  · by_contra no
    have r : allb 32 (fun y => decide (D i x y≠16))=true := by
      apply scan_complete 32 (fun y => decide (D i x y≠16))
      intro y hy
      exact decide_eq_true (fun a => no ⟨y,hy,(matchRow _ _ hx hy).trans a⟩)
    rw [r] at u
    contradiction
  · by_contra no
    have r : allb 32 (fun y => decide (D i x y≠4 ∧ D i x y≠20))=true := by
      apply scan_complete 32 (fun y => decide (D i x y≠4 ∧ D i x y≠20))
      intro y hy
      exact decide_eq_true ⟨fun a => no ⟨y,hy,.inl ((matchRow _ _ hx hy).trans a)⟩,
        fun a => no ⟨y,hy,.inr ((matchRow _ _ hx hy).trans a)⟩⟩
    rw [r] at v
    contradiction

end CoordinateTables

section NormalizePairs

lemma shift_chart (a : ℕ) (lo : 16 ≤ a) (hi : a<32) :
    ∃ g : ℕ → ℕ, g a = 16 ∧ g 16 = a ∧ (∀ i, i<16 → g i=i) ∧
      (∀ i, i<32 → g i<32) ∧ (∀ i, i<32 → g (g i)=i) ∧
      (∀ i j, i<32 → j<32 → g (i ^^^ j)=g i ^^^ g j) := by
  let F := fun z i : ℕ => if i<16 then i else i ^^^ z ^^^ 16
  let scan := fun q : ℕ → Bool => Nat.rec (motive := fun _ => Bool) true (fun i v => q i && v) 32
  let test := fun z => decide (z<16) ||
    (decide (F z z=16 ∧ F z 16=z) &&
      scan (fun i => decide (F z i<32 ∧ F z (F z i)=i) &&
        scan (fun j => decide (F z (i ^^^ j)=F z i ^^^ F z j))))
  have k : scan test = true := by
    unfold test F scan
    decide +kernel
  have y := scan_sound 32 test k a hi
  unfold test at y
  obtain ⟨e,u⟩ := (Bool.and_eq_true _ _).mp ((Bool.or_eq_true _ _).mp y |>.resolve_left
      (fun h => by have := of_decide_eq_true h; omega))
  have row (i : ℕ) (s : i<32) := (Bool.and_eq_true _ _).mp
    (scan_sound 32 (fun i => decide (F a i<32 ∧ F a (F a i)=i) &&
      scan (fun j => decide (F a (i ^^^ j)=F a i ^^^ F a j))) u i s)
  obtain ⟨b,c⟩ := of_decide_eq_true e
  exact ⟨F a,b,c,fun i m => if_pos m,fun i m => (of_decide_eq_true (row i m).1).1,
    fun i m => (of_decide_eq_true (row i m).1).2,
    fun i j s t => of_decide_eq_true (scan_sound 32
      (fun j => decide (F a (i ^^^ j)=F a i ^^^ F a j)) (row i s).2 j t)⟩

lemma outside_solid (A : ℕ → ℕ)
    (bound : ∀ i, i<32 → A i<32)
    (inj : ∀ i j, i<32 → j<32 → A i = A j → i=j)
    (rule : ∀ x y z h : ℕ, x<32 → y<32 → z<32 → h<32 → x ^^^ y = z →
      let w := A x ^^^ A y ^^^ A z
      (A h=w ∨ A (h ^^^ x)=w ^^^ A x ∨ A (h ^^^ y)=w ^^^ A y ∨ A (h ^^^ z)=w ^^^ A z) →
      A h=w ∧ A (h ^^^ x)=w ^^^ A x ∧ A (h ^^^ y)=w ^^^ A y ∧ A (h ^^^ z)=w ^^^ A z)
    (base : A 0 = 0 ∧ A 1 = 1 ∧ A 2 = 2 ∧ A 3 = 7 ∧ A 4 = 4 ∧ A 5 = 5 ∧ A 6 = 6 ∧ A 7 = 3 ∧ A 8 = 8 ∧ A 12 = 13 ∧ A 9 = 9 ∧ A 13 = 12) :
    16 ≤ A 10 ∧ ∃ i, i<32 ∧ 16 ≤ i ∧ A i=10 := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h12,h9,h13⟩ := base
  have bad10a10 (hx : A 10=10) : False := by
    have z := rule 3 9 10 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [h3,h9,hx] at z
    have e : A 13 = 13 := (z (.inr (.inl h7))).2.2.1
    rw [h13] at e
    contradiction
  have bad10a11 (hx : A 10=11) : False := by
    have z := rule 2 8 10 5 (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [h2,h8,hx] at z
    have e : A 5 = 1 := (z (.inr (.inl h7))).1
    rw [h5] at e
    contradiction
  have bad10a14 (hx : A 10=14) : False := by
    have z := rule 2 8 10 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [h2,h8,hx] at z
    have e : A 12 = 12 := (z (.inr (.inl h6))).2.2.1
    rw [h12] at e
    contradiction
  have bad10a15 (hx : A 10=15) : False := by
    have z := rule 2 8 10 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [h2,h8,hx] at z
    have e : A 1 = 5 := (z (.inr (.inl h3))).1
    rw [h1] at e
    contradiction
  have bad11a10 (hx : A 11=10) : False := by
    have z := rule 2 9 11 5 (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [h2,h9,hx] at z
    have e : A 5 = 1 := (z (.inr (.inl h7))).1
    rw [h5] at e
    contradiction
  have bad14a10 (hx : A 14=10) : False := by
    have z := rule 2 12 14 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [h2,h12,hx] at z
    have e : A 1 = 5 := (z (.inr (.inl h3))).1
    rw [h1] at e
    contradiction
  have bad15a10 (hx : A 15=10) : False := by
    have z := rule 2 13 15 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [h2,h13,hx] at z
    have e : A 9 = 8 := (z (.inr (.inl h6))).2.2.1
    rw [h9] at e
    contradiction
  let f := fun x : Fin 32 => (⟨A x, bound x x.isLt⟩ : Fin 32)
  have fi : Function.Injective f :=
    fun x y h => Fin.ext (inj _ _ x.isLt y.isLt (congrArg Fin.val h))
  obtain ⟨i,v⟩ := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨fi,rfl⟩).2 10
  have vi : A i.val=10 := congrArg Fin.val v
  have diff (x : ℕ) (r : x<32) (t : x ≠ 10) : A x ≠ A 10 :=
    fun e => t (inj x 10 r (by decide) e)
  have no (x : ℕ) (r : A x ≠ 10) : i.val ≠ x := fun e => r (e ▸ vi)
  have d0 := diff 0 (by decide) (by decide)
  have s0 := no 0 (by rw [h0]; decide)
  have d1 := diff 1 (by decide) (by decide)
  have s1 := no 1 (by rw [h1]; decide)
  have d2 := diff 2 (by decide) (by decide)
  have s2 := no 2 (by rw [h2]; decide)
  have d3 := diff 3 (by decide) (by decide)
  have s3 := no 3 (by rw [h3]; decide)
  have d4 := diff 4 (by decide) (by decide)
  have s4 := no 4 (by rw [h4]; decide)
  have d5 := diff 5 (by decide) (by decide)
  have s5 := no 5 (by rw [h5]; decide)
  have d6 := diff 6 (by decide) (by decide)
  have s6 := no 6 (by rw [h6]; decide)
  have d7 := diff 7 (by decide) (by decide)
  have s7 := no 7 (by rw [h7]; decide)
  have d8 := diff 8 (by decide) (by decide)
  have s8 := no 8 (by rw [h8]; decide)
  have d12 := diff 12 (by decide) (by decide)
  have s12 := no 12 (by rw [h12]; decide)
  have d9 := diff 9 (by decide) (by decide)
  have s9 := no 9 (by rw [h9]; decide)
  have d13 := diff 13 (by decide) (by decide)
  have s13 := no 13 (by rw [h13]; decide)
  refine ⟨?_,i.val,i.isLt,?_,vi⟩
  · have x1 : A 10 ≠ 10 := bad10a10
    have x2 : A 10 ≠ 11 := bad10a11
    have x3 : A 10 ≠ 14 := bad10a14
    have x4 : A 10 ≠ 15 := bad10a15
    omega
  · have ne10 : i.val ≠ 10 := fun e => bad10a10 (e ▸ vi)
    have ne11 : i.val ≠ 11 := fun e => bad11a10 (e ▸ vi)
    have ne14 : i.val ≠ 14 := fun e => bad14a10 (e ▸ vi)
    have ne15 : i.val ≠ 15 := fun e => bad15a10 (e ▸ vi)
    omega

end NormalizePairs

section TransportCharts

lemma chart_transport (A f g : ℕ → ℕ)
    (bound : ∀ i, i<32 → A i<32)
    (inj : ∀ i j, i<32 → j<32 → A i = A j → i=j)
    (rule : ∀ x y z h : ℕ, x<32 → y<32 → z<32 → h<32 → x ^^^ y = z →
      let w := A x ^^^ A y ^^^ A z
      (A h=w ∨ A (h ^^^ x)=w ^^^ A x ∨ A (h ^^^ y)=w ^^^ A y ∨ A (h ^^^ z)=w ^^^ A z) →
      A h=w ∧ A (h ^^^ x)=w ^^^ A x ∧ A (h ^^^ y)=w ^^^ A y ∧ A (h ^^^ z)=w ^^^ A z)
    (hf : ∀ i, i<32 → f i<32) (ff : ∀ i, i<32 → f (f i)=i)
    (fl : ∀ i j, i<32 → j<32 → f (i ^^^ j)=f i ^^^ f j)
    (hg : ∀ i, i<32 → g i<32) (gg : ∀ i, i<32 → g (g i)=i)
    (gl : ∀ i j, i<32 → j<32 → g (i ^^^ j)=g i ^^^ g j) :
    let B := fun i => f (A (g i))
    (∀ i, i<32 → B i<32) ∧
    (∀ i j, i<32 → j<32 → B i = B j → i=j) ∧
    (∀ x y z h : ℕ, x<32 → y<32 → z<32 → h<32 → x ^^^ y = z →
      let w := B x ^^^ B y ^^^ B z
      (B h=w ∨ B (h ^^^ x)=w ^^^ B x ∨ B (h ^^^ y)=w ^^^ B y ∨ B (h ^^^ z)=w ^^^ B z) →
      B h=w ∧ B (h ^^^ x)=w ^^^ B x ∧ B (h ^^^ y)=w ^^^ B y ∧ B (h ^^^ z)=w ^^^ B z) := by
  intro B
  have fi (x y : ℕ) (hx : x<32) (hy : y<32) : f x = f y ↔ x=y :=
    ⟨fun e => (ff x hx).symm.trans ((congrArg f e).trans (ff y hy)),congrArg f⟩
  have lo (i : ℕ) (u : i<32) := bound (g i) (hg i u)
  refine ⟨fun i u => hf _ (lo _ u),?_,?_⟩
  · intro i j a b e
    have q := inj _ _ (hg _ a) (hg _ b) ((fi _ _ (lo _ a) (lo _ b)).mp e)
    exact (gg i a).symm.trans ((congrArg g q).trans (gg j b))
  intro x y z h a b c d e w r
  let W := A (g x) ^^^ A (g y) ^^^ A (g z)
  have small : W<32 := xor_small (xor_small (lo x a) (lo y b)) (lo z c)
  have eq : w = f W := by
    unfold w W B
    rw [fl _ _ (xor_small (lo _ a) (lo _ b)) (lo _ c),fl _ _ (lo _ a) (lo _ b)]
  have base : B h = w ↔ A (g h)=W := by
    rw [eq]
    exact fi _ _ (lo h d) small
  have lift (i : ℕ) (u : i<32) :
      B (h ^^^ i) = w ^^^ B i ↔ A (g h ^^^ g i)=W ^^^ A (g i) := by
    rw [eq]
    unfold B
    rw [gl h i d u,← fl _ _ small (lo _ u)]
    exact fi _ _ (bound _ (xor_small (hg h d) (hg i u))) (xor_small small (lo i u))
  rw [base,lift _ a,lift _ b,lift _ c] at r ⊢
  exact rule _ _ _ _ (hg x a) (hg y b) (hg z c) (hg h d)
    ((gl x y a b).symm.trans (congrArg g e)) r

/- The extra coordinates used by the finite replay can always be
obtained by independent changes of basis in the two binary spaces. -/
set_option maxHeartbeats 1600000 in
theorem normalized_table_rank (A : ℕ → ℕ)
    (bound : ∀ i, i<32 → A i<32)
    (inj : ∀ i j, i<32 → j<32 → A i = A j → i=j)
    (rule : ∀ x y z h : ℕ, x<32 → y<32 → z<32 → h<32 → x ^^^ y = z →
      let w := A x ^^^ A y ^^^ A z
      (A h=w ∨ A (h ^^^ x)=w ^^^ A x ∨ A (h ^^^ y)=w ^^^ A y ∨ A (h ^^^ z)=w ^^^ A z) →
      A h=w ∧ A (h ^^^ x)=w ^^^ A x ∧ A (h ^^^ y)=w ^^^ A y ∧ A (h ^^^ z)=w ^^^ A z)
    (base : (A 0 = 0 ∧ A 1 = 1 ∧ A 2 = 2 ∧ A 3 = 7 ∧ A 4 = 4 ∧ A 5 = 5 ∧ A 6 = 6 ∧ A 7 = 3 ∧ A 8 = 8 ∧ A 12 = 13 ∧ A 9 = 9 ∧ A 13 = 12) ∨
            (A 0 = 0 ∧ A 1 = 1 ∧ A 2 = 2 ∧ A 3 = 7 ∧ A 4 = 4 ∧ A 5 = 5 ∧ A 6 = 6 ∧ A 7 = 3 ∧ A 8 = 8 ∧ A 12 = 28 ∧ A 16 = 16 ∧ A 20 = 20 ∧ A 24 = 24 ∧ A 28 = 12)) :
    A 12 = 28 ∧
    (∀ x y, x<32 → y<32 →
      let d := A x ^^^ A y ^^^ A (x ^^^ y)
      d=0 ∨ d=4 ∨ d=16 ∨ d=20) ∧
    (∀ x, x<32 → x%4 ≠ 0 →
      (∃ i, i<32 ∧ A x ^^^ A i ^^^ A (x ^^^ i) = 16) ∧
      ∃ j, j<32 ∧ (A x ^^^ A j ^^^ A (x ^^^ j) = 4 ∨ A x ^^^ A j ^^^ A (x ^^^ j) = 20)) := by
  rcases base with h | h
  · obtain ⟨u,t,v,w,p⟩ := outside_solid A bound inj rule h
    obtain ⟨f,fa,_,fs,hf,ff,fl⟩ := shift_chart (A 10) u (bound _ (by decide))
    obtain ⟨g,_,gb,gs,hg,gg,gl⟩ := shift_chart t w v
    let B := fun i => f (A (g i))
    obtain ⟨a,b,c⟩ := chart_transport A f g bound inj rule hf ff fl hg gg gl
    have same (i j : ℕ) (ip : i<16) (jp : j<16) (eq : A i=j) : B i = j := by
      unfold B
      rw [gs i ip,eq,fs j jp]
    obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h12,h9,h13⟩ := h
    have at12 : B 12=13 := same 12 13 (by decide) (by decide) h12
    have at10 : B 10=16 := by unfold B; rw [gs 10 (by decide),fa]
    have at16 : B 16=10 := by unfold B; rw [gb,p,fs 10 (by decide)]
    have q := (separate_charts B a b c (.inl ⟨
        same 0 0 (by decide) (by decide) h0,
        same 1 1 (by decide) (by decide) h1,
        same 2 2 (by decide) (by decide) h2,
        same 3 7 (by decide) (by decide) h3,
        same 4 4 (by decide) (by decide) h4,
        same 5 5 (by decide) (by decide) h5,
        same 6 6 (by decide) (by decide) h6,
        same 7 3 (by decide) (by decide) h7,
        same 8 8 (by decide) (by decide) h8,
        same 12 13 (by decide) (by decide) h12,
        same 9 9 (by decide) (by decide) h9,
        same 13 12 (by decide) (by decide) h13,
        at10,at16⟩)).1
    omega
  · exact separate_charts A bound inj rule (.inr h)

end TransportCharts

section CoordinateDeviations

/-- Coordinate version in terms of the actual deviations. Each nonzero
translated line extends to its parallel mate in the second addition. -/
theorem normalized_deviations (A : ℕ → ℕ) (D : ℕ → ℕ → ℕ)
    (bound : ∀ i, i<32 → A i<32)
    (inj : ∀ i j, i<32 → j<32 → A i = A j → i=j)
    (law : ∀ x y, x<32 → y<32 →
      let h := D x y
      let w := A h
      h<32 ∧ w = A x ^^^ A y ^^^ A (x ^^^ y) ∧
      A (h ^^^ x) = w ^^^ A x ∧ A (h ^^^ y) = w ^^^ A y ∧
      A (h ^^^ (x ^^^ y)) = w ^^^ A (x ^^^ y))
    (base : (A 0 = 0 ∧ A 1 = 1 ∧ A 2 = 2 ∧ A 3 = 7 ∧ A 4 = 4 ∧ A 5 = 5 ∧ A 6 = 6 ∧ A 7 = 3 ∧ A 8 = 8 ∧ A 12 = 13 ∧ A 9 = 9 ∧ A 13 = 12) ∨
            (A 0 = 0 ∧ A 1 = 1 ∧ A 2 = 2 ∧ A 3 = 7 ∧ A 4 = 4 ∧ A 5 = 5 ∧ A 6 = 6 ∧ A 7 = 3 ∧ A 8 = 8 ∧ A 12 = 28 ∧ A 16 = 16 ∧ A 20 = 20 ∧ A 24 = 24 ∧ A 28 = 12)) :
    A 12 = 28 ∧
    (∀ x y, x<32 → y<32 → D x y = 0 ∨ D x y = 4 ∨ D x y = 16 ∨ D x y = 20) ∧
    (∀ x, x<32 → x%4 ≠ 0 →
      (∃ i, i<32 ∧ D x i = 16) ∧ ∃ j, j<32 ∧ (D x j=4 ∨ D x j=20)) := by
  have rule : ∀ x y z h : ℕ, x<32 → y<32 → z<32 → h<32 → x ^^^ y = z →
      let w := A x ^^^ A y ^^^ A z
      (A h=w ∨ A (h ^^^ x)=w ^^^ A x ∨ A (h ^^^ y)=w ^^^ A y ∨ A (h ^^^ z)=w ^^^ A z) →
      A h=w ∧ A (h ^^^ x)=w ^^^ A x ∧ A (h ^^^ y)=w ^^^ A y ∧ A (h ^^^ z)=w ^^^ A z := by
    intro x y z h hx hy hz hh e
    subst z
    intro w prem
    obtain ⟨hd,g,u,v,t⟩ := law x y hx hy
    have cancel (a : ℕ) (ha : a<32) (b : A (h ^^^ a) = A (D x y ^^^ a)) : h = D x y := by
      have m := inj _ _ (xor_small hh ha) (xor_small hd ha) b
      have p := congrArg (fun i => i ^^^ a) m
      simpa only [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero] using p
    have a : h = D x y := by
      rcases prem with p | p | p | p
      · exact inj _ _ hh hd (p.trans g.symm)
      · exact cancel x hx (p.trans (by rw [u,g]))
      · exact cancel y hy (p.trans (by rw [v,g]))
      · exact cancel _ hz (p.trans (by rw [t,g]))
    subst h
    rw [g] at u v t
    exact ⟨g,u,v,t⟩
  obtain ⟨d,sub,rich⟩ := normalized_table_rank A bound inj rule base
  rcases base with b | b
  · have h := b.2.2.2.2.2.2.2.2.2.1
    omega
  obtain ⟨h0,_,_,_,h4,_,_,_,_,_,h16,h20,_,_⟩ := b
  have hit (x y z : ℕ) (hx : x<32) (hy : y<32) (hz : z<32)
      (fix : A z=z) (q : A x ^^^ A y ^^^ A (x ^^^ y) = z) : D x y=z :=
    inj _ _ (law _ _ hx hy).1 hz ((law _ _ hx hy).2.1.trans (q.trans fix.symm))
  refine ⟨d,?_,?_⟩
  · intro x y hx hy
    rcases sub _ _ hx hy with g | g | g | g
    · exact .inl (hit _ _ 0 hx hy (by decide) h0 g)
    · exact .inr (.inl (hit _ _ 4 hx hy (by decide) h4 g))
    · exact .inr (.inr (.inl (hit _ _ 16 hx hy (by decide) h16 g)))
    · exact .inr (.inr (.inr (hit _ _ 20 hx hy (by decide) h20 g)))
  intro x hx v
  obtain ⟨⟨i,hi,a⟩,j,hj,c⟩ := rich _ hx v
  exact ⟨⟨i,hi,hit _ _ 16 hx hi (by decide) h16 a⟩,j,hj,
    c.imp (hit _ _ 4 hx hj (by decide) h4) (hit _ _ 20 hx hj (by decide) h20)⟩

end CoordinateDeviations

end OMA.R_mo_336798_R2
