import OMAReductions.R_oeis_a220949_R1

-- SPDX-License-Identifier: Apache-2.0
-- Reduction and polynomial definition: open-math-agents main.
-- All finite certificates are checked by the Lean kernel.
-- eval% constructs only untrusted witness data.

namespace A220949Nat

def add (p : Nat) : List Nat → List Nat → List Nat
  | [], b => b
  | a, [] => a
  | a :: as, b :: bs => (a + b) % p :: add p as bs

def scale (p c : Nat) (a : List Nat) : List Nat :=
  a.map (fun x => c * x % p)

def zero (n : Nat) : List Nat := List.replicate n 0

def one (n : Nat) : List Nat := (1 :: zero n).take n

def shift (p : Nat) (f a : List Nat) : List Nat :=
  match a.reverse with
  | [] => []
  | c :: b => add p (0 :: b.reverse) (scale p (p - c % p) f)

def mul (p : Nat) (f a : List Nat) : List Nat → List Nat
  | [] => zero f.length
  | c :: b => add p (scale p c a) (shift p f (mul p f a b))

def powAux (p : Nat) (f a : List Nat) : Nat → Nat → List Nat
  | 0, _ => one f.length
  | fuel + 1, e =>
    if e = 0 then one f.length
    else
      let b := powAux p f a fuel (e / 2)
      let c := mul p f b b
      if e % 2 = 0 then c else mul p f a c

def pow (p : Nat) (f a : List Nat) (e : Nat) : List Nat :=
  powAux p f a (e + 1) e

def powerSeq (p : Nat) (f a b : List Nat) : Nat → List (List Nat)
  | 0 => []
  | n + 1 => b :: powerSeq p f a (mul p f b a) n

def addNat : List Nat → List Nat → List Nat
  | [], b => b
  | a, [] => a
  | a :: as, b :: bs => (a + b) :: addNat as bs

def lincombNat : List Nat → List (List Nat) → List Nat
  | [], _ => []
  | _, [] => []
  | c :: a, b :: bs => addNat (b.map (c * ·)) (lincombNat a bs)

def lincomb (p : Nat) (a : List Nat) (M : List (List Nat)) : List Nat :=
  (lincombNat a M).map (· % p)

def dot : List Nat → List Nat → Nat
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => a * b + dot as bs

def matvec (p : Nat) (a : List Nat) (rows : List (List Nat)) : List Nat :=
  rows.map (fun r => dot a r % p)

def frob (p : Nat) (f a : List Nat) : List (List Nat) :=
  powerSeq p f (pow p f a p) (one f.length) f.length

def iter (p : Nat) (M : List (List Nat)) (a : List Nat) : Nat → List Nat
  | 0 => a
  | n + 1 => lincomb p (iter p M a n) M

def prod (p : Nat) (a : List Nat) : List Nat → List Nat
  | [] => []
  | c :: b => add p (scale p c a) (0 :: prod p a b)

def trim (a : List Nat) : List Nat :=
  (a.reverse.dropWhile (· == 0)).reverse

def scalarPowAux (p a : Nat) : Nat → Nat → Nat
  | 0, _ => 1
  | fuel + 1, e =>
    if e = 0 then 1
    else
      let b := scalarPowAux p a fuel (e / 2)
      let c := b * b % p
      if e % 2 = 0 then c else a * c % p

def scalarPow (p a e : Nat) : Nat := scalarPowAux p a (e+1) e

def divAux (p : Nat) (b : List Nat) (invb : Nat) :
    Nat → List Nat → List Nat × List Nat
  | 0, a => ([], a)
  | fuel + 1, a =>
    if b.isEmpty || decide (a.length < b.length) then ([], a)
    else
      let d := a.length - b.length
      let c := a.getLast! * invb % p
      let r := trim (add p a (scale p (p - c) (zero d ++ b)))
      let qr := divAux p b invb fuel r
      (add p (zero d ++ [c]) qr.1, qr.2)

def inverseAux (p : Nat) : Nat → List Nat → List Nat →
    List Nat → List Nat → List Nat
  | 0, _, _, _, _ => []
  | fuel + 1, a, b, u, v =>
    if b.isEmpty then scale p (scalarPow p (a.headD 0) (p - 2)) u
    else
      let qr := divAux p b (scalarPow p b.getLast! (p - 2)) (a.length + 1) a
      inverseAux p fuel b qr.2 v (add p u (scale p (p - 1) (prod p qr.1 v)))

def inverse (p : Nat) (f b : List Nat) : List Nat :=
  inverseAux p (f.length + 2) (f ++ [1]) (trim b) [] [1]

def coeffs (n p : Nat) : List Nat :=
  (List.range n).map (fun i => (2 * (n - i) + 1) % p)

def xvec (n : Nat) : List Nat := (0 :: 1 :: zero n).take n

end A220949Nat

namespace A220949Certificate

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

def ev (φ : R →+* S) (x : S) : List R → S
  | [] => 0
  | c :: a => φ c + x * ev φ x a

def add : List R → List R → List R
  | [], b => b
  | a, [] => a
  | a :: as, b :: bs => (a + b) :: add as bs

def scale (c : R) (a : List R) : List R := a.map (c * ·)

def zero (n : ℕ) : List R := List.replicate n 0

def one (n : ℕ) : List R := (1 :: zero n).take n

@[simp] lemma ev_nil (φ : R →+* S) (x : S) : ev φ x [] = 0 := rfl

@[simp] lemma ev_cons (φ : R →+* S) (x : S) (a : R) (l : List R) :
    ev φ x (a :: l) = φ a + x * ev φ x l := rfl

lemma ev_add (φ : R →+* S) (x : S) (a b : List R) :
    ev φ x (add a b) = ev φ x a + ev φ x b := by
  induction a generalizing b with
  | nil => simp [add]
  | cons c a ih =>
    cases b with
    | nil => simp [add]
    | cons d b => simp only [add, ev_cons, map_add, ih]; ring

lemma ev_scale (φ : R →+* S) (x : S) (c : R) (a : List R) :
    ev φ x (scale c a) = φ c * ev φ x a := by
  induction a with
  | nil => simp [scale]
  | cons d a ih => simp only [scale, List.map_cons, ev_cons, map_mul] at *; rw [ih]; ring

lemma ev_zero (φ : R →+* S) (x : S) (n : ℕ) : ev φ x (zero n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ev φ x (List.replicate n 0) = 0 at ih
    simp [zero, List.replicate_succ, ev, ih]

lemma ev_append (φ : R →+* S) (x : S) (a b : List R) :
    ev φ x (a ++ b) = ev φ x a + x ^ a.length * ev φ x b := by
  induction a with
  | nil => simp
  | cons c a ih => simp only [List.cons_append, ev_cons, ih, List.length_cons, pow_succ]; ring

@[simp] lemma length_scale (c : R) (a : List R) : (scale c a).length = a.length := by
  simp [scale]

@[simp] lemma length_zero (n : ℕ) : (zero n : List R).length = n := by simp [zero]

@[simp] lemma length_one (n : ℕ) : (one n : List R).length = n := by simp [one]

lemma ev_one (φ : R →+* S) (x : S) (n : ℕ) (hn : 0 < n) :
    ev φ x (one n) = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hz := ev_zero φ x m
  change ev φ x (List.replicate m 0) = 0 at hz
  simp [one, List.take_succ_cons, zero, ev, hz]

def lincomb : List R → List (List R) → List R
  | [], _ => []
  | _, [] => []
  | c :: a, b :: bs => add (scale c b) (lincomb a bs)

def coeffs (n p : ℕ) : List (ZMod p) :=
  (List.range n).map (fun i => (2 * (n - i) + 1 : ℕ))

def xvec (n p : ℕ) : List (ZMod p) :=
  (0 :: 1 :: zero n).take n

lemma hom_ev (ψ : S →+* T) (φ : R →+* S) (x : S) (a : List R) :
    ψ (ev φ x a) = ev (ψ.comp φ) (ψ x) a := by
  induction a with
  | nil => simp
  | cons c a ih => simp [ev, ih]

lemma ev_frobenius {p : ℕ} [Fact p.Prime] [CharP S p]
    (φ : ZMod p →+* S) (x : S) (a : List (ZMod p)) :
    ev φ (x ^ p) a = (ev φ x a) ^ p := by
  induction a with
  | nil => simp [ev, (Fact.out : p.Prime).ne_zero]
  | cons c a ih =>
    simp only [ev, add_pow_char, mul_pow, ← map_pow, ZMod.pow_card]
    rw [ih]

@[simp] lemma length_coeffs (n p : ℕ) : (coeffs n p).length = n := by simp [coeffs]

lemma length_xvec (n p : ℕ) (hn : 2 ≤ n) : (xvec n p).length = n := by
  simp [xvec]
  omega

lemma ev_xvec (φ : ZMod p →+* S) (x : S) (n : ℕ) (hn : 2 ≤ n) :
    ev φ x (xvec n p) = x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hz := ev_zero φ x m
  change ev φ x (List.replicate m 0) = 0 at hz
  simp [xvec, zero, List.take_succ_cons, Nat.add_comm 2, ev, hz]

end A220949Certificate

namespace A220949Nat

def lift (p : ℕ) (a : List ℕ) : List (ZMod p) := a.map (fun (c : ℕ) => (c : ZMod p))

@[simp] lemma lift_nil (p : ℕ) : lift p [] = [] := rfl

@[simp] lemma lift_cons (p c : ℕ) (a : List ℕ) :
    lift p (c :: a) = (c : ZMod p) :: lift p a := rfl

@[simp] lemma length_lift (p : ℕ) (a : List ℕ) : (lift p a).length = a.length := by
  simp [lift]

lemma lift_append (p : ℕ) (a b : List ℕ) :
    lift p (a ++ b) = lift p a ++ lift p b := by simp [lift]

lemma lift_mod (p : ℕ) (a : List ℕ) : lift p (a.map (· % p)) = lift p a := by
  simp [lift, List.map_map, Function.comp_def, ZMod.natCast_mod]

lemma cast_pred (p : ℕ) [NeZero p] : ((p - 1 : ℕ) : ZMod p) = -1 := by
  have hp : 1 ≤ p := Nat.one_le_iff_ne_zero.mpr (NeZero.ne p)
  rw [Nat.cast_sub hp, ZMod.natCast_self, Nat.cast_one, zero_sub]

lemma lift_addNat (p : ℕ) (a b : List ℕ) :
    lift p (addNat a b) = A220949Certificate.add (lift p a) (lift p b) := by
  induction a generalizing b with
  | nil => rfl
  | cons c a ih =>
    cases b with
    | nil => rfl
    | cons d b =>
      simp only [addNat, lift_cons, A220949Certificate.add, Nat.cast_add, ih]

lemma lift_map_mul (p c : ℕ) (a : List ℕ) :
    lift p (a.map (c * ·)) = A220949Certificate.scale (c : ZMod p) (lift p a) := by
  simp only [lift, A220949Certificate.scale, List.map_map, Function.comp_def, Nat.cast_mul]

lemma lift_add (p : ℕ) (a b : List ℕ) :
    lift p (add p a b) = A220949Certificate.add (lift p a) (lift p b) := by
  induction a generalizing b with
  | nil => rfl
  | cons c a ih =>
    cases b with
    | nil => rfl
    | cons d b =>
      simp only [add, lift_cons, A220949Certificate.add, ZMod.natCast_mod, Nat.cast_add, ih]

lemma lift_scale (p c : ℕ) (a : List ℕ) :
    lift p (scale p c a) = A220949Certificate.scale (c : ZMod p) (lift p a) := by
  simp only [scale, lift, A220949Certificate.scale, List.map_map, Function.comp_def,
    ZMod.natCast_mod, Nat.cast_mul]

lemma lift_zero (p n : ℕ) : lift p (zero n) = A220949Certificate.zero n := by
  simp [lift, zero, A220949Certificate.zero]

lemma lift_one (p n : ℕ) : lift p (one n) = A220949Certificate.one n := by
  simp [lift, one, zero, A220949Certificate.one, A220949Certificate.zero]

lemma lift_lincombNat (p : ℕ) (a : List ℕ) (M : List (List ℕ)) :
    lift p (lincombNat a M) =
      A220949Certificate.lincomb (lift p a) (M.map (lift p)) := by
  induction a generalizing M with
  | nil => rfl
  | cons c a ih =>
    cases M with
    | nil => rfl
    | cons b M =>
      simp only [lincombNat, lift_addNat, lift_map_mul, ih, lift_cons,
        List.map_cons, A220949Certificate.lincomb]

lemma lift_lincomb (p : ℕ) (a : List ℕ) (M : List (List ℕ)) :
    lift p (lincomb p a M) =
      A220949Certificate.lincomb (lift p a) (M.map (lift p)) := by
  rw [lincomb, lift_mod, lift_lincombNat]

lemma lift_coeffs (n p : ℕ) : lift p (coeffs n p) = A220949Certificate.coeffs n p := by
  simp only [lift, coeffs, A220949Certificate.coeffs, List.map_map,
    Function.comp_def, ZMod.natCast_mod]

lemma lift_xvec (n p : ℕ) : lift p (xvec n) = A220949Certificate.xvec n p := by
  simp [lift, xvec, zero, A220949Certificate.xvec, A220949Certificate.zero]

end A220949Nat

namespace A220949Certificate

open Polynomial

theorem irreducible_of_frobenius_coprime
    {k : Type*} [Field k] [Finite k] {f : Polynomial k}
    (hmonic : f.Monic) (hpos : 0 < f.natDegree)
    (hf : f ∣ X ^ (Nat.card k) ^ f.natDegree - X)
    (hcop : ∀ d : ℕ, 0 < d → d < f.natDegree → d ∣ f.natDegree →
      IsCoprime f (X ^ (Nat.card k) ^ d - X)) : Irreducible f := by
  obtain ⟨g, hg, hgf⟩ := exists_irreducible_of_natDegree_pos hpos
  apply (associated_of_dvd_of_natDegree_le hgf hmonic.ne_zero ?_).irreducible hg
  by_contra h
  have hlt : g.natDegree < f.natDegree := lt_of_not_ge h
  have hd : g.natDegree ∣ f.natDegree :=
    hg.natDegree_dvd_of_dvd_X_pow_card_pow_sub_X (dvd_trans hgf hf)
  have hgg : g ∣ X ^ (Nat.card k) ^ g.natDegree - X :=
    hg.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp (dvd_refl _)
  exact hg.not_isUnit
    ((hcop g.natDegree hg.natDegree_pos hlt hd).isUnit_of_dvd' hgf hgg)

end A220949Certificate



namespace A220949Certificate

open Polynomial

theorem root_inverse_coprime
    {k : Type*} [CommRing k] (f g v : Polynomial k)
    (h : AdjoinRoot.mk f g * AdjoinRoot.mk f v = 1) : IsCoprime f g := by
  have hz : AdjoinRoot.mk f (g * v - 1) = 0 := by
    rw [map_sub, map_mul, map_one, h, sub_self]
  obtain ⟨q, hq⟩ := AdjoinRoot.mk_eq_zero.mp hz
  refine ⟨-q, v, ?_⟩
  calc
    -q * f + v * g = -(f * q) + g * v := by ring
    _ = -(g * v - 1) + g * v := by rw [← hq]
    _ = 1 := by ring

end A220949Certificate

namespace A220949Certificate
open Polynomial

theorem irreducible_of_root_frobenius
    {p : ℕ} [Fact p.Prime] {f : Polynomial (ZMod p)}
    (hmonic : f.Monic) (hpos : 0 < f.natDegree)
    (hf : AdjoinRoot.root f ^ p ^ f.natDegree = AdjoinRoot.root f)
    (hcop : ∀ d : ℕ, 0 < d → d < f.natDegree → d ∣ f.natDegree →
      ∃ v : Polynomial (ZMod p),
        (AdjoinRoot.root f ^ p ^ d - AdjoinRoot.root f) * AdjoinRoot.mk f v = 1) :
    Irreducible f := by
  have hcard : Nat.card (ZMod p) = p := by
    rw [Nat.card_eq_fintype_card, ZMod.card]
  apply irreducible_of_frobenius_coprime hmonic hpos
  · apply AdjoinRoot.mk_eq_zero.mp
    simpa only [hcard, map_sub, map_pow, AdjoinRoot.mk_X] using sub_eq_zero.mpr hf
  · intro d h0 hlt hd
    obtain ⟨v, hv⟩ := hcop d h0 hlt hd
    apply root_inverse_coprime f _ v
    simpa only [hcard, map_sub, map_pow, AdjoinRoot.mk_X] using hv

end A220949Certificate

namespace A220949Packed
open A220949Nat

def encode (B : ℕ) : List ℕ → ℕ
  | [] => 0
  | c :: a => c + B * encode B a

def decode (B : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, v => v % B :: decode B n (v / B)

lemma decode_encode (B : ℕ) (hB : 0 < B) (a : List ℕ)
    (ha : ∀ c ∈ a, c < B) : decode B a.length (encode B a) = a := by
  induction a with
  | nil => rfl
  | cons c a ih =>
    have hc : c < B := ha c (by simp)
    have ht : ∀ d ∈ a, d < B := fun d hd => ha d (by simp [hd])
    change (c + B * encode B a) % B ::
      decode B a.length ((c + B * encode B a) / B) = c :: a
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc,
      Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hc, Nat.zero_add, ih ht]

lemma length_decode (B n v : ℕ) : (decode B n v).length = n := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => simp only [decode, List.length_cons, ih]

lemma encode_zero (B n : ℕ) : encode B (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, encode, ih]

lemma encode_addNat (B : ℕ) (a b : List ℕ) :
    encode B (addNat a b) = encode B a + encode B b := by
  induction a generalizing b with
  | nil => simp [addNat, encode]
  | cons c a ih =>
    cases b with
    | nil => simp [addNat, encode]
    | cons d b =>
      simp only [addNat, encode, ih]
      ring

lemma encode_scaleNat (B c : ℕ) (a : List ℕ) :
    encode B (a.map (c * ·)) = c * encode B a := by
  induction a with
  | nil => simp [encode]
  | cons d a ih =>
    simp only [List.map_cons, encode, ih]
    ring

lemma length_addNat (a b : List ℕ) :
    (addNat a b).length = max a.length b.length := by
  induction a generalizing b with
  | nil => simp [addNat]
  | cons c a ih =>
    cases b with
    | nil => simp [addNat]
    | cons d b => simp [addNat, ih, Nat.succ_max_succ]

lemma bound_addNat (a b : List ℕ) (u v : ℕ)
    (ha : ∀ c ∈ a, c ≤ u) (hb : ∀ c ∈ b, c ≤ v) :
    ∀ c ∈ addNat a b, c ≤ u + v := by
  induction a generalizing b with
  | nil =>
    intro c hc
    have h := hb c hc
    omega
  | cons x a ih =>
    cases b with
    | nil =>
      intro c hc
      have h := ha c hc
      omega
    | cons y b =>
      intro c hc
      change c ∈ (x + y) :: addNat a b at hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact Nat.add_le_add (ha x (by simp)) (hb y (by simp))
      · exact ih b (fun c hc => ha c (by simp [hc]))
          (fun c hc => hb c (by simp [hc])) c hc

lemma bound_scaleNat (c : ℕ) (a : List ℕ) (u v : ℕ)
    (hc : c ≤ u) (ha : ∀ x ∈ a, x ≤ v) :
    ∀ x ∈ a.map (c * ·), x ≤ u * v := by
  intro x hx
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
  exact Nat.mul_le_mul hc (ha d hd)

def prodNat (a : List ℕ) : List ℕ → List ℕ
  | [] => List.replicate a.length 0
  | c :: b => addNat (a.map (c * ·)) (0 :: prodNat a b)

lemma length_prodNat (a b : List ℕ) :
    (prodNat a b).length = a.length + b.length := by
  induction b with
  | nil => simp [prodNat]
  | cons c b ih =>
    simp only [prodNat, length_addNat, List.length_map, List.length_cons, ih]
    omega

lemma encode_prodNat (B : ℕ) (a b : List ℕ) :
    encode B (prodNat a b) = encode B a * encode B b := by
  induction b with
  | nil => simp [prodNat, encode_zero, encode]
  | cons c b ih =>
    simp only [prodNat, encode_addNat, encode_scaleNat, encode, ih]
    ring

lemma bound_prodNat (p : ℕ) (a b : List ℕ)
    (ha : ∀ c ∈ a, c ≤ p) (hb : ∀ c ∈ b, c ≤ p) :
    ∀ c ∈ prodNat a b, c ≤ b.length * (p * p) := by
  induction b with
  | nil =>
    intro c hc
    have hz : c = 0 := (List.mem_replicate.mp hc).2
    subst c
    simp
  | cons x b ih =>
    have hx : x ≤ p := hb x (by simp)
    have ht : ∀ c ∈ b, c ≤ p := fun c hc => hb c (by simp [hc])
    intro c hc
    have hright : ∀ d ∈ 0 :: prodNat a b, d ≤ b.length * (p * p) := by
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact Nat.zero_le _
      · exact ih ht d hd
    have h := bound_addNat (a.map (x * ·)) (0 :: prodNat a b)
      (p * p) (b.length * (p * p)) (bound_scaleNat x a p p hx ha) hright c hc
    calc
      c ≤ p * p + b.length * (p * p) := h
      _ = (x :: b).length * (p * p) := by simp only [List.length_cons]; ring

def fastProd (p : ℕ) (a b : List ℕ) : List ℕ :=
  let B := (b.length + 1) * (p * p) + 1
  decode B (a.length + b.length) (encode B a * encode B b)

lemma fastProd_eq (p : ℕ) (a b : List ℕ)
    (ha : ∀ c ∈ a, c ≤ p) (hb : ∀ c ∈ b, c ≤ p) :
    fastProd p a b = prodNat a b := by
  let B := (b.length + 1) * (p * p) + 1
  have hB : 0 < B := by dsimp [B]; omega
  have hbB : b.length * (p * p) < B := by dsimp [B]; rw [Nat.add_mul]; omega
  have hc : ∀ c ∈ prodNat a b, c < B :=
    fun c hc => lt_of_le_of_lt (bound_prodNat p a b ha hb c hc) hbB
  change decode B (a.length + b.length) (encode B a * encode B b) = _
  rw [← encode_prodNat, ← length_prodNat]
  exact decode_encode B hB _ hc

end A220949Packed

namespace A220949Packed

lemma lincombNat_length_le (n : ℕ) (a : List ℕ) (M : List (List ℕ))
    (hM : ∀ b ∈ M, b.length ≤ n) :
    (A220949Nat.lincombNat a M).length ≤ n := by
  induction a generalizing M with
  | nil => simp [A220949Nat.lincombNat]
  | cons c a ih =>
    cases M with
    | nil => simp [A220949Nat.lincombNat]
    | cons b M =>
      rw [A220949Nat.lincombNat, length_addNat, List.length_map]
      exact max_le (hM b (by simp)) (ih M (fun b hb => hM b (by simp [hb])))

lemma lincombNat_length (n : ℕ) (a : List ℕ) (M : List (List ℕ))
    (hlen : a.length = M.length) (ha : a ≠ [])
    (hM : ∀ b ∈ M, b.length = n) :
    (A220949Nat.lincombNat a M).length = n := by
  cases a with
  | nil => exact (ha rfl).elim
  | cons c a =>
    cases M with
    | nil => simp at hlen
    | cons b M =>
      rw [A220949Nat.lincombNat, length_addNat, List.length_map, hM b (by simp)]
      exact Nat.max_eq_left (lincombNat_length_le n a M
        (fun d hd => (hM d (by simp [hd])).le))

lemma lincombNat_bound (p : ℕ) (a : List ℕ) (M : List (List ℕ))
    (ha : ∀ c ∈ a, c ≤ p) (hM : ∀ b ∈ M, ∀ c ∈ b, c ≤ p) :
    ∀ c ∈ A220949Nat.lincombNat a M, c ≤ a.length * (p * p) := by
  induction a generalizing M with
  | nil => simp [A220949Nat.lincombNat]
  | cons d a ih =>
    cases M with
    | nil => simp [A220949Nat.lincombNat]
    | cons b M =>
      have hb : ∀ c ∈ b.map (d * ·), c ≤ p * p := by
        intro c hc
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
        exact Nat.mul_le_mul (ha d (by simp)) (hM b (by simp) x hx)
      have ht : ∀ c ∈ A220949Nat.lincombNat a M, c ≤ a.length * (p * p) :=
        ih M (fun c hc => ha c (by simp [hc]))
          (fun b hb c hc => hM b (by simp [hb]) c hc)
      intro c hc
      have h := bound_addNat _ _ _ _ hb ht c hc
      simpa only [List.length_cons, Nat.succ_mul, Nat.add_comm] using h

end A220949Packed

namespace A220949Packed

lemma encode_lincombNat (B : ℕ) (a : List ℕ) (M : List (List ℕ)) :
    encode B (A220949Nat.lincombNat a M) =
      A220949Nat.dot a (M.map (encode B)) := by
  induction a generalizing M with
  | nil => simp [A220949Nat.lincombNat, encode, A220949Nat.dot]
  | cons c a ih =>
    cases M with
    | nil => simp [A220949Nat.lincombNat, encode, A220949Nat.dot]
    | cons b M =>
      simp only [A220949Nat.lincombNat, encode_addNat, encode_scaleNat, ih,
        List.map_cons, A220949Nat.dot]

def fastLin (p n : ℕ) (a : List ℕ) (M : List (List ℕ)) : List ℕ :=
  let B := (a.length + 1) * (p * p) + 1
  (decode B n (A220949Nat.dot a (M.map (encode B)))).map (· % p)

lemma fastLin_eq (p n : ℕ) (a : List ℕ) (M : List (List ℕ))
    (hlen : a.length = M.length) (hne : a ≠ [])
    (hlens : ∀ b ∈ M, b.length = n)
    (ha : ∀ c ∈ a, c ≤ p) (hM : ∀ b ∈ M, ∀ c ∈ b, c ≤ p) :
    fastLin p n a M = A220949Nat.lincomb p a M := by
  let B := (a.length + 1) * (p * p) + 1
  have hB : 0 < B := by dsimp [B]; omega
  have hbB : a.length * (p * p) < B := by
    dsimp [B]
    rw [Nat.add_mul]
    omega
  have hc : ∀ c ∈ A220949Nat.lincombNat a M, c < B :=
    fun c hc => lt_of_le_of_lt (lincombNat_bound p a M ha hM c hc) hbB
  change (decode B n (A220949Nat.dot a (M.map (encode B)))).map (· % p) = _
  rw [← encode_lincombNat, ← lincombNat_length n a M hlen hne hlens,
    decode_encode B hB _ hc]
  rfl

end A220949Packed

namespace A220949Certificate
variable {R S : Type*} [CommRing R] [CommRing S]

lemma matrix_powers (φ : R →+* S) (x y : S) (M : List (List R))
    (hzero : ev φ x (M.getD 0 []) = 1)
    (hstep : ∀ i : ℕ, i + 1 < M.length →
      ev φ x (M.getD (i + 1) []) = ev φ x (M.getD i []) * y) :
    ∀ i : ℕ, i < M.length → ev φ x (M.getD i []) = y ^ i := by
  intro i
  induction i with
  | zero => intro hi; simpa only [pow_zero] using hzero
  | succ i ih =>
    intro hi
    rw [hstep i hi, ih (by omega), pow_succ]

lemma ev_lincomb_of_scaled_powers (φ : R →+* S) (x y z : S)
    (a : List R) (M : List (List R))
    (hlen : a.length = M.length)
    (hM : ∀ i : ℕ, i < M.length → ev φ x (M.getD i []) = z * y ^ i) :
    ev φ x (lincomb a M) = z * ev φ y a := by
  induction a generalizing M z with
  | nil => simp [lincomb]
  | cons c a ih =>
    cases M with
    | nil => simp at hlen
    | cons b M =>
      have hb : ev φ x b = z := by
        have h := hM 0 (by simp)
        simpa only [List.getD_cons_zero, pow_zero, mul_one] using h
      have ht : ∀ i : ℕ, i < M.length →
          ev φ x (M.getD i []) = (z * y) * y ^ i := by
        intro i hi
        have h := hM (i + 1) (by simpa only [List.length_cons] using Nat.succ_lt_succ hi)
        rw [List.getD_cons_succ] at h
        calc
          ev φ x (M.getD i []) = z * y ^ (i + 1) := h
          _ = (z * y) * y ^ i := by rw [pow_succ]; ring
      rw [lincomb, ev_add, ev_scale, hb,
        ih (z * y) M (by simpa only [List.length_cons, Nat.succ.injEq] using hlen) ht,
        ev_cons]
      ring

lemma ev_lincomb_of_powers (φ : R →+* S) (x y : S)
    (a : List R) (M : List (List R))
    (hlen : a.length = M.length)
    (hM : ∀ i : ℕ, i < M.length → ev φ x (M.getD i []) = y ^ i) :
    ev φ x (lincomb a M) = ev φ y a := by
  simpa only [one_mul] using
    ev_lincomb_of_scaled_powers φ x y 1 a M hlen
      (fun i hi => by simpa only [one_mul] using hM i hi)

end A220949Certificate

namespace A220949Certificate

variable {S : Type*} [CommRing S]

def pad (N : ℕ) (a : List ℕ) : List ℕ :=
  a ++ List.replicate (N - a.length) 0

def mulCheck (p N : ℕ) (f a b r q : List ℕ) : Bool :=
  pad N ((A220949Packed.fastProd p a b).map (· % p)) ==
  pad N ((A220949Nat.addNat r (A220949Packed.fastProd p (f ++ [1]) q)).map (· % p))

lemma ev_lift_pad (p N : ℕ) (φ : ZMod p →+* S) (x : S) (a : List ℕ) :
    ev φ x (A220949Nat.lift p (pad N a)) = ev φ x (A220949Nat.lift p a) := by
  rw [pad, A220949Nat.lift_append, ev_append]
  have hz : A220949Nat.lift p (List.replicate (N - a.length) 0) =
      (zero (N - a.length) : List (ZMod p)) := A220949Nat.lift_zero p _
  rw [hz, ev_zero, mul_zero, add_zero]

lemma ev_lift_prodNat (p : ℕ) (φ : ZMod p →+* S) (x : S) (a b : List ℕ) :
    ev φ x (A220949Nat.lift p (A220949Packed.prodNat a b)) =
      ev φ x (A220949Nat.lift p a) * ev φ x (A220949Nat.lift p b) := by
  induction b with
  | nil =>
    change ev φ x (A220949Nat.lift p (A220949Nat.zero a.length)) = _
    rw [A220949Nat.lift_zero, ev_zero, A220949Nat.lift_nil, ev_nil, mul_zero]
  | cons c b ih =>
    rw [A220949Packed.prodNat, A220949Nat.lift_addNat,
      A220949Nat.lift_map_mul, A220949Nat.lift_cons, ev_add, ev_scale,
      ev_cons, ih, A220949Nat.lift_cons, ev_cons]
    simp only [Nat.cast_zero, map_zero, zero_add]
    ring

lemma cert_mul_sound (p N : ℕ) (φ : ZMod p →+* S) (x : S)
    (f a b r q : List ℕ) (hp : 1 ≤ p)
    (hf : ev φ x (A220949Nat.lift p f) + x ^ f.length = 0)
    (hfbound : ∀ c ∈ f, c ≤ p)
    (ha : ∀ c ∈ a, c ≤ p) (hb : ∀ c ∈ b, c ≤ p)
    (hq : ∀ c ∈ q, c ≤ p)
    (hc : mulCheck p N f a b r q = true) :
    ev φ x (A220949Nat.lift p a) * ev φ x (A220949Nat.lift p b) =
      ev φ x (A220949Nat.lift p r) := by
  have hfull : ∀ c ∈ f ++ [1], c ≤ p := by
    intro c h
    rcases List.mem_append.mp h with h | h
    · exact hfbound c h
    · have he : c = 1 := List.mem_singleton.mp h
      simpa only [he] using hp
  have heq : pad N ((A220949Packed.fastProd p a b).map (· % p)) =
      pad N ((A220949Nat.addNat r (A220949Packed.fastProd p (f ++ [1]) q)).map (· % p)) := by
    simpa only [mulCheck, beq_iff_eq] using hc
  have hv := congrArg (fun l => ev φ x (A220949Nat.lift p l)) heq
  rw [ev_lift_pad, ev_lift_pad, A220949Nat.lift_mod, A220949Nat.lift_mod,
    A220949Packed.fastProd_eq p a b ha hb,
    A220949Packed.fastProd_eq p (f ++ [1]) q hfull hq,
    A220949Nat.lift_addNat, ev_add, ev_lift_prodNat, ev_lift_prodNat] at hv
  have hz : ev φ x (A220949Nat.lift p (f ++ [1])) = 0 := by
    rw [A220949Nat.lift_append, ev_append, A220949Nat.length_lift]
    simpa only [A220949Nat.lift_cons, A220949Nat.lift_nil, ev_cons, ev_nil,
      Nat.cast_one, map_one, mul_zero, add_zero, mul_one] using hf
  simpa only [hz, zero_mul, add_zero] using hv

end A220949Certificate

namespace A220949Certificate

structure PowRow where
  bit : Bool
  square : List ℕ
  qs : List ℕ
  next : List ℕ
  qn : List ℕ

def powBound (p : ℕ) (a : List ℕ) : Bool :=
  a.all (fun c => decide (c ≤ p))

def powRowCheck (p N : ℕ) (f base prev : List ℕ) (r : PowRow) : Bool :=
  powBound p r.square && powBound p r.qs && powBound p r.next && powBound p r.qn &&
  mulCheck p N f prev prev r.square r.qs &&
  if r.bit then mulCheck p N f r.square base r.next r.qn else r.next == r.square

def powTraceCheck (p N : ℕ) (f base : List ℕ) : List ℕ → List PowRow → Bool
  | _, [] => true
  | prev, r :: rs => powRowCheck p N f base prev r && powTraceCheck p N f base r.next rs

def powTraceEnd : List ℕ → List PowRow → List ℕ
  | prev, [] => prev
  | _, r :: rs => powTraceEnd r.next rs

def powTraceExp : ℕ → List PowRow → ℕ
  | e, [] => e
  | e, r :: rs => powTraceExp (2 * e + if r.bit then 1 else 0) rs

lemma powBound_sound {p : ℕ} {a : List ℕ} (h : powBound p a = true) :
    ∀ c ∈ a, c ≤ p := by
  intro c hc
  exact of_decide_eq_true ((List.all_eq_true.mp h) c hc)

variable {S : Type*} [CommRing S]

lemma powTrace_sound (p N : ℕ) (φ : ZMod p →+* S) (x : S)
    (f base : List ℕ) (hp : 1 ≤ p)
    (hf : ev φ x (A220949Nat.lift p f) + x ^ f.length = 0)
    (hfbound : ∀ c ∈ f, c ≤ p) (hbase : ∀ c ∈ base, c ≤ p)
    (hbaseval : ev φ x (A220949Nat.lift p base) = x)
    (rows : List PowRow) (prev : List ℕ) (e : ℕ)
    (hprev : ∀ c ∈ prev, c ≤ p)
    (hprevval : ev φ x (A220949Nat.lift p prev) = x ^ e)
    (hcheck : powTraceCheck p N f base prev rows = true) :
    ev φ x (A220949Nat.lift p (powTraceEnd prev rows)) = x ^ powTraceExp e rows := by
  induction rows generalizing prev e with
  | nil => exact hprevval
  | cons r rows ih =>
    have hh := Bool.and_eq_true_iff.mp hcheck
    have hrow : powBound p r.square = true ∧ powBound p r.qs = true ∧
        powBound p r.next = true ∧ powBound p r.qn = true ∧
        mulCheck p N f prev prev r.square r.qs = true ∧
        (if r.bit then mulCheck p N f r.square base r.next r.qn
          else r.next == r.square) = true := by
      simpa only [powRowCheck, Bool.and_eq_true, and_assoc] using hh.1
    rcases hrow with ⟨hsquare, hqs, hnext, hqn, hmul, hbranch⟩
    have hsq := cert_mul_sound p N φ x f prev prev r.square r.qs hp hf hfbound
      hprev hprev (powBound_sound hqs) hmul
    have hnextval : ev φ x (A220949Nat.lift p r.next) =
        x ^ (2 * e + if r.bit then 1 else 0) := by
      cases hbit : r.bit with
      | false =>
        have heq : r.next = r.square := by
          have hb : (r.next == r.square) = true := by simpa only [hbit, Bool.false_eq_true,
            ite_false] using hbranch
          exact beq_iff_eq.mp hb
        rw [heq, ← hsq, hprevval]
        simp only [hbit, Bool.false_eq_true, ite_false, Nat.add_zero, two_mul, pow_add]
      | true =>
        have hb : mulCheck p N f r.square base r.next r.qn = true := by
          simpa only [hbit, ite_true] using hbranch
        have hm := cert_mul_sound p N φ x f r.square base r.next r.qn hp hf hfbound
          (powBound_sound hsquare) hbase (powBound_sound hqn) hb
        rw [← hm, ← hsq, hprevval, hbaseval]
        simp only [ite_true, two_mul, pow_add, pow_one]
    exact ih r.next (2 * e + if r.bit then 1 else 0) (powBound_sound hnext)
      hnextval hh.2

lemma nat_one_bound (p n : ℕ) (hp : 1 ≤ p) :
    ∀ c ∈ A220949Nat.one n, c ≤ p := by
  intro c hc
  have hc' : c ∈ 1 :: A220949Nat.zero n := List.mem_of_mem_take hc
  rcases List.mem_cons.mp hc' with rfl | hc'
  · exact hp
  · have hz : c = 0 := (List.mem_replicate.mp hc').2
    subst c
    exact Nat.zero_le p

lemma powTrace_from_one (p N n : ℕ) (φ : ZMod p →+* S) (x : S)
    (f base output : List ℕ) (rows : List PowRow) (hp : 1 ≤ p) (hn : 0 < n)
    (hf : ev φ x (A220949Nat.lift p f) + x ^ f.length = 0)
    (hfbound : ∀ c ∈ f, c ≤ p) (hbase : ∀ c ∈ base, c ≤ p)
    (hbaseval : ev φ x (A220949Nat.lift p base) = x)
    (hcheck : powTraceCheck p N f base (A220949Nat.one n) rows = true)
    (hexp : powTraceExp 0 rows = p)
    (hend : powTraceEnd (A220949Nat.one n) rows = output) :
    ev φ x (A220949Nat.lift p output) = x ^ p := by
  have hv : ev φ x (A220949Nat.lift p (A220949Nat.one n)) = x ^ 0 := by
    rw [A220949Nat.lift_one, ev_one φ x n hn, pow_zero]
  have h := powTrace_sound p N φ x f base hp hf hfbound hbase hbaseval rows
    (A220949Nat.one n) 0 (nat_one_bound p n hp) hv hcheck
  simpa only [hend, hexp] using h

end A220949Certificate

namespace A220949Certificate

def vecCheck (p n : ℕ) (a : List ℕ) : Bool :=
  decide (a.length = n) && powBound p a

def matrixCheck (p n : ℕ) (M : List (List ℕ)) : Bool :=
  M.all (vecCheck p n)

lemma vecCheck_sound {p n : ℕ} {a : List ℕ} (h : vecCheck p n a = true) :
    a.length = n ∧ ∀ c ∈ a, c ≤ p := by
  have hh := Bool.and_eq_true_iff.mp h
  exact ⟨of_decide_eq_true hh.1, powBound_sound hh.2⟩

lemma matrixCheck_sound {p n : ℕ} {M : List (List ℕ)} (h : matrixCheck p n M = true) :
    ∀ a ∈ M, a.length = n ∧ ∀ c ∈ a, c ≤ p := by
  intro a ha
  exact vecCheck_sound ((List.all_eq_true.mp h) a ha)

lemma getD_mem_of_lt {α : Type*} (L : List α) (d : α) (i : ℕ) (hi : i < L.length) :
    L.getD i d ∈ L := by
  induction L generalizing i with
  | nil => simp at hi
  | cons a L ih =>
    cases i with
    | zero => simp only [List.getD_cons_zero, List.mem_cons, true_or]
    | succ i =>
      rw [List.getD_cons_succ]
      exact List.mem_cons_of_mem a (ih i (by simpa only [List.length_cons,
        Nat.succ_lt_succ_iff] using hi))

lemma getD_bound (p : ℕ) (L : List (List ℕ))
    (hb : ∀ a ∈ L, ∀ c ∈ a, c ≤ p) :
    ∀ i : ℕ, ∀ c ∈ L.getD i [], c ≤ p := by
  induction L with
  | nil => simp
  | cons a L ih =>
    intro i
    cases i with
    | zero => simpa only [List.getD_cons_zero] using hb a (by simp)
    | succ i =>
      simpa only [List.getD_cons_succ] using
        ih (fun b hb' c hc => hb b (by simp [hb']) c hc) i

lemma nat_coeffs_bound (n p : ℕ) (hp : 0 < p) :
    ∀ c ∈ A220949Nat.coeffs n p, c ≤ p := by
  intro c hc
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
  exact (Nat.mod_lt _ hp).le

lemma nat_xvec_bound (n p : ℕ) (hp : 1 ≤ p) :
    ∀ c ∈ A220949Nat.xvec n, c ≤ p := by
  intro c hc
  have hc' : c ∈ 0 :: 1 :: A220949Nat.zero n := List.mem_of_mem_take hc
  rcases List.mem_cons.mp hc' with rfl | hc'
  · exact Nat.zero_le p
  · rcases List.mem_cons.mp hc' with rfl | hc'
    · exact hp
    · have hz : c = 0 := (List.mem_replicate.mp hc').2
      subst c
      exact Nat.zero_le p

lemma nat_add_bound (p : ℕ) (hp : 0 < p) (a b : List ℕ)
    (ha : ∀ c ∈ a, c ≤ p) (hb : ∀ c ∈ b, c ≤ p) :
    ∀ c ∈ A220949Nat.add p a b, c ≤ p := by
  induction a generalizing b with
  | nil => exact hb
  | cons d a ih =>
    cases b with
    | nil => exact ha
    | cons e b =>
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact (Nat.mod_lt _ hp).le
      · exact ih b (fun c hc => ha c (by simp [hc]))
          (fun c hc => hb c (by simp [hc])) c hc

lemma nat_scale_bound (p : ℕ) (hp : 0 < p) (c : ℕ) (a : List ℕ) :
    ∀ d ∈ A220949Nat.scale p c a, d ≤ p := by
  intro d hd
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
  exact (Nat.mod_lt _ hp).le

lemma nat_difference_value {S : Type*} [CommRing S] {p : ℕ} [NeZero p]
    (φ : ZMod p →+* S) (x : S) (a b : List ℕ) :
    ev φ x (A220949Nat.lift p (A220949Nat.add p a (A220949Nat.scale p (p - 1) b))) =
      ev φ x (A220949Nat.lift p a) - ev φ x (A220949Nat.lift p b) := by
  rw [A220949Nat.lift_add, A220949Nat.lift_scale, A220949Nat.cast_pred,
    ev_add, ev_scale, map_neg, map_one, neg_one_mul, sub_eq_add_neg]

lemma getD_length_of_matrixCheck {p n : ℕ} (M : List (List ℕ))
    (hm : matrixCheck p n M = true) (i : ℕ) (hi : i < M.length) :
    (M.getD i []).length = n :=
  (matrixCheck_sound hm (M.getD i []) (getD_mem_of_lt M [] i hi)).1

end A220949Certificate

namespace A220949Certificate

variable {S : Type*} [CommRing S]

def cachedLin (p n : ℕ) (E a : List ℕ) : List ℕ :=
  let B := (n + 1) * (p * p) + 1
  (A220949Packed.decode B n (A220949Nat.dot a E)).map (· % p)

def linCheck (p n : ℕ) (E a r : List ℕ) : Bool :=
  cachedLin p n E a == r

lemma linCheck_sound {p n : ℕ} [Fact p.Prime] [CharP S p]
    (φ : ZMod p →+* S) (x : S) (E a r : List ℕ) (M : List (List ℕ))
    (hn : 0 < n) (haLen : a.length = n) (hMLen : M.length = n)
    (hlens : ∀ b ∈ M, b.length = n)
    (ha : ∀ c ∈ a, c ≤ p) (hMbound : ∀ b ∈ M, ∀ c ∈ b, c ≤ p)
    (hE : E = M.map (A220949Packed.encode ((n + 1) * (p * p) + 1)))
    (hMval : ∀ i : ℕ, i < (M.map (A220949Nat.lift p)).length →
      ev φ x ((M.map (A220949Nat.lift p)).getD i []) = (x ^ p) ^ i)
    (hcheck : linCheck p n E a r = true) :
    ev φ x (A220949Nat.lift p r) =
      (ev φ x (A220949Nat.lift p a)) ^ p := by
  have hne : a ≠ [] := by intro h; simp [h] at haLen; omega
  have heq : cachedLin p n E a = r := by
    simpa only [linCheck, beq_iff_eq] using hcheck
  have hfast : A220949Packed.fastLin p n a M = r := by
    simpa only [cachedLin, A220949Packed.fastLin, haLen, hE] using heq
  have hlin : A220949Nat.lincomb p a M = r := by
    rw [← A220949Packed.fastLin_eq p n a M (haLen.trans hMLen.symm)
      hne hlens ha hMbound]
    exact hfast
  rw [← hlin, A220949Nat.lift_lincomb,
    ev_lincomb_of_powers φ x (x ^ p) _ _
      (by simpa only [A220949Nat.length_lift, List.length_map] using haLen.trans hMLen.symm)
      hMval,
    ev_frobenius]

lemma orbit_powers (φ : ZMod p →+* S) (x : S) (V : List (List (ZMod p)))
    (hzero : ev φ x (V.getD 0 []) = x)
    (hstep : ∀ i : ℕ, i + 1 < V.length →
      ev φ x (V.getD (i + 1) []) = (ev φ x (V.getD i [])) ^ p) :
    ∀ i : ℕ, i < V.length → ev φ x (V.getD i []) = x ^ p ^ i := by
  intro i
  induction i with
  | zero => intro hi; simpa only [pow_zero, pow_one] using hzero
  | succ i ih =>
    intro hi
    rw [hstep i hi, ih (by omega), ← pow_mul, ← pow_succ]

lemma getD_lift (p i : ℕ) (L : List (List ℕ)) :
    (L.map (A220949Nat.lift p)).getD i [] = A220949Nat.lift p (L.getD i []) := by
  induction L generalizing i with
  | nil => simp only [List.map_nil, List.getD_nil, A220949Nat.lift_nil]
  | cons a L ih =>
    cases i with
    | zero => rfl
    | succ i => simpa only [List.map_cons, List.getD_cons_succ] using ih i

def metaCheck (n p : ℕ) (xp : List ℕ) (powers : List PowRow)
    (M MQ : List (List ℕ)) (E : List ℕ) (V I IQ : List (List ℕ)) : Bool :=
  powBound p xp && decide (M.length = n) && matrixCheck p n M &&
  MQ.all (powBound p) && decide (V.length = n + 1) && matrixCheck p n V &&
  I.all (powBound p) && IQ.all (powBound p) &&
  (M.getD 0 [] == A220949Nat.one n) &&
  (V.getD 0 [] == A220949Nat.xvec n) &&
  (V.getD n [] == A220949Nat.xvec n) &&
  (E == M.map (A220949Packed.encode ((n + 1) * (p * p) + 1))) &&
  decide (powTraceExp 0 powers = p) &&
  (powTraceEnd (A220949Nat.one n) powers == xp)

def inverseStepCheck (n p : ℕ) (V I IQ : List (List ℕ)) (d : ℕ) : Bool :=
  if 0 < d ∧ n % d = 0 then
    mulCheck p (2 * n + 2) (A220949Nat.coeffs n p)
      (A220949Nat.add p (V.getD d [])
        (A220949Nat.scale p (p - 1) (A220949Nat.xvec n)))
      (I.getD d []) (A220949Nat.one n) (IQ.getD d [])
  else true

end A220949Certificate

namespace A220949Certificate
open Polynomial

theorem staged_irreducible {n p : ℕ} [Fact p.Prime] (hn : 2 ≤ n)
    (xp : List ℕ) (powers : List PowRow) (M MQ : List (List ℕ))
    (E : List ℕ) (V I IQ : List (List ℕ))
    (hmeta : metaCheck n p xp powers M MQ E V I IQ = true)
    (hpowers : powTraceCheck p (2 * n + 2) (A220949Nat.coeffs n p)
      (A220949Nat.xvec n) (A220949Nat.one n) powers = true)
    (hm : ∀ i : Fin (n - 1), mulCheck p (2 * n + 2) (A220949Nat.coeffs n p)
      (M.getD i []) xp (M.getD (i + 1) []) (MQ.getD i []) = true)
    (hv : ∀ i : Fin n, linCheck p n E (V.getD i []) (V.getD (i + 1) []) = true)
    (hi : ∀ d : Fin n, inverseStepCheck n p V I IQ d = true)
    (F : Polynomial (ZMod p))
    (hshape : F = ev C X (coeffs n p) + X ^ n)
    (hmonic : F.Monic) (hdeg : F.natDegree = n) : Irreducible F := by
  have hn0 : 0 < n := by omega
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have hp1 : 1 ≤ p := by omega
  have hpos : 0 < F.natDegree := by omega
  letI : Nontrivial (AdjoinRoot F) :=
    AdjoinRoot.nontrivial F ((natDegree_pos_iff_degree_pos.mp hpos).ne')
  letI : CharP (AdjoinRoot F) p := charP_of_injective_ringHom (AdjoinRoot.of F).injective p
  let t := AdjoinRoot.root F
  let φ := AdjoinRoot.of F
  have hpoly (l : List (ZMod p)) : AdjoinRoot.mk F (ev C X l) = ev φ t l := by
    simpa only [φ, t, AdjoinRoot.of, AdjoinRoot.mk_X] using hom_ev (AdjoinRoot.mk F) C X l
  have hf0 : ev φ t (coeffs n p) + t ^ n = 0 := by
    rw [← hpoly]
    change AdjoinRoot.mk F (ev C X (coeffs n p)) + AdjoinRoot.mk F X ^ n = 0
    rw [← map_pow (AdjoinRoot.mk F) X n, ← map_add, ← hshape]
    exact AdjoinRoot.mk_self
  have hflen : (A220949Nat.coeffs n p).length = n := by
    simp only [A220949Nat.coeffs, List.length_map, List.length_range]
  have hf : ev φ t (A220949Nat.lift p (A220949Nat.coeffs n p)) +
      t ^ (A220949Nat.coeffs n p).length = 0 := by
    simpa only [A220949Nat.lift_coeffs, hflen] using hf0
  have hfbound := nat_coeffs_bound n p hp0
  have hx : ev φ t (A220949Nat.lift p (A220949Nat.xvec n)) = t := by
    rw [A220949Nat.lift_xvec, ev_xvec φ t n hn]
  have hxbound := nat_xvec_bound n p hp1
  have hparts : powBound p xp = true ∧ M.length = n ∧ matrixCheck p n M = true ∧
      MQ.all (powBound p) = true ∧ V.length = n + 1 ∧ matrixCheck p n V = true ∧
      I.all (powBound p) = true ∧ IQ.all (powBound p) = true ∧
      M.getD 0 [] = A220949Nat.one n ∧ V.getD 0 [] = A220949Nat.xvec n ∧
      V.getD n [] = A220949Nat.xvec n ∧
      E = M.map (A220949Packed.encode ((n + 1) * (p * p) + 1)) ∧
      powTraceExp 0 powers = p ∧ powTraceEnd (A220949Nat.one n) powers = xp := by
    simpa only [metaCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc] using hmeta
  rcases hparts with ⟨hxpb, hMlen, hMdata, hMQdata, hVlen, hVdata,
    hIdata, hIQdata, hMzero, hVzero, hVend, hE, hexp, hend⟩
  have hMcols := matrixCheck_sound hMdata
  have hVcols := matrixCheck_sound hVdata
  have hMbound : ∀ b ∈ M, ∀ c ∈ b, c ≤ p := fun b hb => (hMcols b hb).2
  have hVbound : ∀ b ∈ V, ∀ c ∈ b, c ≤ p := fun b hb => (hVcols b hb).2
  have hMQbound : ∀ b ∈ MQ, ∀ c ∈ b, c ≤ p :=
    fun b hb => powBound_sound ((List.all_eq_true.mp hMQdata) b hb)
  have hIbound : ∀ b ∈ I, ∀ c ∈ b, c ≤ p :=
    fun b hb => powBound_sound ((List.all_eq_true.mp hIdata) b hb)
  have hIQbound : ∀ b ∈ IQ, ∀ c ∈ b, c ≤ p :=
    fun b hb => powBound_sound ((List.all_eq_true.mp hIQdata) b hb)
  have hxpval : ev φ t (A220949Nat.lift p xp) = t ^ p :=
    powTrace_from_one p (2 * n + 2) n φ t _ _ xp powers hp1 hn0 hf hfbound
      hxbound hx hpowers hexp hend
  have hMval : ∀ i : ℕ, i < (M.map (A220949Nat.lift p)).length →
      ev φ t ((M.map (A220949Nat.lift p)).getD i []) = (t ^ p) ^ i := by
    apply matrix_powers
    · rw [getD_lift, hMzero, A220949Nat.lift_one, ev_one φ t n hn0]
    · intro i hil
      have hil' : i < n - 1 := by simp only [List.length_map, hMlen] at hil; omega
      have hc := cert_mul_sound p (2 * n + 2) φ t (A220949Nat.coeffs n p)
        (M.getD i []) xp (M.getD (i + 1) []) (MQ.getD i []) hp1 hf hfbound
        (getD_bound p M hMbound i) (powBound_sound hxpb)
        (getD_bound p MQ hMQbound i) (hm ⟨i, hil'⟩)
      simpa only [getD_lift, hxpval] using hc.symm
  have hVval : ∀ i : ℕ, i < (V.map (A220949Nat.lift p)).length →
      ev φ t ((V.map (A220949Nat.lift p)).getD i []) = t ^ p ^ i := by
    apply orbit_powers
    · rw [getD_lift, hVzero, hx]
    · intro i hil
      have hil' : i < n := by simp only [List.length_map, hVlen] at hil; omega
      have haLen : (V.getD i []).length = n :=
        (hVcols _ (getD_mem_of_lt V [] i (by omega))).1
      have hc := linCheck_sound φ t E (V.getD i []) (V.getD (i + 1) []) M
        hn0 haLen hMlen (fun b hb => (hMcols b hb).1)
        (getD_bound p V hVbound i) hMbound hE hMval (hv ⟨i, hil'⟩)
      simpa only [getD_lift] using hc
  have hVval' (i : ℕ) (hil : i ≤ n) :
      ev φ t (A220949Nat.lift p (V.getD i [])) = t ^ p ^ i := by
    have h := hVval i (by simpa only [List.length_map, hVlen] using Nat.lt_succ_of_le hil)
    simpa only [getD_lift] using h
  apply irreducible_of_root_frobenius hmonic hpos
  · rw [hdeg]
    change t ^ p ^ n = t
    rw [← hVval' n le_rfl, hVend, hx]
  · intro d hd0 hdlt hdn
    rw [hdeg] at hdlt hdn
    have hdmod : n % d = 0 := Nat.mod_eq_zero_of_dvd hdn
    have hc : mulCheck p (2 * n + 2) (A220949Nat.coeffs n p)
        (A220949Nat.add p (V.getD d [])
          (A220949Nat.scale p (p - 1) (A220949Nat.xvec n)))
        (I.getD d []) (A220949Nat.one n) (IQ.getD d []) = true := by
      simpa only [inverseStepCheck, hd0, hdmod, and_self, ite_true] using hi ⟨d, hdlt⟩
    have hmul := cert_mul_sound p (2 * n + 2) φ t (A220949Nat.coeffs n p)
      (A220949Nat.add p (V.getD d [])
        (A220949Nat.scale p (p - 1) (A220949Nat.xvec n)))
      (I.getD d []) (A220949Nat.one n) (IQ.getD d []) hp1 hf hfbound
      (nat_add_bound p hp0 _ _ (getD_bound p V hVbound d)
        (nat_scale_bound p hp0 _ _))
      (getD_bound p I hIbound d) (getD_bound p IQ hIQbound d) hc
    have hrval : ev φ t (A220949Nat.lift p
        (A220949Nat.add p (V.getD d [])
          (A220949Nat.scale p (p - 1) (A220949Nat.xvec n)))) = t ^ p ^ d - t := by
      rw [nat_difference_value, hx, hVval' d hdlt.le]
    refine ⟨ev C X (A220949Nat.lift p (I.getD d [])), ?_⟩
    rw [hpoly]
    change (t ^ p ^ d - t) * ev φ t (A220949Nat.lift p (I.getD d [])) = 1
    simpa only [hrval, A220949Nat.lift_one, ev_one φ t n hn0] using hmul

end A220949Certificate


namespace A220949Certificate
open Polynomial
open OMA.S_oeis_a220949

lemma coeffs_succ (n p : ℕ) :
    coeffs (n + 1) p = ((2 * (n + 1) + 1 : ℕ) : ZMod p) :: coeffs n p := by
  simp [coeffs, List.range_succ_eq_map, List.map_map, Function.comp_def]

lemma P_succ (n : ℕ) : P (n + 1) = X * P n + C (2 * ((n + 1 : ℕ) : ℤ) + 1) := by
  unfold P
  rw [Finset.sum_range_succ, Finset.mul_sum]
  simp only [Nat.sub_self, pow_zero, mul_one]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ n := by simpa using Finset.mem_range.mp hk
  have he : n + 1 - k = n - k + 1 := by omega
  rw [he, pow_succ]
  ring

lemma map_P_formula (n p : ℕ) :
    (P n).map (Int.castRingHom (ZMod p)) =
      ev C X (coeffs n p) + X ^ n := by
  induction n with
  | zero => simp [P, coeffs, ev]
  | succ n ih =>
    rw [P_succ, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_X, Polynomial.map_C, ih, coeffs_succ]
    simp only [ev, pow_succ]
    simp
    ring

lemma monicDegree_map_P (n p : ℕ) [Fact p.Prime] :
    ((P n).map (Int.castRingHom (ZMod p))).IsMonicOfDegree n := by
  induction n with
  | zero => simp [P]
  | succ n ih =>
    rw [P_succ, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_X, Polynomial.map_C]
    have hm := (isMonicOfDegree_X (ZMod p)).mul ih
    have hm' : (X * (P n).map (Int.castRingHom (ZMod p))).IsMonicOfDegree (n + 1) := by
      simpa only [Nat.add_comm] using hm
    exact hm'.add_right (by rw [natDegree_C]; exact Nat.succ_pos n)

end A220949Certificate

namespace A220949Certificate
open Polynomial
open OMA.S_oeis_a220949

theorem case_one : ∃ p : ℕ, p.Prime ∧ p ≤ 1 ^ 2 + 22 ∧
    Irreducible ((P 1).map (Int.castRingHom (ZMod p))) := by
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  refine ⟨2, by decide, by decide, ?_⟩
  apply irreducible_of_degree_eq_one
  rw [degree_eq_natDegree (monicDegree_map_P 1 2).ne_zero,
    (monicDegree_map_P 1 2).natDegree_eq]
  rfl

end A220949Certificate

namespace A220949Certificate
open Polynomial
open OMA.S_oeis_a220949

theorem staged_case_of_checks (n p : ℕ) (hn : 2 ≤ n) (hp : p.Prime)
    (hbound : p ≤ n ^ 2 + 22)
    (xp : List ℕ) (powers : List PowRow) (M MQ : List (List ℕ))
    (E : List ℕ) (V I IQ : List (List ℕ))
    (hmeta : metaCheck n p xp powers M MQ E V I IQ = true)
    (hpowers : powTraceCheck p (2 * n + 2) (A220949Nat.coeffs n p)
      (A220949Nat.xvec n) (A220949Nat.one n) powers = true)
    (hm : ∀ i : Fin (n - 1), mulCheck p (2 * n + 2) (A220949Nat.coeffs n p)
      (M.getD i []) xp (M.getD (i + 1) []) (MQ.getD i []) = true)
    (hv : ∀ i : Fin n, linCheck p n E (V.getD i []) (V.getD (i + 1) []) = true)
    (hi : ∀ d : Fin n, inverseStepCheck n p V I IQ d = true) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ^ 2 + 22 ∧
      Irreducible ((P n).map (Int.castRingHom (ZMod p))) := by
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  refine ⟨p, hp, hbound, ?_⟩
  exact staged_irreducible hn xp powers M MQ E V I IQ hmeta hpowers hm hv hi _
    (map_P_formula n p) (monicDegree_map_P n p).monic (monicDegree_map_P n p).natDegree_eq

end A220949Certificate

namespace A220949Data
open A220949Nat

abbrev RawPowRow := Bool × List Nat × List Nat × List Nat × List Nat
abbrev RawCaseData := List RawPowRow × List Nat × List (List Nat) × List (List Nat) ×
  List (List Nat) × List Nat × List (List Nat) × List (List Nat)

def encode (B : Nat) : List Nat → Nat
  | [] => 0
  | c :: a => c + B * encode B a

def decode (B : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, v => v % B :: decode B n (v / B)

def mulData (p n : Nat) (f a b : List Nat) : List Nat × List Nat :=
  let ab := trim (prod p a b)
  let qr := divAux p (f ++ [1]) 1 (ab.length + 1) ab
  ((qr.2 ++ zero n).take n, qr.1)

def bitsAux : Nat → Nat → List Bool
  | 0, _ => []
  | fuel + 1, e =>
    if e = 0 then [] else (e % 2 == 1) :: bitsAux fuel (e / 2)

def buildPow (p n : Nat) (f base : List Nat) :
    List Bool → List Nat → List RawPowRow
  | [], _ => []
  | bit :: bits, prev =>
    let sq := mulData p n f prev prev
    let nx := if bit then mulData p n f sq.1 base else (sq.1, [])
    (bit, sq.1, sq.2, nx.1, nx.2) :: buildPow p n f base bits nx.1

def powEnd : List Nat → List RawPowRow → List Nat
  | prev, [] => prev
  | _, r :: rs => powEnd r.2.2.2.1 rs

def buildMatrix (p n : Nat) (f xp : List Nat) :
    Nat → List Nat → List (List Nat) × List (List Nat)
  | 0, _ => ([], [])
  | k + 1, cur =>
    if k = 0 then ([cur], [])
    else
      let qr := mulData p n f cur xp
      let tail := buildMatrix p n f xp k qr.1
      (cur :: tail.1, qr.2 :: tail.2)

def cachedLin (p n : Nat) (E a : List Nat) : List Nat :=
  let B := (n + 1) * p * p + 1
  (decode B n (dot a E)).map (· % p)

def buildOrbit (p n : Nat) (E : List Nat) : Nat → List Nat → List (List Nat)
  | 0, v => [v]
  | k + 1, v => v :: buildOrbit p n E k (cachedLin p n E v)

def buildData (n p : Nat) : RawCaseData :=
  let f := coeffs n p
  let x := xvec n
  let rows := buildPow p n f x ((bitsAux (p+1) p).reverse) (one n)
  let xp := powEnd (one n) rows
  let mat := buildMatrix p n f xp n (one n)
  let M := mat.1
  let E := M.map (encode ((n+1)*p*p+1))
  let V := buildOrbit p n E n x
  let invs := (List.range n).map (fun d =>
    if decide (0 < d) && n % d == 0 then
      let r := add p (V.getD d []) (scale p (p-1) x)
      trim (inverse p f r)
    else [])
  let invQuots := (List.range n).map (fun d =>
    if decide (0 < d) && n % d == 0 then
      let r := add p (V.getD d []) (scale p (p-1) x)
      (mulData p n f r (invs.getD d [])).2
    else [])
  (rows, xp, M, mat.2, V, E, invs, invQuots)

end A220949Data

namespace A220949BlockCheck

def block (limit : Nat) (b : Nat → Bool) (k : Nat) : Bool :=
  (List.range 10).all fun r =>
    if 10 * k + r < limit then b (10 * k + r) else true

theorem sound {limit : Nat} {b : Nat → Bool}
    (h : ∀ k : Fin ((limit + 9) / 10), block limit b k = true) :
    ∀ i : Fin limit, b i = true := by
  intro i
  have hi : i.val < limit := i.isLt
  have hk : i.val / 10 < (limit + 9) / 10 := by omega
  have hr : i.val % 10 < 10 := Nat.mod_lt _ (by decide)
  have hb := h ⟨i.val / 10, hk⟩
  unfold block at hb
  have hv := (List.all_eq_true.mp hb) (i.val % 10) (List.mem_range.mpr hr)
  simpa only [Nat.div_add_mod, if_pos hi] using hv

end A220949BlockCheck

namespace A220949Cases
open A220949Certificate

def primes : List Nat := [2, 2, 3, 2, 5, 3, 71, 23, 11, 2, 5, 2, 13, 23, 47, 47, 269, 2, 7, 19, 53, 101, 7, 53, 113, 11, 23, 2, 43, 347, 53, 283, 191, 17, 41, 2, 239, 677, 3, 281, 37, 641, 613, 41, 17, 269, 181, 137, 383, 41, 127, 2, 71, 739, 71, 353, 59, 2, 83, 2, 53, 89, 719, 113, 97, 2, 311, 191, 293, 83, 521, 647, 353, 151, 3, 673, 401, 3, 1049, 431, 127, 2, 13, 1051, 1063, 11, 449, 691, 181, 3, 5, 199, 911, 277, 37, 3571, 1399, 199, 1277, 2]

def witness (n : Nat) : Nat := primes.getD (n - 1) 2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
noncomputable def chunkData0 : List A220949Data.RawCaseData := eval%
  (List.range 10).map (fun j => A220949Data.buildData (j + 0 + 2) (witness (j + 0 + 2)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
noncomputable def chunkData1 : List A220949Data.RawCaseData := eval%
  (List.range 10).map (fun j => A220949Data.buildData (j + 10 + 2) (witness (j + 10 + 2)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
noncomputable def chunkData2 : List A220949Data.RawCaseData := eval%
  (List.range 10).map (fun j => A220949Data.buildData (j + 20 + 2) (witness (j + 20 + 2)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
noncomputable def chunkData3 : List A220949Data.RawCaseData := eval%
  (List.range 10).map (fun j => A220949Data.buildData (j + 30 + 2) (witness (j + 30 + 2)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
noncomputable def chunkData4 : List A220949Data.RawCaseData := eval%
  (List.range 10).map (fun j => A220949Data.buildData (j + 40 + 2) (witness (j + 40 + 2)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
noncomputable def chunkData5 : List A220949Data.RawCaseData := eval%
  (List.range 10).map (fun j => A220949Data.buildData (j + 50 + 2) (witness (j + 50 + 2)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
noncomputable def chunkData6 : List A220949Data.RawCaseData := eval%
  (List.range 10).map (fun j => A220949Data.buildData (j + 60 + 2) (witness (j + 60 + 2)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
noncomputable def chunkData7 : List A220949Data.RawCaseData := eval%
  (List.range 10).map (fun j => A220949Data.buildData (j + 70 + 2) (witness (j + 70 + 2)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
noncomputable def chunkData8 : List A220949Data.RawCaseData := eval%
  (List.range 10).map (fun j => A220949Data.buildData (j + 80 + 2) (witness (j + 80 + 2)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
noncomputable def chunkData9 : List A220949Data.RawCaseData := eval%
  (List.range 9).map (fun j => A220949Data.buildData (j + 90 + 2) (witness (j + 90 + 2)))

noncomputable def allData : List A220949Data.RawCaseData :=
  chunkData0 ++ chunkData1 ++ chunkData2 ++ chunkData3 ++ chunkData4 ++ chunkData5 ++ chunkData6 ++ chunkData7 ++ chunkData8 ++ chunkData9

noncomputable def data (n : Nat) : A220949Data.RawCaseData :=
  let k := n - 2
  let chunk := match k / 10 with
    | 0 => chunkData0
    | 1 => chunkData1
    | 2 => chunkData2
    | 3 => chunkData3
    | 4 => chunkData4
    | 5 => chunkData5
    | 6 => chunkData6
    | 7 => chunkData7
    | 8 => chunkData8
    | _ => chunkData9
  chunk.getD (k % 10) default

noncomputable def powers (n : Nat) : List PowRow := (data n).1.map
  (fun r => ⟨r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2⟩)
noncomputable def xp (n : Nat) : List Nat := (data n).2.1
noncomputable def M (n : Nat) : List (List Nat) := (data n).2.2.1
noncomputable def MQ (n : Nat) : List (List Nat) := (data n).2.2.2.1
noncomputable def V (n : Nat) : List (List Nat) := (data n).2.2.2.2.1
noncomputable def E (n : Nat) : List Nat := (data n).2.2.2.2.2.1
noncomputable def I (n : Nat) : List (List Nat) := (data n).2.2.2.2.2.2.1
noncomputable def IQ (n : Nat) : List (List Nat) := (data n).2.2.2.2.2.2.2

def metaGoal (n : Nat) : Prop :=
  metaCheck n (witness n) (xp n) (powers n) (M n) (MQ n) (E n) (V n) (I n) (IQ n) = true

def powersGoal (n : Nat) : Prop :=
  powTraceCheck (witness n) (2 * n + 2) (A220949Nat.coeffs n (witness n))
      (A220949Nat.xvec n) (A220949Nat.one n) (powers n) = true

def matrixGoal (n : Nat) : Prop :=
  ∀ i : Fin (n - 1), mulCheck (witness n) (2 * n + 2) (A220949Nat.coeffs n (witness n))
      ((M n).getD i []) (xp n) ((M n).getD (i + 1) []) ((MQ n).getD i []) = true

def orbitGoal (n : Nat) : Prop :=
  ∀ i : Fin n, linCheck (witness n) n (E n)
      ((V n).getD i []) ((V n).getD (i + 1) []) = true

def inverseGoal (n : Nat) : Prop :=
  ∀ d : Fin n, inverseStepCheck n (witness n) (V n) (I n) (IQ n) d = true

noncomputable def matrixBlock (n k : Nat) : Bool :=
  A220949BlockCheck.block (n - 1) (fun i =>
    mulCheck (witness n) (2 * n + 2) (A220949Nat.coeffs n (witness n))
      ((M n).getD i []) (xp n) ((M n).getD (i + 1) []) ((MQ n).getD i [])) k

noncomputable def orbitBlock (n k : Nat) : Bool :=
  A220949BlockCheck.block n (fun i =>
    linCheck (witness n) n (E n) ((V n).getD i []) ((V n).getD (i + 1) [])) k

noncomputable def inverseBlock (n k : Nat) : Bool :=
  A220949BlockCheck.block n (fun d =>
    inverseStepCheck n (witness n) (V n) (I n) (IQ n) d) k

theorem matrixBlock_sound (n : Nat)
    (h : ∀ k : Fin ((n - 1 + 9) / 10), matrixBlock n k = true) : matrixGoal n := by
  intro i
  exact A220949BlockCheck.sound (limit := n - 1)
    (b := fun j => mulCheck (witness n) (2 * n + 2) (A220949Nat.coeffs n (witness n))
      ((M n).getD j []) (xp n) ((M n).getD (j + 1) []) ((MQ n).getD j [])) h i

theorem orbitBlock_sound (n : Nat)
    (h : ∀ k : Fin ((n + 9) / 10), orbitBlock n k = true) : orbitGoal n := by
  intro i
  exact A220949BlockCheck.sound (limit := n)
    (b := fun j => linCheck (witness n) n (E n)
      ((V n).getD j []) ((V n).getD (j + 1) [])) h i

theorem inverseBlock_sound (n : Nat)
    (h : ∀ k : Fin ((n + 9) / 10), inverseBlock n k = true) : inverseGoal n := by
  intro d
  exact A220949BlockCheck.sound (limit := n)
    (b := fun j => inverseStepCheck n (witness n) (V n) (I n) (IQ n) j) h d

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
noncomputable def hmeta0 : ∀ j : Fin 10,
    metaGoal (j.val + 0 + 2) := by
  intro j
  dsimp only [metaGoal]
  fin_cases j <;> (norm_num only [witness, primes, List.getD_cons_succ, List.getD_cons_zero] <;> decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
noncomputable def hpowers0 : ∀ j : Fin 10,
    powersGoal (j.val + 0 + 2) := by
  intro j
  dsimp only [powersGoal]
  fin_cases j <;> (norm_num only [witness, primes, List.getD_cons_succ, List.getD_cons_zero] <;> decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
noncomputable def hm0 : ∀ j : Fin 10,
    matrixGoal (j.val + 0 + 2) := by
  intro j
  apply matrixBlock_sound (j.val + 0 + 2)
  dsimp only [matrixBlock]
  fin_cases j <;> (norm_num only [witness, primes, List.getD_cons_succ, List.getD_cons_zero] <;> (intro k; fin_cases k <;> decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
noncomputable def hv0 : ∀ j : Fin 10,
    orbitGoal (j.val + 0 + 2) := by
  intro j
  apply orbitBlock_sound (j.val + 0 + 2)
  dsimp only [orbitBlock]
  fin_cases j <;> (norm_num only [witness, primes, List.getD_cons_succ, List.getD_cons_zero] <;> (intro k; fin_cases k <;> decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
noncomputable def hi0 : ∀ j : Fin 10,
    inverseGoal (j.val + 0 + 2) := by
  intro j
  apply inverseBlock_sound (j.val + 0 + 2)
  dsimp only [inverseBlock]
  fin_cases j <;> (norm_num only [witness, primes, List.getD_cons_succ, List.getD_cons_zero] <;> (intro k; fin_cases k <;> decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
noncomputable def hmeta1 : ∀ j : Fin 10,
    metaGoal (j.val + 10 + 2) := by
  intro j
  dsimp only [metaGoal]
  fin_cases j <;> (norm_num only [witness, primes, List.getD_cons_succ, List.getD_cons_zero] <;> decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
noncomputable def hpowers1 : ∀ j : Fin 10,
    powersGoal (j.val + 10 + 2) := by
  intro j
  dsimp only [powersGoal]
  fin_cases j <;> (norm_num only [witness, primes, List.getD_cons_succ, List.getD_cons_zero] <;> decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
noncomputable def hm1 : ∀ j : Fin 10,
    matrixGoal (j.val + 10 + 2) := by
  intro j
  apply matrixBlock_sound (j.val + 10 + 2)
  dsimp only [matrixBlock]
  fin_cases j <;> (norm_num only [witness, primes, List.getD_cons_succ, List.getD_cons_zero] <;> (intro k; fin_cases k <;> decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
noncomputable def hv1 : ∀ j : Fin 10,
    orbitGoal (j.val + 10 + 2) := by
  intro j
  apply orbitBlock_sound (j.val + 10 + 2)
  dsimp only [orbitBlock]
  fin_cases j <;> (norm_num only [witness, primes, List.getD_cons_succ, List.getD_cons_zero] <;> (intro k; fin_cases k <;> decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
noncomputable def hi1 : ∀ j : Fin 10,
    inverseGoal (j.val + 10 + 2) := by
  intro j
  apply inverseBlock_sound (j.val + 10 + 2)
  dsimp only [inverseBlock]
  fin_cases j <;> (norm_num only [witness, primes, List.getD_cons_succ, List.getD_cons_zero] <;> (intro k; fin_cases k <;> decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
noncomputable def hmeta2 : ∀ j : Fin 10,
    metaGoal (j.val + 20 + 2) := by
  intro j
  dsimp only [metaGoal]
  fin_cases j <;> (norm_num only [witness, primes, List.getD_cons_succ, List.getD_cons_zero] <;> decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
noncomputable def hpowers2 : ∀ j : Fin 10,
    powersGoal (j.val + 20 + 2) := by
  intro j
  dsimp only [powersGoal]
  fin_cases j <;> (norm_num only [witness, primes, List.getD_cons_succ, List.getD_cons_zero] <;> decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
noncomputable def hm2 : ∀ j : Fin 10,
    matrixGoal (j.val + 20 + 2) := by
  intro j
  apply matrixBlock_sound (j.val + 20 + 2)
  dsimp only [matrixBlock]
  fin_cases j <;> (norm_num only [witness, primes, List.getD_cons_succ, List.getD_cons_zero] <;> (intro k; fin_cases k <;> decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
noncomputable def hv2 : ∀ j : Fin 10,
    orbitGoal (j.val + 20 + 2) := by
  intro j
  apply orbitBlock_sound (j.val + 20 + 2)
  dsimp only [orbitBlock]
  fin_cases j <;> (norm_num only [witness, primes, List.getD_cons_succ, List.getD_cons_zero] <;> (intro k; fin_cases k <;> decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
noncomputable def hi2 : ∀ j : Fin 10,
    inverseGoal (j.val + 20 + 2) := by
  intro j
  apply inverseBlock_sound (j.val + 20 + 2)
  dsimp only [inverseBlock]
  fin_cases j <;> (norm_num only [witness, primes, List.getD_cons_succ, List.getD_cons_zero] <;> (intro k; fin_cases k <;> decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
noncomputable def hmeta3 : ∀ j : Fin 10,
    metaGoal (j.val + 30 + 2) := by
  intro j
  dsimp only [metaGoal]
  fin_cases j <;> (norm_num only [witness, primes, List.getD_cons_succ, List.getD_cons_zero] <;> decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
noncomputable def hpowers3 : ∀ j : Fin 10,
    powersGoal (j.val + 30 + 2) := by
  intro j
  dsimp only [powersGoal]
  fin_cases j <;> (norm_num only [witness, primes, List.getD_cons_succ, List.getD_cons_zero] <;> decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
noncomputable def hm3 : ∀ j : Fin 10,
    matrixGoal (j.val + 30 + 2) := by
  intro j
  apply matrixBlock_sound (j.val + 30 + 2)
  dsimp only [matrixBlock]
  fin_cases j <;> (norm_num only [witness, primes, List.getD_cons_succ, List.getD_cons_zero] <;> (intro k; fin_cases k <;> decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
noncomputable def hv3 : ∀ j : Fin 10,
    orbitGoal (j.val + 30 + 2) := by
  intro j
  apply orbitBlock_sound (j.val + 30 + 2)
  dsimp only [orbitBlock]
  fin_cases j <;> (norm_num only [witness, primes, List.getD_cons_succ, List.getD_cons_zero] <;> (intro k; fin_cases k <;> decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
noncomputable def hi3 : ∀ j : Fin 10,
    inverseGoal (j.val + 30 + 2) := by
  intro j
  apply inverseBlock_sound (j.val + 30 + 2)
  dsimp only [inverseBlock]
  fin_cases j <;> (norm_num only [witness, primes, List.getD_cons_succ, List.getD_cons_zero] <;> (intro k; fin_cases k <;> decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
noncomputable def hmeta4 : ∀ j : Fin 10,
    metaGoal (j.val + 40 + 2) := by
  intro j
  dsimp only [metaGoal]
  fin_cases j <;> (norm_num only [witness, primes, List.getD_cons_succ, List.getD_cons_zero] <;> decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
noncomputable def hpowers4 : ∀ j : Fin 10,
    powersGoal (j.val + 40 + 2) := by
  intro j
  dsimp only [powersGoal]
  fin_cases j <;> (norm_num only [witness, primes, List.getD_cons_succ, List.getD_cons_zero] <;> decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
noncomputable def hm4 : ∀ j : Fin 10,
    matrixGoal (j.val + 40 + 2) := by
  intro j
  apply matrixBlock_sound (j.val + 40 + 2)
  dsimp only [matrixBlock]
  fin_cases j <;> (norm_num only [witness, primes, List.getD_cons_succ, List.getD_cons_zero] <;> (intro k; fin_cases k <;> decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
noncomputable def hv4 : ∀ j : Fin 10,
    orbitGoal (j.val + 40 + 2) := by
  intro j
  apply orbitBlock_sound (j.val + 40 + 2)
  dsimp only [orbitBlock]
  fin_cases j <;> (norm_num only [witness, primes, List.getD_cons_succ, List.getD_cons_zero] <;> (intro k; fin_cases k <;> decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
noncomputable def hi4 : ∀ j : Fin 10,
    inverseGoal (j.val + 40 + 2) := by
  intro j
  apply inverseBlock_sound (j.val + 40 + 2)
  dsimp only [inverseBlock]
  fin_cases j <;> (norm_num only [witness, primes, List.getD_cons_succ, List.getD_cons_zero] <;> (intro k; fin_cases k <;> decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
noncomputable def hmeta5 : ∀ j : Fin 10,
    metaGoal (j.val + 50 + 2) := by
  intro j
  dsimp only [metaGoal]
  fin_cases j <;> (norm_num only [witness, primes, List.getD_cons_succ, List.getD_cons_zero] <;> decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
noncomputable def hpowers5 : ∀ j : Fin 10,
    powersGoal (j.val + 50 + 2) := by
  intro j
  dsimp only [powersGoal]
  fin_cases j <;> (norm_num only [witness, primes, List.getD_cons_succ, List.getD_cons_zero] <;> decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
noncomputable def hm5 : ∀ j : Fin 10,
    matrixGoal (j.val + 50 + 2) := by
  intro j
  apply matrixBlock_sound (j.val + 50 + 2)
  dsimp only [matrixBlock]
  fin_cases j <;> (norm_num only [witness, primes, List.getD_cons_succ, List.getD_cons_zero] <;> (intro k; fin_cases k <;> decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
noncomputable def hv5 : ∀ j : Fin 10,
    orbitGoal (j.val + 50 + 2) := by
  intro j
  apply orbitBlock_sound (j.val + 50 + 2)
  dsimp only [orbitBlock]
  fin_cases j <;> (norm_num only [witness, primes, List.getD_cons_succ, List.getD_cons_zero] <;> (intro k; fin_cases k <;> decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
noncomputable def hi5 : ∀ j : Fin 10,
    inverseGoal (j.val + 50 + 2) := by
  intro j
  apply inverseBlock_sound (j.val + 50 + 2)
  dsimp only [inverseBlock]
  fin_cases j <;> (norm_num only [witness, primes, List.getD_cons_succ, List.getD_cons_zero] <;> (intro k; fin_cases k <;> decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
noncomputable def hmeta6 : ∀ j : Fin 10,
    metaGoal (j.val + 60 + 2) := by
  intro j
  dsimp only [metaGoal]
  fin_cases j <;> (norm_num only [witness, primes, List.getD_cons_succ, List.getD_cons_zero] <;> decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
noncomputable def hpowers6 : ∀ j : Fin 10,
    powersGoal (j.val + 60 + 2) := by
  intro j
  dsimp only [powersGoal]
  fin_cases j <;> (norm_num only [witness, primes, List.getD_cons_succ, List.getD_cons_zero] <;> decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
noncomputable def hm6 : ∀ j : Fin 10,
    matrixGoal (j.val + 60 + 2) := by
  intro j
  apply matrixBlock_sound (j.val + 60 + 2)
  dsimp only [matrixBlock]
  fin_cases j <;> (norm_num only [witness, primes, List.getD_cons_succ, List.getD_cons_zero] <;> (intro k; fin_cases k <;> decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
noncomputable def hv6 : ∀ j : Fin 10,
    orbitGoal (j.val + 60 + 2) := by
  intro j
  apply orbitBlock_sound (j.val + 60 + 2)
  dsimp only [orbitBlock]
  fin_cases j <;> (norm_num only [witness, primes, List.getD_cons_succ, List.getD_cons_zero] <;> (intro k; fin_cases k <;> decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
noncomputable def hi6 : ∀ j : Fin 10,
    inverseGoal (j.val + 60 + 2) := by
  intro j
  apply inverseBlock_sound (j.val + 60 + 2)
  dsimp only [inverseBlock]
  fin_cases j <;> (norm_num only [witness, primes, List.getD_cons_succ, List.getD_cons_zero] <;> (intro k; fin_cases k <;> decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
noncomputable def hmeta7 : ∀ j : Fin 10,
    metaGoal (j.val + 70 + 2) := by
  intro j
  dsimp only [metaGoal]
  fin_cases j <;> (norm_num only [witness, primes, List.getD_cons_succ, List.getD_cons_zero] <;> decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
noncomputable def hpowers7 : ∀ j : Fin 10,
    powersGoal (j.val + 70 + 2) := by
  intro j
  dsimp only [powersGoal]
  fin_cases j <;> (norm_num only [witness, primes, List.getD_cons_succ, List.getD_cons_zero] <;> decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
noncomputable def hm7 : ∀ j : Fin 10,
    matrixGoal (j.val + 70 + 2) := by
  intro j
  apply matrixBlock_sound (j.val + 70 + 2)
  dsimp only [matrixBlock]
  fin_cases j <;> (norm_num only [witness, primes, List.getD_cons_succ, List.getD_cons_zero] <;> (intro k; fin_cases k <;> decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
noncomputable def hv7 : ∀ j : Fin 10,
    orbitGoal (j.val + 70 + 2) := by
  intro j
  apply orbitBlock_sound (j.val + 70 + 2)
  dsimp only [orbitBlock]
  fin_cases j <;> (norm_num only [witness, primes, List.getD_cons_succ, List.getD_cons_zero] <;> (intro k; fin_cases k <;> decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
noncomputable def hi7 : ∀ j : Fin 10,
    inverseGoal (j.val + 70 + 2) := by
  intro j
  apply inverseBlock_sound (j.val + 70 + 2)
  dsimp only [inverseBlock]
  fin_cases j <;> (norm_num only [witness, primes, List.getD_cons_succ, List.getD_cons_zero] <;> (intro k; fin_cases k <;> decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
noncomputable def hmeta8 : ∀ j : Fin 10,
    metaGoal (j.val + 80 + 2) := by
  intro j
  dsimp only [metaGoal]
  fin_cases j <;> (norm_num only [witness, primes, List.getD_cons_succ, List.getD_cons_zero] <;> decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
noncomputable def hpowers8 : ∀ j : Fin 10,
    powersGoal (j.val + 80 + 2) := by
  intro j
  dsimp only [powersGoal]
  fin_cases j <;> (norm_num only [witness, primes, List.getD_cons_succ, List.getD_cons_zero] <;> decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
noncomputable def hm8 : ∀ j : Fin 10,
    matrixGoal (j.val + 80 + 2) := by
  intro j
  apply matrixBlock_sound (j.val + 80 + 2)
  dsimp only [matrixBlock]
  fin_cases j <;> (norm_num only [witness, primes, List.getD_cons_succ, List.getD_cons_zero] <;> (intro k; fin_cases k <;> decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
noncomputable def hv8 : ∀ j : Fin 10,
    orbitGoal (j.val + 80 + 2) := by
  intro j
  apply orbitBlock_sound (j.val + 80 + 2)
  dsimp only [orbitBlock]
  fin_cases j <;> (norm_num only [witness, primes, List.getD_cons_succ, List.getD_cons_zero] <;> (intro k; fin_cases k <;> decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
noncomputable def hi8 : ∀ j : Fin 10,
    inverseGoal (j.val + 80 + 2) := by
  intro j
  apply inverseBlock_sound (j.val + 80 + 2)
  dsimp only [inverseBlock]
  fin_cases j <;> (norm_num only [witness, primes, List.getD_cons_succ, List.getD_cons_zero] <;> (intro k; fin_cases k <;> decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
noncomputable def hmeta9 : ∀ j : Fin 9,
    metaGoal (j.val + 90 + 2) := by
  intro j
  dsimp only [metaGoal]
  fin_cases j <;> (norm_num only [witness, primes, List.getD_cons_succ, List.getD_cons_zero] <;> decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
noncomputable def hpowers9 : ∀ j : Fin 9,
    powersGoal (j.val + 90 + 2) := by
  intro j
  dsimp only [powersGoal]
  fin_cases j <;> (norm_num only [witness, primes, List.getD_cons_succ, List.getD_cons_zero] <;> decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
noncomputable def hm9 : ∀ j : Fin 9,
    matrixGoal (j.val + 90 + 2) := by
  intro j
  apply matrixBlock_sound (j.val + 90 + 2)
  dsimp only [matrixBlock]
  fin_cases j <;> (norm_num only [witness, primes, List.getD_cons_succ, List.getD_cons_zero] <;> (intro k; fin_cases k <;> decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
noncomputable def hv9 : ∀ j : Fin 9,
    orbitGoal (j.val + 90 + 2) := by
  intro j
  apply orbitBlock_sound (j.val + 90 + 2)
  dsimp only [orbitBlock]
  fin_cases j <;> (norm_num only [witness, primes, List.getD_cons_succ, List.getD_cons_zero] <;> (intro k; fin_cases k <;> decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
noncomputable def hi9 : ∀ j : Fin 9,
    inverseGoal (j.val + 90 + 2) := by
  intro j
  apply inverseBlock_sound (j.val + 90 + 2)
  dsimp only [inverseBlock]
  fin_cases j <;> (norm_num only [witness, primes, List.getD_cons_succ, List.getD_cons_zero] <;> (intro k; fin_cases k <;> decide +kernel))

end A220949Cases

namespace A220949Cases
open A220949Certificate

theorem combine (Q : ℕ → Prop)
    (h0 : ∀ j : Fin 10, Q (j.val + 0 + 2))
    (h1 : ∀ j : Fin 10, Q (j.val + 10 + 2))
    (h2 : ∀ j : Fin 10, Q (j.val + 20 + 2))
    (h3 : ∀ j : Fin 10, Q (j.val + 30 + 2))
    (h4 : ∀ j : Fin 10, Q (j.val + 40 + 2))
    (h5 : ∀ j : Fin 10, Q (j.val + 50 + 2))
    (h6 : ∀ j : Fin 10, Q (j.val + 60 + 2))
    (h7 : ∀ j : Fin 10, Q (j.val + 70 + 2))
    (h8 : ∀ j : Fin 10, Q (j.val + 80 + 2))
    (h9 : ∀ j : Fin 9, Q (j.val + 90 + 2))
    : ∀ j : Fin 99, Q (j.val + 2) := by
  intro j
  have hj : j.val < 99 := j.isLt
  by_cases hk0 : j.val < 10
  · have he : j.val - 0 + 0 = j.val := by omega
    simpa only [he] using (h0 ⟨j.val - 0, by omega⟩)
  by_cases hk1 : j.val < 20
  · have he : j.val - 10 + 10 = j.val := by omega
    simpa only [he] using (h1 ⟨j.val - 10, by omega⟩)
  by_cases hk2 : j.val < 30
  · have he : j.val - 20 + 20 = j.val := by omega
    simpa only [he] using (h2 ⟨j.val - 20, by omega⟩)
  by_cases hk3 : j.val < 40
  · have he : j.val - 30 + 30 = j.val := by omega
    simpa only [he] using (h3 ⟨j.val - 30, by omega⟩)
  by_cases hk4 : j.val < 50
  · have he : j.val - 40 + 40 = j.val := by omega
    simpa only [he] using (h4 ⟨j.val - 40, by omega⟩)
  by_cases hk5 : j.val < 60
  · have he : j.val - 50 + 50 = j.val := by omega
    simpa only [he] using (h5 ⟨j.val - 50, by omega⟩)
  by_cases hk6 : j.val < 70
  · have he : j.val - 60 + 60 = j.val := by omega
    simpa only [he] using (h6 ⟨j.val - 60, by omega⟩)
  by_cases hk7 : j.val < 80
  · have he : j.val - 70 + 70 = j.val := by omega
    simpa only [he] using (h7 ⟨j.val - 70, by omega⟩)
  by_cases hk8 : j.val < 90
  · have he : j.val - 80 + 80 = j.val := by omega
    simpa only [he] using (h8 ⟨j.val - 80, by omega⟩)
  have he : j.val - 90 + 90 = j.val := by omega
  simpa only [he] using (h9 ⟨j.val - 90, by omega⟩)

theorem hmeta : ∀ j : Fin 99,
    let n := j.val + 2
    metaCheck n (witness n) (xp n) (powers n) (M n) (MQ n) (E n) (V n) (I n) (IQ n) = true := by
  exact combine metaGoal hmeta0 hmeta1 hmeta2 hmeta3 hmeta4 hmeta5 hmeta6 hmeta7 hmeta8 hmeta9

theorem hpowers : ∀ j : Fin 99,
    let n := j.val + 2
    powTraceCheck (witness n) (2 * n + 2) (A220949Nat.coeffs n (witness n))
      (A220949Nat.xvec n) (A220949Nat.one n) (powers n) = true := by
  exact combine powersGoal hpowers0 hpowers1 hpowers2 hpowers3 hpowers4 hpowers5 hpowers6 hpowers7 hpowers8 hpowers9

theorem hm : ∀ j : Fin 99,
    let n := j.val + 2
    ∀ i : Fin (n - 1), mulCheck (witness n) (2 * n + 2) (A220949Nat.coeffs n (witness n))
      ((M n).getD i []) (xp n) ((M n).getD (i + 1) []) ((MQ n).getD i []) = true := by
  exact combine matrixGoal hm0 hm1 hm2 hm3 hm4 hm5 hm6 hm7 hm8 hm9

theorem hv : ∀ j : Fin 99,
    let n := j.val + 2
    ∀ i : Fin n, linCheck (witness n) n (E n)
      ((V n).getD i []) ((V n).getD (i + 1) []) = true := by
  exact combine orbitGoal hv0 hv1 hv2 hv3 hv4 hv5 hv6 hv7 hv8 hv9

theorem hi : ∀ j : Fin 99,
    let n := j.val + 2
    ∀ d : Fin n, inverseStepCheck n (witness n) (V n) (I n) (IQ n) d = true := by
  exact combine inverseGoal hi0 hi1 hi2 hi3 hi4 hi5 hi6 hi7 hi8 hi9

end A220949Cases


namespace A220949Cases
open A220949Certificate
open OMA.S_oeis_a220949

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
theorem witness_bounds : ∀ j : Fin 99,
    (witness (j.val + 2)).Prime ∧ witness (j.val + 2) ≤ (j.val + 2) ^ 2 + 22 := by
  intro j
  fin_cases j <;> decide +kernel

theorem all_cases (j : Fin 99) :
    ∃ p : ℕ, p.Prime ∧ p ≤ (j.val + 2) ^ 2 + 22 ∧
      Irreducible ((P (j.val + 2)).map (Int.castRingHom (ZMod p))) := by
  exact staged_case_of_checks (j.val + 2) (witness (j.val + 2)) (by omega)
    (witness_bounds j).1 (witness_bounds j).2
    (xp (j.val + 2)) (powers (j.val + 2)) (M (j.val + 2)) (MQ (j.val + 2))
    (E (j.val + 2)) (V (j.val + 2)) (I (j.val + 2)) (IQ (j.val + 2))
    (hmeta j) (hpowers j) (hm j) (hv j) (hi j)

end A220949Cases

theorem OMA.solution : OMA.R_oeis_a220949_R1.H1 := by
  intro n hn hn100
  by_cases h : n = 1
  · subst n
    exact A220949Certificate.case_one
  · have hn2 : 2 ≤ n := by omega
    have hj : n - 2 < 99 := by omega
    simpa only [Nat.sub_add_cancel hn2] using A220949Cases.all_cases ⟨n - 2, hj⟩
