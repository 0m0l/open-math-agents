import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R1
import Mathlib

/-!
# A permutation from certified modular powers

The header gives a base and the prime factors, with multiplicity, of a
candidate order n. The modulus is n + 1. The power tests certify full
order without searching for a generator or factoring an input integer.
On exponents below n, subtracting one from the power residue puts the
answer back in the same interval. Every other exponent stays fixed.

The first input is a padded discrete logarithm lower bound on certified
instances. The second is a forward computation task, including primality
tests on the supplied factors. The proof handles all headers, including
invalid ones, and payloads with leading zeroes.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R1_H1_R1

open ComplexityTheory

private lemma full_order (g : ℕ) (qs : List ℕ) (n : ℕ) (hn : qs.prod = n)
    (hn1 : 1 < n) (hp : g ^ n % (n+1) = 1)
    (ht : ∀ q ∈ qs, Nat.Prime q ∧ g ^ (n/q) % (n+1) ≠ 1) :
    orderOf (g : ZMod (n+1)) = n := by
  let a : ZMod (n+1) := g
  have ha : a ^ n = 1 := by
    dsimp [a]
    rw [← Nat.cast_pow, ← Nat.cast_one (R := ZMod (n+1)), ZMod.natCast_eq_natCast_iff]
    exact hp.trans (Nat.mod_eq_of_lt (by omega : 1 < n+1)).symm
  obtain ⟨k, hk⟩ := orderOf_dvd_of_pow_eq_one ha
  by_cases hk1 : k = 1
  · simpa [hk1, a] using hk.symm
  obtain ⟨r, hr, hrk⟩ := Nat.exists_prime_and_dvd hk1
  have hrn : r ∣ qs.prod := hn.symm ▸ hk.symm ▸ dvd_mul_of_dvd_right hrk (orderOf a)
  obtain ⟨q,hq,hd⟩ := (Nat.prime_iff.mp hr).dvd_prod_iff.mp hrn
  have he : r = q := (Nat.prime_dvd_prime_iff_eq hr (ht q hq).1).mp hd
  subst q
  have heq : n / r = orderOf a * (k / r) := by
    conv => lhs; rw [hk]
    exact Nat.mul_div_assoc _ hrk
  have hone : a ^ (n / r) = 1 := by rw [heq, pow_mul, pow_orderOf_eq_one, one_pow]
  apply False.elim
  apply (ht r hq).2
  dsimp [a] at hone
  rw [← Nat.cast_pow, ← Nat.cast_one (R := ZMod (n+1)), ZMod.natCast_eq_natCast_iff] at hone
  exact Eq.trans (show g ^ (n/r) % (n+1) = 1 % (n+1) from hone) (Nat.mod_eq_of_lt (by omega : 1 < n+1))

private lemma residue_pos (g n i : ℕ)
    (hp : g ^ n % (n+1) = 1) (hi : i < n) :
    0 < g ^ i % (n+1) := by
  by_contra! h
  have hd : n+1 ∣ g ^ i := Nat.dvd_of_mod_eq_zero (by omega)
  have hz := Nat.mod_eq_zero_of_dvd (hd.trans (pow_dvd_pow g hi.le))
  omega

private lemma permutes (g n : ℕ) (hn : 1 < n)
    (hp : g ^ n % (n+1) = 1) (ho : orderOf (g : ZMod (n+1)) = n) :
    Function.Injective (fun i : ℕ => if i < n then g ^ i % (n+1) - 1 else i) := by
  intro i j h
  have hi := Nat.mod_lt (g ^ i) (by omega : 0 < n+1)
  have hj := Nat.mod_lt (g ^ j) (by omega : 0 < n+1)
  dsimp only at h
  split_ifs at h with h₁ h₂ h₃
  · have pi := residue_pos g n i hp h₁
    have pj := residue_pos g n j hp h₂
    apply pow_injOn_Iio_orderOf (x := (g : ZMod (n+1)))
    · simpa [ho] using h₁
    · simpa [ho] using h₂
    · dsimp only
      rw [← Nat.cast_pow, ← Nat.cast_pow, ZMod.natCast_eq_natCast_iff]
      show g ^ i % (n+1) = g ^ j % (n+1)
      omega
  all_goals omega

private lemma decode_bits (m i : ℕ) (hi : i < 2 ^ m) :
    (List.ofFn (fun j : Fin m => i.testBit j.val)).foldr
      (fun (b : Bool) (x : ℕ) => b.toNat + 2*x) 0 = i := by
  induction m generalizing i with
  | zero => simp at hi; simp [hi]
  | succ m ih =>
    rw [pow_succ] at hi
    rw [List.ofFn_succ, List.foldr_cons]
    simp only [Fin.val_zero, Fin.val_succ, Nat.testBit_succ, Nat.testBit_zero]
    rw [ih (i / 2) (by omega)]
    by_cases h : i % 2 = 1 <;> simp [h] <;> omega

private lemma decode_inj (x y : List Bool) (hl : x.length = y.length)
    (he : x.foldr (fun b (v : ℕ) => b.toNat + 2*v) 0 =
      y.foldr (fun b (v : ℕ) => b.toNat + 2*v) 0) : x = y := by
  induction x generalizing y with
  | nil => simpa using hl.symm
  | cons a x ih =>
    cases y with
    | nil => simp at hl
    | cons b y =>
      simp only [List.length_cons, Nat.succ.injEq] at hl
      cases a <;> cases b <;> simp only [List.foldr_cons, Bool.toNat_true, Bool.toNat_false] at he
      all_goals first | omega | exact congrArg _ (ih y hl (by omega))

private lemma halves (s : List Bool) :
    ∃ w x : List Bool, s = w ++ x ∧ (w.length + x.length) / 2 = w.length := by
  refine ⟨s.take (s.length / 2), s.drop (s.length / 2), (List.take_append_drop _ _).symm, ?_⟩
  simp only [List.length_take, List.length_drop]
  omega

private lemma assemble (f : List Bool → List Bool) (T : List Bool → ℕ → ℕ)
    (hinj : ∀ w, Function.Injective (T w))
    (spec : ∀ w x : List Bool, (w.length + x.length) / 2 = w.length →
      ∃ y : List Bool, f (w ++ x) = w ++ y ∧ y.length = x.length ∧
        y.foldr (fun b (v : ℕ) => b.toNat + 2*v) 0 =
          T w (x.foldr (fun b (v : ℕ) => b.toNat + 2*v) 0)) :
    Function.Injective f ∧ ∀ s, (f s).length = s.length := by
  constructor
  · intro s t he
    obtain ⟨w,x,rfl,hx⟩ := halves s
    obtain ⟨v,z,rfl,hz⟩ := halves t
    obtain ⟨y,fy,ly,ty⟩ := spec w x hx
    obtain ⟨u,fu,lu,tu⟩ := spec v z hz
    rw [fy,fu] at he
    have hl := congrArg List.length he
    simp only [List.length_append] at hl
    have hw : w.length = v.length := by omega
    have hv : w = v := by
      have eq := congrArg (List.take w.length) he
      rw [List.take_left, hw, List.take_left] at eq
      exact eq
    subst v
    have hy : y = u := List.append_cancel_left he
    subst u
    have heq := hinj w (ty.symm.trans tu)
    rw [decode_inj x z (by omega) heq]
  · intro s
    obtain ⟨w,x,rfl,hx⟩ := halves s
    obtain ⟨y,fy,ly,_⟩ := spec w x hx
    simp [fy,ly]

/-- Recovering the exponent in the padded model is hard even given the
factorization of the group order. Header pairs encode one bit by its
last entry, with the pair 00 reserved as a field separator. -/
def H1 : Prop :=
  let val := fun l : List Bool => l.foldr (fun b (v : ℕ) => b.toNat + 2*v) 0
  let fields := fun w : List Bool =>
    ((w.toChunks 2).splitOn [false,false]).map (fun l => val (l.map (fun p => p.getLastD false)))
  let valid := fun (g : ℕ) (qs : List ℕ) =>
    let n := qs.prod
    1 < n ∧ g ^ n % (n+1) = 1 ∧
      ∀ q ∈ qs, Nat.Prime q ∧ g ^ (n/q) % (n+1) ≠ 1
  ¬ ∃ solve : ((List Bool × List Bool) × List Bool) → List Bool, IsPolyTime solve ∧
    ∀ t : ℕ, 16 ≤ t → ∀ w : List Bool, 24 * w.length ≤ t ^ 4 →
      let g := (fields w).headD 0
      let qs := (fields w).tail
      let n := qs.prod
      valid g qs → n < 2 ^ w.length → ∀ i : ℕ, i < n →
        ∀ y : List Bool, y.length = w.length → val y + 1 = g ^ i % (n+1) →
          val ((solve ((List.replicate t false, List.replicate (2 ^ t) false),
            w ++ y)).drop w.length) = i

/-- Compile the forward operation with fixed payload width. The first
floor half of an input is the header. Invalid headers act by identity. -/
def H2 : Prop :=
  let val := fun l : List Bool => l.foldr (fun b (v : ℕ) => b.toNat + 2*v) 0
  let fields := fun w : List Bool =>
    ((w.toChunks 2).splitOn [false,false]).map (fun l => val (l.map (fun p => p.getLastD false)))
  let valid := fun (g : ℕ) (qs : List ℕ) =>
    let n := qs.prod
    1 < n ∧ g ^ n % (n+1) = 1 ∧
      ∀ q ∈ qs, Nat.Prime q ∧ g ^ (n/q) % (n+1) ≠ 1
  ∃ f : List Bool → List Bool, IsPolyTime f ∧
    ∀ w x : List Bool, (w.length + x.length) / 2 = w.length →
      let g := (fields w).headD 0
      let qs := (fields w).tail
      let n := qs.prod
      ∃ y : List Bool, f (w ++ x) = w ++ y ∧ y.length = x.length ∧
        val y = if valid g qs ∧ val x < n then g ^ val x % (n+1) - 1 else val x

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R1.H1 := by
  intro hard forward
  let val := fun l : List Bool => l.foldr (fun b (v : ℕ) => b.toNat + 2*v) 0
  let fields := fun w : List Bool =>
    ((w.toChunks 2).splitOn [false,false]).map (fun l => val (l.map (fun p => p.getLastD false)))
  let valid := fun (g : ℕ) (qs : List ℕ) =>
    let n := qs.prod
    1 < n ∧ g ^ n % (n+1) = 1 ∧
      ∀ q ∈ qs, Nat.Prime q ∧ g ^ (n/q) % (n+1) ≠ 1
  let T := fun (w : List Bool) (i : ℕ) =>
    let g := (fields w).headD 0
    let qs := (fields w).tail
    let n := qs.prod
    if valid g qs ∧ i < n then g ^ i % (n+1) - 1 else i
  obtain ⟨f, hf, spec⟩ := forward
  have hinj : ∀ w, Function.Injective (T w) := by
    intro w
    let g := (fields w).headD 0
    let qs := (fields w).tail
    by_cases h : valid g qs
    · obtain ⟨hn,hp,ht⟩ := h
      have ho := full_order g qs qs.prod rfl hn hp ht
      simpa only [T, g, qs, show valid g qs from ⟨hn,hp,ht⟩, true_and] using
        permutes g qs.prod hn hp ho
    · intro i j he
      simpa only [T, show ¬ valid (fields w |>.headD 0) (fields w).tail from h,
        false_and, if_false] using he
  obtain ⟨fi,fl⟩ := assemble f T hinj spec
  refine ⟨f,hf,fi,fl,?_⟩
  rintro ⟨inv,fast,correct⟩
  apply hard
  refine ⟨inv,fast,?_⟩
  intro t ht w hw g qs n hv hn i hi y ly hy
  let x := List.ofFn (fun j : Fin w.length => i.testBit j.val)
  have lx : x.length = w.length := List.length_ofFn
  have vx : val x = i := decode_bits w.length i (hi.trans hn)
  obtain ⟨z,hz,lz,vz⟩ := spec w x (by omega)
  change val z = if valid g qs ∧ val x < n then g ^ val x % (n+1) - 1 else val x at vz
  rw [vx, if_pos ⟨hv,hi⟩, ← hy, Nat.add_sub_cancel] at vz
  have zy := decode_inj z y (lz.trans (lx.trans ly.symm)) vz
  rw [zy] at hz
  have hc := correct t ht (w ++ x) (by rw [List.length_append]; omega)
  rw [hz] at hc
  rw [hc, List.drop_left]
  exact vx

end OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R1_H1_R1
