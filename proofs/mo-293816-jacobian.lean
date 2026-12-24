import OMAStatements.S_mo_293816_jacobian

/-! Proof by Iliya Ravesh (@iliyaaa7), assisted by OpenAI Codex.
Source: https://mathoverflow.net/questions/293816 -/
open OMA.S_mo_293816_jacobian
namespace CongruenceCriteria
variable {n : ℕ}

def test (F : System n) (p s : ℕ) (u : Vec n) : Prop :=
  ∀ x v : Vec n, sol F p ((s+1)+(s+1)) u x →
    (∀ i, (p : ℤ)^(s+1) ∣ deriv x v (F i)) → ∀ i, (p : ℤ) ∣ v i

theorem expansion (x v : Vec n) (a : ℤ) (f : Poly n) :
    ∃ b : ℤ, val (shift x v a) f = val x f + a * deriv x v f + a^2 * b := by
  induction f with
  | num c => exact ⟨0, by simp [val, deriv]⟩
  | var i => exact ⟨0, by simp [val, deriv, shift]⟩
  | add f g hf hg =>
    obtain ⟨b,hb⟩ := hf
    obtain ⟨c,hc⟩ := hg
    exact ⟨b+c, by simp only [val, deriv, hb, hc]; ring⟩
  | mul f g hf hg =>
    obtain ⟨b,hb⟩ := hf
    obtain ⟨c,hc⟩ := hg
    refine ⟨b * val x g + c * val x f + (deriv x v f + a*b)*(deriv x v g + a*c), ?_⟩
    simp only [val, deriv, hb, hc]
    ring

private theorem iprime {p : ℕ} (hp : p.Prime) : Prime (p : ℤ) := by
  refine ⟨Int.natCast_ne_zero_iff_pos.2 hp.pos, mt Int.isUnit_iff_natAbs_eq.1 hp.ne_one, ?_⟩
  intro a b h
  rw [← Int.dvd_natAbs, Int.natCast_dvd_natCast, Int.natAbs_mul, hp.dvd_mul] at h
  rwa [← Int.dvd_natAbs, Int.natCast_dvd_natCast, ← Int.dvd_natAbs, Int.natCast_dvd_natCast]

variable {p k C s : ℕ} {F : System n}

theorem obstruction (hp : p.Prime) {u x v : Vec n}
    (hb : atMost F p ((s+1)+(s+1)) C u) (hc : C < p^(s+1))
    (hx : sol F p ((s+1)+(s+1)) u x) (hd : ∀ i, (p : ℤ)^(s+1) ∣ deriv x v (F i)) :
    ∀ i, (p : ℤ) ∣ v i := by
  intro i
  by_contra hi
  let q := (p : ℤ)^(s+1)
  let z := fun a : Fin (p^(s+1)) => shift x v (q * a.val)
  obtain ⟨L,hL⟩ := hb
  have hz (a : Fin (p^(s+1))) : sol F p ((s+1)+(s+1)) u (z a) := by
    constructor
    · intro j h
      have hq : (p : ℤ) ∣ q := dvd_pow_self _ (Nat.succ_ne_zero _)
      have hm := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hq (a.val : ℤ)) (v j)
      have hh := Int.dvd_sub h hm
      change (p : ℤ) ∣ x j + q * a.val * v j - q * a.val * v j at hh
      rw [add_sub_cancel_right] at hh
      exact hx.1 j hh
    · intro j
      obtain ⟨b,hb'⟩ := expansion x v (q * a.val) (F j)
      obtain ⟨d,hd'⟩ := hd j
      rw [← sub_add_sub_cancel (val (z a) (F j)) (val x (F j)) (u j)]
      refine Int.dvd_add ?_ (hx.2 j)
      rw [pow_add]
      change q*q ∣ val (shift x v (q * a.val)) (F j) - val x (F j)
      change deriv x v (F j) = q*d at hd'
      exact ⟨a.val*d + (a.val : ℤ)^2*b, by rw [hb', hd']; ring⟩
  have inj : Function.Injective (fun a => L (z a)) := by
    intro a b he
    have h := hL _ _ (hz a) (hz b) he i
    rw [pow_add] at h
    change q*q ∣ (x i + q*b.val*v i) - (x i + q*a.val*v i) at h
    rw [show (x i + q*b.val*v i) - (x i + q*a.val*v i) =
      q * (((b.val : ℤ) - a.val) * v i) by ring] at h
    have hn : q ≠ 0 := pow_ne_zero _ (iprime hp).ne_zero
    have hdiv := (iprime hp).pow_dvd_of_dvd_mul_right (s+1) hi ((mul_dvd_mul_iff_left hn).mp h)
    have hlt : ((b.val : ℤ) - a.val).natAbs < ((p : ℤ)^(s+1)).natAbs := by
      rw [← Int.natCast_pow, Int.natAbs_natCast]
      omega
    have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv hlt
    exact Fin.ext (by omega)
  have := Fintype.card_le_of_injective _ inj
  simp only [Fintype.card_fin] at this
  omega

theorem lift_close (hp : p.Prime) {x y u : Vec n}
    (hr : (s+1)+(s+1) ≤ k → test F p s u)
    (hx : sol F p k u x) (hy : sol F p k u y) (hc : close p (s+1) x y) :
    close p (k-s) x y := by
  have aux (t : ℕ) (ht : t ≤ k-s) : close p t x y := by
    induction t with
    | zero => intro i; simp
    | succ t ih =>
      by_cases h : t ≤ s
      · exact fun i => (pow_dvd_pow (p : ℤ) (Nat.succ_le_succ h)).trans (hc i)
      choose v hv using ih (by omega)
      have he : y = shift x v ((p : ℤ)^t) := by
        funext i
        change y i = x i + (p : ℤ)^t * v i
        rw [← hv i, add_sub_cancel]
      have hd (j : Fin n) : (p : ℤ)^(s+1) ∣ deriv x v (F j) := by
        have ha := Int.dvd_sub (hy.2 j) (hx.2 j)
        rw [sub_sub_sub_cancel_right, he] at ha
        obtain ⟨b,hb⟩ := expansion x v ((p : ℤ)^t) (F j)
        rw [hb, add_assoc, add_sub_cancel_left] at ha
        have hb' : (p : ℤ)^(t+(s+1)) ∣ ((p : ℤ)^t)^2*b := by
          rw [← pow_mul]
          exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
        have hh := Int.dvd_sub ((pow_dvd_pow (p : ℤ) (show t+(s+1) ≤ k by omega)).trans ha) hb'
        rw [add_sub_cancel_right, pow_add, mul_dvd_mul_iff_left (pow_ne_zero t (iprime hp).ne_zero)] at hh
        exact hh
      intro i
      rw [hv i, pow_succ]
      exact mul_dvd_mul_left _ (hr (by omega) x v ⟨hx.1, fun j =>
        (pow_dvd_pow _ (show (s+1)+(s+1) ≤ k by omega)).trans (hx.2 j)⟩ hd i)
  exact aux _ le_rfl

private def digit (r C : ℕ) (x : ℤ) : Fin (C+1) :=
  ⟨min (x % (r : ℤ)).toNat C, by omega⟩

private theorem combine {r : ℕ} (hr : 0 < r) (hc : r ≤ C) {a x y : ℤ}
    (h : a ∣ y-x) (he : digit r C (x/a) = digit r C (y/a)) :
    a * r ∣ y-x := by
  have hr' : 0 < (r : ℤ) := by omega
  have hd (w : ℤ) : (digit r C w).val = (w % (r : ℤ)).toNat := by
    have := Int.emod_lt_of_pos w hr'
    unfold digit
    simp only
    omega
  have h' := congrArg Fin.val he
  rw [hd, hd] at h'
  have hm : y/a % (r : ℤ) = x/a % (r : ℤ) := by
    have := Int.emod_nonneg (y/a) (ne_of_gt hr')
    have := Int.emod_nonneg (x/a) (ne_of_gt hr')
    omega
  have hrm := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.dvd_iff_emod_eq_zero.mp h)
  have heq : y-x = a * (y/a-x/a) := by
    rw [mul_sub]
    have h1 := Int.emod_add_mul_ediv y a
    have h2 := Int.emod_add_mul_ediv x a
    omega
  rw [heq]
  exact mul_dvd_mul_left _ (Int.dvd_iff_emod_eq_zero.mpr (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hm))

abbrev Labels (n B C : ℕ) := Fin B × (Fin n → Fin (C+1)) × (Fin n → Fin (C+1))

theorem count {B : ℕ} {u : Vec n} (hp : p.Prime) (hk : 0 < k) (hb : atMost F p 1 B u)
    (hr : (s+1)+(s+1) ≤ k → test F p s u) (hc : p^s ≤ C) :
    atMost F p k (Fintype.card (Labels n B C)) u := by
  classical
  obtain ⟨L,hL⟩ := hb
  let D (t : ℕ) (x : Vec n) := fun i => digit (p^s) C (x i / (p : ℤ)^t)
  let code (x : Vec n) : Labels n B C := (L x, D 1 x, D (k-s) x)
  refine ⟨fun x => Fintype.equivFin _ (code x), ?_⟩
  intro x y hx hy he
  have eq := (Fintype.equivFin (Labels n B C)).injective he
  have low {z : Vec n} (hz : sol F p k u z) : sol F p 1 u z :=
    ⟨hz.1, fun j => (pow_dvd_pow (p : ℤ) hk).trans (hz.2 j)⟩
  have base := hL _ _ (low hx) (low hy) (congrArg Prod.fst eq)
  have step (t : ℕ) (ht : close p t x y) (hd : D t x = D t y) : close p (t+s) x y := by
    intro i
    rw [pow_add, ← Int.natCast_pow p s]
    exact combine (pow_pos hp.pos s) hc (ht i) (congrFun hd i)
  have first := step 1 base (congrArg (fun z => z.2.1) eq)
  rw [Nat.add_comm] at first
  have last := step (k-s) (lift_close hp hr hx hy first) (congrArg (fun z => z.2.2) eq)
  exact fun i => (pow_dvd_pow (p : ℤ) (show k ≤ k-s+s by omega)).trans (last i)

theorem uniform_iff (G : System n) :
    UniformBound G ↔
      (∃ B : ℕ, ∀ p : ℕ, p.Prime → bound (system G) p 1 B) ∧
      (∃ C : ℕ, ∀ p : ℕ, p.Prime → ∃ s : ℕ, p^s ≤ C ∧ regular (system G) p s) := by
  constructor
  · rintro ⟨B,hB⟩
    refine ⟨⟨B,fun p hp => hB p hp 1 (by decide)⟩, B+1, ?_⟩
    intro p hp
    have hex : ∃ t : ℕ, B+1 < p^t := ⟨B+1, Nat.lt_pow_self hp.one_lt⟩
    have ht := Nat.find_spec hex
    cases he : Nat.find hex with
    | zero => rw [he, pow_zero] at ht; omega
    | succ s =>
      rw [he] at ht
      refine ⟨s, Nat.le_of_not_gt (Nat.find_min hex (show s < Nat.find hex by omega)), ?_⟩
      intro x v hx hd
      exact obstruction (s := s) hp (hB p hp _ (by omega) (fun j => val x (system G j)))
        (by omega) ⟨hx, fun j => by simp⟩ hd
  · rintro ⟨⟨B,hB⟩, C,hC⟩
    refine ⟨Fintype.card (Labels n B C), ?_⟩
    intro p hp k hk
    obtain ⟨s,hc,hr⟩ := hC p hp
    intro u
    exact count (s := s) hp hk (hB p hp u) (fun _ x v hx => hr x v hx.1) hc

end CongruenceCriteria

theorem OMA.solution : type_of% @OMA.S_mo_293816_jacobian.main := by
  intro n G
  exact CongruenceCriteria.uniform_iff G
