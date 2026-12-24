import OMAStatements.S_mo_328197
import Mathlib

-- Problem: mo-328197
-- Upstream: https://mathoverflow.net/questions/328197
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


open OMA.S_mo_328197
namespace OMA.Aux_mo_328197
variable {F : OrderedField} {D : HypertoricDatum4 F}

local instance cr (E : OrderedField) : CommRing E.Carrier :=
  letI : Add E.Carrier := ⟨E.add⟩
  letI : Mul E.Carrier := ⟨E.mul⟩
  letI : Neg E.Carrier := ⟨E.neg⟩
  letI : Zero E.Carrier := ⟨E.zero⟩
  letI : One E.Carrier := ⟨E.one⟩
  CommRing.ofMinimalAxioms E.add_assoc E.zero_add
    (fun a => (E.add_comm _ a).trans (E.add_neg a))
    E.mul_assoc E.mul_comm E.one_mul E.left_distrib

lemma natpos (E : OrderedField) (n : ℕ) : E.lt 0 (ofNat E (n+1)) := by
  have ho : E.lt 0 1 := by
    rcases E.lt_trichotomy 0 1 with h|h|h
    · exact h
    · exact (E.zero_ne_one h).elim
    have hn : E.lt 0 (-1) := by
      have hh : E.lt (-1 + 1) (-1 + 0) := E.add_lt_add_left (-1) _ _ h
      simpa using hh
    have hh : E.lt 0 (-1 * -1) := E.mul_pos _ _ hn hn
    simpa using hh
  induction n with
  | zero =>
    change E.lt 0 (0 + 1)
    simpa using ho
  | succ n ih =>
    apply E.lt_trans _ _ _ ih
    change E.lt _ (E.add (ofNat E (n+1)) E.one)
    simpa only [E.add_comm (ofNat E (n+1)) E.zero, E.zero_add] using
      E.add_lt_add_left (ofNat E (n+1)) E.zero E.one ho

lemma nz (E : OrderedField) (z : ℤ) (h : z ≠ 0) : ofInt E z ≠ E.zero := by
  have hn (n : ℕ) : ofNat E (n+1) ≠ 0 := fun he =>
    E.lt_irrefl 0 (he ▸ natpos E n)
  match z with
  | .ofNat 0 => exact (h rfl).elim
  | .ofNat (n+1) => exact hn n
  | .negSucc n => exact neg_ne_zero.mpr (hn n)

lemma rootEx (i : Fin D.n) (hi : D.u i ≠ 0) : ∃ x, onHyperplane D i x := by
  let a := ofInt F (D.u i)
  have hc : a * F.inv a = 1 := F.mul_inv_cancel _ (nz F _ hi)
  refine ⟨F.inv a * -D.lam i, ?_⟩
  change a * (F.inv a * -D.lam i) + D.lam i = 0
  rw [← mul_assoc, hc, one_mul, neg_add_cancel]

lemma loopEq (i : Fin D.n) (hi : D.u i = 0) (x : F.Carrier) :
    onHyperplane D i x ↔ D.lam i = F.zero := by
  unfold onHyperplane
  rw [hi]
  change (0 * x + D.lam i = 0) ↔ _
  rw [zero_mul, zero_add]
  rfl

def valQ (p : RatPair) : ℚ := p.num / (p.den : ℚ)

lemma integral (p : RatPair) : IsIntRat p ↔ ∃ z : ℤ, valQ p = z := by
  have hp := p.den_pos
  unfold IsIntRat valQ
  apply exists_congr
  intro z
  rw [div_eq_iff (by positivity : (p.den : ℚ) ≠ 0)]
  norm_cast

lemma sumQ {n : ℕ} (f : Fin n → RatPair) :
    valQ (finSumRat f) = ∑ i, valQ (f i) := by
  induction n with
  | zero => simp [finSumRat, valQ, ratZero]
  | succ n ih =>
    rw [finSumRat, Fin.sum_univ_castSucc, ← ih]
    generalize finSumRat _ = a
    change valQ (ratAdd a (f (Fin.last n))) = _
    generalize f (Fin.last n) = b
    have ha := a.den_pos
    have hb := b.den_pos
    simp only [valQ, ratAdd, Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
    field_simp

lemma sumI {n : ℕ} (f : Fin n → ℤ) : finSumInt f = ∑ i, f i := by
  induction n with
  | zero => simp [finSumInt]
  | succ n ih => rw [finSumInt, Fin.sum_univ_castSucc, ih]; rfl


lemma stabQ (t : Fin D.n → RatPair) :
    IsIntRat (finSumRat (fun i => ratMulInt (D.u i) (t i))) ↔
      ∃ z : ℤ, ∑ i, (D.u i : ℚ) * valQ (t i) = z := by
  rw [integral, sumQ]
  simp only [valQ, ratMulInt, Int.cast_mul, mul_div_assoc]

lemma unitAt (hs : IsSmooth4 D) {i : Fin D.n} {x} (hx : onHyperplane D i x) :
    D.u i = 1 ∨ D.u i = -1 := by
  have aux (d : ℕ) (hd : 0 < d) (hz : (d : ℤ) ∣ D.u i) : d = 1 := by
    let q : RatPair := ⟨1,d,hd⟩
    let t := fun j => if j = i then q else ratZero
    have ht : IsIntRat (t i) := by
      apply hs (fun j => j = i) ⟨x, by rintro j rfl; exact hx⟩ t
      constructor
      · intro j hj
        simp [t, hj, IsIntRat, ratZero]
      rw [stabQ]
      obtain ⟨k,hk⟩ := hz
      refine ⟨k, ?_⟩
      rw [Finset.sum_eq_single i]
      · simp [t, q, valQ, hk]
        field_simp
      · intro j _ hj
        simp [t, hj, valQ, ratZero]
      · simp
    simp only [t, if_true, IsIntRat, q] at ht
    obtain ⟨k,hk⟩ := ht
    have hdiv : (d : ℤ) ∣ 1 := ⟨k, by rw [mul_comm]; exact hk⟩
    simpa using Nat.eq_one_of_dvd_one (Int.natAbs_dvd_natAbs.mpr hdiv)
  by_cases h : D.u i = 0
  · have := aux 2 (by decide) (h ▸ dvd_zero _)
    omega
  have := aux (D.u i).natAbs (by omega) (by
    rw [Int.natCast_natAbs]
    exact abs_dvd_self _)
  omega

lemma distinctAt (hs : IsSmooth4 D) {i j : Fin D.n} {x}
    (hi : onHyperplane D i x) (hj : onHyperplane D j x) : i = j := by
  by_contra h
  let q : RatPair := ⟨1,2,by decide⟩
  let t := fun k => if k = i ∨ k = j then q else ratZero
  have ht : IsIntRat (t i) := by
    apply hs (fun k => k = i ∨ k = j) ⟨x, by
      rintro k (rfl|rfl)
      · exact hi
      · exact hj⟩ t
    constructor
    · intro k hk
      simp [t, hk, IsIntRat, ratZero]
    rw [stabQ]
    rw [← Finset.sum_subset (show ({i,j} : Finset _) ⊆ Finset.univ from Finset.subset_univ _)
      (by
        intro k _ hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        simp [t, hk, valQ, ratZero])]
    rw [Finset.sum_pair h]
    rcases unitAt hs hi with a|a <;> rcases unitAt hs hj with b|b <;>
      norm_num [t,q,valQ,a,b] <;> first | (refine ⟨-1, ?_⟩; norm_num; done) | (refine ⟨1, ?_⟩; norm_num; done) | (refine ⟨0, ?_⟩; norm_num)
  simp [t,q,IsIntRat] at ht
  omega

lemma smoothBack (hl : ∀ i, D.u i = 0 → D.lam i ≠ F.zero)
    (hu : ∀ i, D.u i ≠ 0 → D.u i = 1 ∨ D.u i = -1)
    (hd : ∀ i j, i ≠ j → D.u i ≠ 0 → D.u j ≠ 0 →
          ∀ x, ¬ (onHyperplane D i x ∧ onHyperplane D j x)) : IsSmooth4 D := by
  rintro S ⟨x,hx⟩ t ⟨ht,hk⟩ i
  have hn : ∀ j, S j → D.u j ≠ 0 := fun j hj hz =>
    hl j hz ((loopEq j hz x).mp (hx j hj))
  by_cases hi : S i
  · have he (j) (hj : j ∈ Finset.univ.erase i) : ∃ z : ℤ, valQ (t j) = z :=
      (integral _).mp (ht j fun h =>
        hd j i (Finset.mem_erase.mp hj).1 (hn j h) (hn i hi) x ⟨hx j h,hx i hi⟩)
    choose! z hz using he
    obtain ⟨k,hk'⟩ := (stabQ t).mp hk
    let a := ∑ j ∈ Finset.univ.erase i, D.u j * z j
    have ha : (a : ℚ) = ∑ j ∈ Finset.univ.erase i, (D.u j : ℚ) * valQ (t j) := by
      unfold a
      push_cast
      exact Finset.sum_congr rfl fun j hj => by rw [hz j hj]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), ← ha] at hk'
    rw [integral]
    rcases hu i (hn i hi) with h|h
    · exact ⟨k-a, by rw [h] at hk'; push_cast at *; linarith⟩
    · exact ⟨a-k, by rw [h] at hk'; push_cast at *; linarith⟩
  exact ht i hi
lemma sorting {A B : Type} [Fintype A] [Nonempty A] [LinearOrder B]
    (f : A → B) (hf : Function.Injective f) :
    ∃ (m : ℕ) (g : Fin m → A), 0 < m ∧ StrictMono (f ∘ g) ∧ Function.Bijective g := by
  let _ := LinearOrder.lift' f hf
  let s := (Finset.univ : Finset A)
  let e := s.orderIsoOfFin rfl
  refine ⟨s.card, fun j => (e j).val, Finset.card_pos.mpr Finset.univ_nonempty,
    fun j k hj => e.strictMono hj, fun _ _ h => e.injective (Subtype.ext h), ?_⟩
  intro i
  obtain ⟨j,hj⟩ := e.surjective ⟨i, Finset.mem_univ _⟩
  exact ⟨j, congrArg Subtype.val hj⟩

lemma ordered (hs : IsSmooth4 D) :
      ∃ (m : Nat) (p : Fin m → F.Carrier) (toIdx : Fin m → Fin D.n),
        0 < m ∧
        (∀ j1 j2 : Fin m, j1.val < j2.val → F.lt (p j1) (p j2)) ∧
        (∀ j, D.u (toIdx j) ≠ 0) ∧
        (∀ j, onHyperplane D (toIdx j) (p j)) ∧
        (∀ j1 j2, toIdx j1 = toIdx j2 → j1 = j2) ∧
        (∀ i, D.u i ≠ 0 → ∃ j, toIdx j = i) := by
  classical
  let A := {i : Fin D.n // D.u i ≠ 0}
  have ha : Nonempty A := by
    by_contra h
    obtain ⟨v,hv⟩ := D.surj
    have hz (i) : D.u i = 0 := by
      by_contra hn
      exact h ⟨⟨i,hn⟩⟩
    simp [sumI,hz] at hv
  choose f hf using (fun i : A => rootEx i.val i.property)
  have hin : Function.Injective f := by
    intro i j hij
    exact Subtype.ext (distinctAt hs (hf i) (hij.symm ▸ hf j : onHyperplane D j.val (f i)))
  let _ : IsStrictTotalOrder F.Carrier F.lt :=
    { irrefl := F.lt_irrefl
      trans := F.lt_trans
      trichotomous := fun a b h k => ((F.lt_trichotomy a b).resolve_left h).resolve_right k }
  let _ : DecidableRel F.lt := F.decLt
  let _ := linearOrderOfSTO F.lt
  obtain ⟨m,g,hm,hg,hinj,hsur⟩ := sorting f hin
  refine ⟨m, f ∘ g, fun j => (g j).val, hm, fun _ _ h => hg h,
    fun j => (g j).property, fun j => hf _, fun _ _ h => hinj (Subtype.ext h), ?_⟩
  intro i hi
  obtain ⟨j,hj⟩ := hsur ⟨i,hi⟩
  exact ⟨j, congrArg Subtype.val hj⟩

variable {m : ℕ}
def tot (a : Fin m → ℕ) := ∑ i, a i

lemma bump (a b : Fin m → ℕ) (i : Fin m)
    (h : ∀ k, a k = b k + if k = i then 1 else 0) : tot a = tot b + 1 := by
  simp [tot, h, Finset.sum_add_distrib]

lemma preserves {p q : Monomial m} (h : MomentEq p q) :
    tot p.a = tot q.a ∧ tot p.b = tot q.b := by
  induction h with
  | refl => exact ⟨rfl,rfl⟩
  | step h =>
    obtain ⟨i,j,b,a,c,d,e⟩ := h
    rw [bump _ _ i a, bump _ _ i c, bump _ _ j d, bump _ _ j e]
    exact ⟨rfl,rfl⟩
  | symm _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
  | trans _ _ h k => exact ⟨h.1.trans k.1, h.2.trans k.2⟩

def inc (p : Monomial m) (i : Fin m) : Monomial m :=
  ⟨fun k => p.a k + if k = i then 1 else 0, fun k => p.b k + if k = i then 1 else 0⟩

lemma incEq {p q : Monomial m} (i : Fin m) (h : MomentEq p q) :
    MomentEq (inc p i) (inc q i) := by
  induction h with
  | refl => exact .refl _
  | step h =>
    obtain ⟨j,k,b,a,c,d,e⟩ := h
    exact .step ⟨j,k,inc b i,by simp [inc,a,add_right_comm],
      by simp [inc,c,add_right_comm],by simp [inc,d,add_right_comm],
      by simp [inc,e,add_right_comm]⟩
  | symm _ ih => exact .symm ih
  | trans _ _ h k => exact .trans h k

lemma monExt {p q : Monomial m} (a : ∀ i, p.a i = q.a i) (b : ∀ i, p.b i = q.b i) :
    p = q := by
  cases p
  cases q
  exact congrArg₂ Monomial.mk (funext a) (funext b)

lemma stripPair (p : Monomial m) (h : ∃ i, 0 < p.a i ∧ 0 < p.b i) :
    ∃ i q, p = inc q i := by
  obtain ⟨i,ha,hb⟩ := h
  refine ⟨i,⟨fun k => p.a k - if k = i then 1 else 0,
    fun k => p.b k - if k = i then 1 else 0⟩, monExt ?_ ?_⟩ <;>
    intro k <;> by_cases he : k = i <;> simp [inc,he] <;> omega

lemma hasPair {p q : Monomial m} (ha : tot p.a = tot q.a)
    (hd : ∀ i, (p.a i : ℤ) - p.b i = (q.a i : ℤ) - q.b i) (hne : p ≠ q) :
    ∃ i, 0 < p.a i ∧ 0 < p.b i := by
  by_contra! h
  have le (i) : p.a i ≤ q.a i := by
    specialize hd i
    specialize h i
    omega
  have eq (i) : p.a i = q.a i := by
    by_contra hne'
    exact (ne_of_lt (Finset.sum_lt_sum (s := Finset.univ) (fun j _ => le j)
      ⟨i,Finset.mem_univ _,lt_of_le_of_ne (le i) hne'⟩)) ha
  exact hne (monExt eq fun i => by have := eq i; specialize hd i; omega)

lemma completeEq (n : ℕ) (p q : Monomial m) (hp : tot p.a = n) (hq : tot q.a = n)
    (hd : ∀ i, (p.a i : ℤ) - p.b i = (q.a i : ℤ) - q.b i) : MomentEq p q := by
  induction n using Nat.strong_induction_on generalizing p q with
  | h n ih =>
    by_cases he : p = q
    · subst q; exact .refl _
    obtain ⟨i,r,hr⟩ := stripPair p (hasPair (hp.trans hq.symm) hd he)
    obtain ⟨j,s,hs⟩ := stripPair q (hasPair (hq.trans hp.symm) (fun i => (hd i).symm) (Ne.symm he))
    subst p q
    rw [bump (inc r i).a r.a i (fun _ => rfl)] at hp
    rw [bump (inc s j).a s.a j (fun _ => rfl)] at hq
    refine .trans (incEq i (ih (tot r.a) (by omega) r s rfl (by omega) ?_))
      (.step ⟨i,j,s,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩)
    intro k
    specialize hd k
    simp only [inc, Nat.cast_add] at hd
    omega

lemma degree (p : Monomial m) (d : ℤ) (h : ∀ i, (p.a i : ℤ) - p.b i = d) :
    (tot p.a : ℤ) - tot p.b = d * m := by
  unfold tot
  push_cast
  rw [← Finset.sum_sub_distrib]
  simp [h,mul_comm]

abbrev InvM (m : ℕ) := {p : Monomial m // IsKInv p}
def project (p : InvM m) : KleinianMonomial m :=
  ⟨tot p.val.a, tot p.val.b, by
    obtain ⟨d,h⟩ := p.property
    exact ⟨d,degree _ _ h⟩⟩

lemma kext {u v : KleinianMonomial m} (hr : u.r = v.r) (hs : u.s = v.s) : u = v := by
  cases u
  cases v
  congr

lemma equivProj (hm : 0 < m) (p q : InvM m) :
    MomentEq p.val q.val ↔ project p = project q := by
  constructor
  · intro h
    exact kext (preserves h).1 (preserves h).2
  intro h
  have ha : tot p.val.a = tot q.val.a := congrArg KleinianMonomial.r h
  have hb : tot p.val.b = tot q.val.b := congrArg KleinianMonomial.s h
  obtain ⟨d,hd⟩ := p.property
  obtain ⟨e,he⟩ := q.property
  have de : d = e := by
    apply mul_right_cancel₀ (show (m : ℤ) ≠ 0 by omega)
    rw [← degree _ _ hd, ← degree _ _ he, ha,hb]
  exact completeEq _ _ _ rfl ha.symm fun i => by rw [hd,he,de]

lemma ontoProj (hm : 0 < m) (u : KleinianMonomial m) : ∃ p, project p = u := by
  obtain ⟨d,hd⟩ := u.inv
  let c := min u.r u.s
  let f := fun (a : ℕ) (k : Fin m) => a + if k = ⟨0,hm⟩ then c else 0
  have hf (a) : tot (f a) = m * a + c := by simp [tot,f,Finset.sum_add_distrib]
  refine ⟨⟨⟨f d.toNat, f (-d).toNat⟩, d, ?_⟩, kext ?_ ?_⟩
  · intro i
    simp only [f,Nat.cast_add]
    omega
  · change tot (f _) = u.r
    rw [hf]
    by_cases h : 0 ≤ d
    · have := mul_nonneg h (Int.natCast_nonneg m)
      zify
      rw [Int.toNat_of_nonneg h,mul_comm]
      unfold c
      omega
    · have := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) (Int.natCast_nonneg m)
      rw [Int.toNat_of_nonpos (by omega),mul_zero]
      unfold c
      omega
  · change tot (f _) = u.s
    rw [hf]
    by_cases h : 0 ≤ d
    · have := mul_nonneg h (Int.natCast_nonneg m)
      rw [Int.toNat_of_nonpos (by omega),mul_zero]
      unfold c
      omega
    · have := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) (Int.natCast_nonneg m)
      zify
      rw [Int.toNat_of_nonneg (by omega),mul_comm,neg_mul]
      unfold c
      omega

lemma generators (hm : 0 < m) :
    MomentEq (monMul (genX m) (genY m)) (monPow (genZ m hm) m) := by
  have pow (n) : tot (monPow (genZ m hm) n).a = n ∧
      (monPow (genZ m hm) n).a = (monPow (genZ m hm) n).b := by
    induction n with
    | zero => simp [tot,monPow]
    | succ n ih =>
      rw [monPow]
      constructor
      · exact (bump _ (monPow (genZ m hm) n).a ⟨0,hm⟩ (fun _ => rfl)).trans
          (congrArg Nat.succ ih.1)
      · simp only [monMul,ih.2]; rfl
  apply completeEq m _ _ _ (pow m).1
  · intro i
    rw [(pow m).2]
    simp [monMul,genX,genY]
  · simp [tot,monMul,genX,genY]

def cart (k l : Fin m) : ℤ :=
  if k = l then -2 else if k.val + 1 = l.val ∨ l.val + 1 = k.val then 1 else 0

lemma coreEq (p : Fin m → F.Carrier)
    (h : ∀ i j : Fin m, i.val < j.val → F.lt (p i) (p j))
    (k l : Fin (m-1)) : coreInter m p k l = cart k l := by
  have inj : Function.Injective p := by
    intro i j he
    rcases lt_trichotomy i j with hij|hij|hij
    · exact (F.lt_irrefl _ (he ▸ h i j hij : F.lt (p j) (p j))).elim
    · exact hij
    · exact (F.lt_irrefl _ (he ▸ h j i hij : F.lt (p j) (p j))).elim
  unfold coreInter cart
  split
  · rfl
  simp only [inj.eq_iff, Fin.ext_iff]
  split <;> split <;> first | rfl | omega

def form (v : Fin m → ℤ) := ∑ k, ∑ l, v k * cart k l * v l

lemma lastRow {n : ℕ} (a : ℤ) (v : Fin (n+1) → ℤ) :
    (∑ k, a * cart (Fin.last (n+1)) k.castSucc * v k) = a * v (Fin.last n) := by
  rw [Finset.sum_eq_single (Fin.last n)]
  · simp [cart, Fin.ext_iff]
  · intro k _ hk
    have h : k.val ≠ n := fun he => hk (Fin.ext he)
    have h1 : Fin.last (n+1) ≠ k.castSucc := by simp [Fin.ext_iff]; omega
    have h2 : ¬ ((Fin.last (n+1)).val + 1 = k.castSucc.val ∨
        k.castSucc.val + 1 = (Fin.last (n+1)).val) := by simp; omega
    simp only [cart,if_neg h1,if_neg h2,mul_zero,zero_mul]
  · simp

lemma formStep {n : ℕ} (v : Fin (n+2) → ℤ) :
    form v = form (fun i : Fin (n+1) => v i.castSucc) +
      2 * v (Fin.last (n+1)) * v (Fin.last n).castSucc - 2 * v (Fin.last (n+1)) ^ 2 := by
  let z := Fin.last (n+1)
  let w := fun i : Fin (n+1) => v i.castSucc
  have sym (k : Fin (n+1)) :
      v k.castSucc * cart k.castSucc z * v z = v z * cart z k.castSucc * w k := by
    have hc : cart k.castSucc z = cart z k.castSucc := by
      unfold cart
      simp only [eq_comm (a := k.castSucc), or_comm]
    rw [hc]
    unfold w
    ring
  have res (k l : Fin (n+1)) : cart k.castSucc l.castSucc = cart k l := by
    simp [cart]
  unfold form
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.sum_univ_castSucc (n := n+1), Finset.sum_add_distrib, res]
  have hr := lastRow (v z) w
  unfold w z at hr sym
  rw [Finset.sum_congr rfl (fun k _ => sym k),hr]
  rw [show cart (Fin.last (n+1)) (Fin.last (n+1)) = -2 by simp [cart]]
  ring

lemma boundForm {n : ℕ} (v : Fin (n+1) → ℤ) :
    (∀ i, v i = 0) ∨ form v < -(v (Fin.last n) ^ 2) := by
  induction n with
  | zero =>
    by_cases h : v 0 = 0
    · exact .inl fun i => by rw [show i = 0 by omega,h]
    right
    simp [form,cart]
    nlinarith [sq_pos_of_ne_zero h]
  | succ n ih =>
    let w := fun i : Fin (n+1) => v i.castSucc
    rcases ih w with hw|hw
    · by_cases hz : v (Fin.last (n+1)) = 0
      · exact .inl (Fin.lastCases hz hw)
      right
      rw [formStep]
      have he : form w = 0 := by simp [form,hw]
      change form w + 2 * _ * w (Fin.last n) - _ < _
      rw [he,hw]
      nlinarith [sq_pos_of_ne_zero hz]
    right
    rw [formStep]
    change form w + 2 * _ * w (Fin.last n) - _ < _
    nlinarith [sq_nonneg (v (Fin.last (n+1)) - w (Fin.last n))]

lemma negative (v : Fin m → ℤ) (hv : ∃ k, v k ≠ 0) : form v < 0 := by
  obtain ⟨k,hk⟩ := hv
  cases m with
  | zero => exact Fin.elim0 k
  | succ n =>
    exact lt_of_lt_of_le ((boundForm v).resolve_left fun h => hk (h k))
      (neg_nonpos.mpr (sq_nonneg _))

end OMA.Aux_mo_328197

open OMA.Aux_mo_328197

theorem OMA.solution : type_of% @OMA.S_mo_328197.main := by
  refine ⟨?_, fun _ _ h => ordered h, ?_, ?_⟩
  · intro F D
    constructor
    · intro hs
      refine ⟨?_, ?_, fun _ _ h _ _ _ hp => h (distinctAt hs hp.1 hp.2)⟩
      · intro i hi he
        have := unitAt hs ((loopEq i hi F.zero).mpr he)
        omega
      · intro i hi
        obtain ⟨x,hx⟩ := rootEx i hi
        exact unitAt hs hx
    · exact fun h => smoothBack h.1 h.2.1 h.2.2
  · intro m hm
    choose g hg using ontoProj hm
    refine ⟨generators hm, project, g, equivProj hm,
      fun p => (equivProj hm _ _).mpr (hg _), hg, ?_⟩
    intro p q hpq
    apply kext <;> simp [project,kleinianMul,monMul,tot,Finset.sum_add_distrib]
  · intro F m p h
    refine ⟨coreEq p h, ?_⟩
    intro v hv
    simp only [sumI,coreEq p h]
    exact negative v hv
