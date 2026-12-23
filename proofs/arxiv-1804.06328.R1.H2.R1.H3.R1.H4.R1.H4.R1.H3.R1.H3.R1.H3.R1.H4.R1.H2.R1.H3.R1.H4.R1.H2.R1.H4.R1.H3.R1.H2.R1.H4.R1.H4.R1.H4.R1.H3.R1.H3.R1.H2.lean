import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1
import Mathlib

/-!
If neither q nor r gives lines, both pair counts exceed the count of
all unit differences. Divisibility gives a lower bound for each of the
two excesses. The difference divisible by qr but prime to p makes the
inclusion-exclusion bound strict, contradicting positivity of a_p.
-/

namespace Lines
open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1 Finset
variable {N M : ℕ} [NeZero N] [NeZero M] {S T : Finset (ZMod N)}

private def freq (g : ZMod N →+* ZMod M) (S : Finset (ZMod N)) (t : ZMod M) : ℕ :=
  ((S ×ˢ S).filter fun z => g (z.1-z.2)=t).card

omit [NeZero M] in
private lemma fibers (g : ZMod N →+* ZMod M) (t : ZMod M) :
    freq g S t=∑ y : ZMod N, if g y=t then nu S y else 0 := by
  let X := (S ×ˢ S).filter fun z => g (z.1-z.2)=t
  change X.card=_
  rw [card_eq_sum_card_fiberwise (s:=X) (t:=univ) (f:=fun z => z.1-z.2)
    (fun z _ => mem_univ _)]
  refine sum_congr rfl fun y _ => ?_
  split
  · unfold nu
    congr 1
    ext z
    simp only [X,mem_filter]
    grind
  · rw [card_eq_zero]
    ext z
    simp only [X,mem_filter,notMem_empty,iff_false]
    grind

omit [NeZero M] in
private lemma equal (d : M ∣ N)
    (orbit : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y)
    (t : ZMod M) (ht : IsUnit t) :
    freq (ZMod.castHom d (ZMod M)) S t=freq (ZMod.castHom d (ZMod M)) S 1 := by
  obtain ⟨u,hu⟩ := ZMod.unitsMap_surjective d ht.unit
  let g := ZMod.castHom d (ZMod M)
  have gu : g u=t := by
    rw [show g u=↑(ZMod.unitsMap d u) from rfl,hu,ht.unit_spec]
  rw [fibers,fibers]
  let perm : Equiv.Perm (ZMod N) :=
    ⟨fun y => ↑u*y,fun y => ↑u⁻¹*y,by intro y; simp,by intro y; simp⟩
  have e := Equiv.sum_comp perm
    (fun y => if g y=t then nu S y else 0)
  change (∑ y, if g y=t then nu S y else 0)=∑ y, if g y=1 then nu S y else 0
  rw [← e]
  refine sum_congr rfl fun y _ => ?_
  change (if g (↑u*y)=t then nu S (↑u*y) else 0) = _
  have m : g (↑u*y)=t ↔ g y=1 := by
    rw [map_mul,gu]
    exact ⟨fun h => ht.mul_right_inj.mp (h.trans (mul_one _).symm),fun h => by rw [h,mul_one]⟩
  simp only [m,orbit]

private def U (S : Finset (ZMod N)) (m : ℕ) :=
  (S ×ˢ S).filter fun z => (z.1-z.2).val.Coprime m

omit [NeZero N] in
private lemma split (i j : ℕ) : U S (i*j) = U S i ∩ U S j := by
  ext z
  simp only [U,mem_filter,mem_inter,Nat.coprime_mul_iff_right]
  tauto

private lemma size (d : M ∣ N)
    (us : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) :
    (U S M).card = M.totient * freq (ZMod.castHom d (ZMod M)) S 1 := by
  classical
  let f := ZMod.castHom d (ZMod M)
  let A := univ.image fun u : (ZMod M)ˣ => (u:ZMod M)
  have sizeA : A.card = M.totient := by
    unfold A
    rw [card_image_of_injective _ Units.val_injective,card_univ,ZMod.card_units_eq_totient]
  have ok (x : ZMod N) : x.val.Coprime M ↔ f x ∈ A := by
    rw [← ZMod.isUnit_iff_coprime,← map_natCast f,ZMod.natCast_zmod_val]
    exact ⟨fun h => mem_image.mpr ⟨h.unit,mem_univ _,h.unit_spec⟩,fun h => by
      obtain ⟨u,_,e⟩ := mem_image.mp h
      rw [← e]
      exact u.isUnit⟩
  rw [card_eq_sum_card_fiberwise (s:=U S M) (t:=A) (f:=fun z => f (z.1-z.2))
    (fun z hz => (ok _).mp (mem_filter.mp hz).2), ← sizeA, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun y hy => ?_
  obtain ⟨u,_,rfl⟩ := mem_image.mp hy
  rw [← equal d us u u.isUnit]
  unfold freq
  change _=((S ×ˢ S).filter fun z => f (z.1-z.2)=↑u).card
  congr 1
  ext z
  simp only [U,mem_filter,ok]
  have v : (u:ZMod M) ∈ A := mem_image_of_mem _ (mem_univ u)
  grind

private lemma full {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p.Coprime q) (pr : p.Coprime r) (qr : q.Coprime r)
    (e : N=(p*q*r)^2)
    (us : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) (un : nu S 1=1) :
    (U S (p*q*r)).card = (p*q*r).totient * (p*q*r) := by
  have t : U S (p*q*r) = U S N := by
    ext z
    simp only [U,mem_filter]
    exact and_congr_right fun _ => by
      conv => rhs; arg 2; rw [e]
      exact (Nat.coprime_pow_right_iff (by decide : 0 < 2) _ _).symm
  have f : freq (ZMod.castHom (dvd_refl N) (ZMod N)) S 1 = 1 := by
    rw [fibers]
    simp [un]
  rw [t,size (dvd_refl N) us,f,mul_one,e,mul_pow,mul_pow,Nat.totient_mul (pr.mul_left qr),
    Nat.totient_mul pq,Nat.totient_mul ((pr.pow 2 2).mul_left (qr.pow 2 2)),
    Nat.totient_mul (pq.pow 2 2),Nat.totient_prime_pow_succ hp,Nat.totient_prime_pow_succ hq,
    Nat.totient_prime_pow_succ hr,Nat.totient_prime hp,Nat.totient_prime hq,Nat.totient_prime hr]
  ring

private lemma lower {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p.Coprime q) (pr : p.Coprime r) (qr : q.Coprime r)
    (e : N=(p*q*r)^2) (sz : S.card=p*q*r)
    (us : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) (un : nu S 1=1)
    (div : ∀ (m : ℕ) [NeZero m] (d : m ∣ N), (∃ k, S.card=m*k ∧ m.Coprime k) →
      S.card ∣ freq (ZMod.castHom d (ZMod m)) S 1)
    (bad : ¬∀ x ∈ S, ∀ y ∈ S, r ∣ (x-y).val → p ∣ (x-y).val ∨ q ∣ (x-y).val) :
    (p-1)*(q-1)*r*S.card ≤ (U S (p*q)).card := by
  have : NeZero (p*q) := ⟨mul_ne_zero hp.ne_zero hq.ne_zero⟩
  have d : p*q ∣ N := e.symm ▸ dvd_pow (dvd_mul_right (p*q) r) (by decide : 2≠0)
  have co := pr.mul_left qr
  obtain ⟨k,hk⟩ := div (p*q) d ⟨r,sz,co⟩
  have x : (U S (p*q*r)).card < (U S (p*q)).card := by
    rw [split]
    apply card_lt_card
    refine ⟨inter_subset_left,?_⟩
    push Not at bad
    obtain ⟨a,ha,b,hb,dr,dp,dq⟩ := bad
    intro inc
    have mem : (a,b) ∈ U S (p*q) := by
      rw [split]
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,(hp.coprime_iff_not_dvd.mpr dp).symm⟩,
        mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,(hq.coprime_iff_not_dvd.mpr dq).symm⟩⟩
    exact hr.coprime_iff_not_dvd.mp (mem_filter.mp (mem_inter.mp (inc mem)).2).2.symm dr
  rw [full hp hq hr pq pr qr e us un,Nat.totient_mul co,← sz,size d us,hk,← mul_assoc,mul_right_comm _ S.card k,
    Nat.totient_prime hr] at x
  have le : r ≤ k := by
    have h := lt_of_mul_lt_mul_left (lt_of_mul_lt_mul_right x (Nat.zero_le _)) (Nat.zero_le _)
    omega
  rw [size d us,hk,Nat.totient_mul pq,Nat.totient_prime hp,Nat.totient_prime hq,
      ← mul_assoc,mul_right_comm _ S.card k]
  gcongr

private lemma force {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p.Coprime q) (pr : p.Coprime r) (qr : q.Coprime r)
    (e : N=(p*q*r)^2) (sz : S.card=p*q*r)
    (us : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) (un : nu S 1=1)
    (div : ∀ (m : ℕ) [NeZero m] (d : m ∣ N), (∃ k, S.card=m*k ∧ m.Coprime k) →
      S.card ∣ freq (ZMod.castHom d (ZMod m)) S 1)
    (h1 : ¬∀ x ∈ S, ∀ y ∈ S, r ∣ (x-y).val → p ∣ (x-y).val ∨ q ∣ (x-y).val)
    (h2 : ¬∀ x ∈ S, ∀ y ∈ S, q ∣ (x-y).val → p ∣ (x-y).val ∨ r ∣ (x-y).val)
    (one : ∃ x ∈ S, ∃ y ∈ S, q*r ∣ (x-y).val ∧ ¬ p ∣ (x-y).val)
    (par : ∀ (l k : ℕ) [NeZero l], l.Prime → 2<l → l.Coprime k → S.card=l*k → ∀ d : l∣N,
        ∃ a : ℕ, 0<a ∧ a<k ∧ l ∣ k-a ∧
          freq (ZMod.castHom d (ZMod l)) S 1=S.card*(k-a))
    (odd : 2<p) : False := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have dp : p ∣ N := by
    rw [e]
    exact dvd_pow (dvd_mul_of_dvd_left (dvd_mul_right p q) r) (by decide)
  have l := lower hp hq hr pq pr qr e sz us un div h1
  have sz' : S.card=p*r*q := by rw [sz,mul_right_comm]
  have e' : N=(p*r*q)^2 := by rw [e,mul_right_comm]
  have t := lower hp hr hq pr pq qr.symm e' sz' us un div
    h2
  obtain ⟨a,pa,lt,da,fa⟩ := par p (q*r) hp odd (pq.mul_right pr) (sz.trans (mul_assoc ..)) dp
  have bd : (U S (p*q)).card + (U S (p*r)).card <
      (U S p).card + (U S (p*q*r)).card := by
    rw [← card_union_add_card_inter,split p q,split p r,split (p*q) r,split p q]
    apply add_lt_add_of_lt_of_le
    · apply card_lt_card
      refine ⟨union_subset inter_subset_left inter_subset_left,?_⟩
      obtain ⟨x,hx,y,hy,d,h⟩ := one
      intro inc
      have m : (x,y) ∈ U S p := mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,
        (hp.coprime_iff_not_dvd.mpr h).symm⟩
      rcases mem_union.mp (inc m) with a|a
      · exact hq.coprime_iff_not_dvd.mp (mem_filter.mp (mem_inter.mp a).2).2.symm
          ((dvd_mul_right q r).trans d)
      · exact hr.coprime_iff_not_dvd.mp (mem_filter.mp (mem_inter.mp a).2).2.symm
          ((dvd_mul_left r q).trans d)
    apply card_le_card
    intro z hz
    simp only [mem_inter] at hz ⊢
    tauto
  have h := (Nat.add_le_add l t).trans_lt bd
  rw [full hp hq hr pq pr qr e us un,Nat.totient_mul (pr.mul_left qr),Nat.totient_mul pq,
    ← sz,size dp us,fa,Nat.totient_prime hp,Nat.totient_prime hq,Nat.totient_prime hr] at h
  have u : (p-1)*(q*r-1)*S.card < (p-1)*(q*r-a)*S.card := by
    rw [mul_right_comm _ (q*r-a),mul_assoc (p-1) S.card]
    refine lt_of_add_lt_add_right (lt_of_le_of_lt ?_ h)
    obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne_zero
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne_zero
    rw [hi,hj,Nat.succ_sub_one,Nat.succ_sub_one,Nat.succ_eq_add_one,Nat.succ_eq_add_one,
      show (i+1)*(j+1)-1=i*j+i+j by rw [show (i+1)*(j+1)=i*j+i+j+1 by ring,Nat.add_sub_cancel]]
    exact le_of_eq (by ring)
  exact (not_le_of_gt u) (by gcongr;omega)


theorem strict :
    ∀ (N p q r : ℕ) [NeZero N], p.Prime → q.Prime → r.Prime → p≠q → p≠r → q≠r → 2<p →
    N=(p*q*r)^2 → ∀ S T : Finset (ZMod N), S.card=p*q*r → nu S 1=1 →
    (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) →
    (∃ x ∈ S, ∃ y ∈ S, q*r ∣ (x-y).val ∧ ¬ p ∣ (x-y).val) →
    (∀ (M k : ℕ) [NeZero M], M.Coprime k → S.card=M*k → ∀ d : M∣N,
      let f := ZMod.castHom d (ZMod M)
      S.card ∣ ((S ×ˢ S).filter fun z => f z.1 - f z.2 = 1).card) →
    (∀ (l k : ℕ) [NeZero l], l.Prime → 2<l → l.Coprime k → S.card=l*k → ∀ d : l∣N,
      let f := ZMod.castHom d (ZMod l)
      ∃ a : ℕ, 0<a ∧ a<k ∧ l ∣ k-a ∧ nu T (↑(N/l : ℕ)) = l*a ∧
        ∀ u : ZMod l, u≠0 → ((S ×ˢ S).filter fun z => f z.1 - f z.2 = u).card=S.card*(k-a)) →
    (∀ x ∈ S, ∀ y ∈ S, r ∣ (x-y).val → p ∣ (x-y).val ∨ q ∣ (x-y).val) ∨
    (∀ x ∈ S, ∀ y ∈ S, q ∣ (x-y).val → p ∣ (x-y).val ∨ r ∣ (x-y).val) := by
  intro N p q r _ hp hq hr pq pr qr odd e S T sz un us one D A
  by_contra no
  obtain ⟨h1,h2⟩ := not_or.mp no
  have div : ∀ (m : ℕ) [NeZero m] (d : m ∣ N), (∃ k, S.card=m*k ∧ m.Coprime k) →
      S.card ∣ freq (ZMod.castHom d (ZMod m)) S 1 := by
    rintro m _ d ⟨k,sc,c⟩
    simpa only [freq,map_sub] using D m k c sc d
  have par : ∀ (l k : ℕ) [NeZero l], l.Prime → 2<l → l.Coprime k → S.card=l*k → ∀ d : l∣N,
        ∃ a : ℕ, 0<a ∧ a<k ∧ l ∣ k-a ∧
          freq (ZMod.castHom d (ZMod l)) S 1=S.card*(k-a) := by
    intro l k _ hl lo c sc d
    obtain ⟨a,pa,le,da,_,h⟩ := A l k hl lo c sc d
    let : Fact l.Prime := ⟨hl⟩
    exact ⟨a,pa,le,da,by simpa only [freq,map_sub] using h 1 one_ne_zero⟩
  exact force hp hq hr ((Nat.coprime_primes hp hq).mpr pq) ((Nat.coprime_primes hp hr).mpr pr)
    ((Nat.coprime_primes hq hr).mpr qr) e sz us un div h1 h2 one par odd

end Lines

theorem OMA.solution : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1.H2 := Lines.strict
