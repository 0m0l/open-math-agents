import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

/-!
# A bound for one-sided divisors supported on two primes

Choose a difference with smallest gcd among those coprime to E.
Primitivity guarantees its existence for E supported on two primes.
Bound the orbit size and use the squarefree part of the gcd of the
first size with the square of the second to cancel a square.
-/

namespace DivisorLimit

private lemma divide {s y t : ℕ} (pos : 0 < s) (sf : Squarefree t)
    (d : s^2 ∣ t*y^2) : s ∣ y := by
  let g := s.gcd y
  have gp : 0 < g := Nat.gcd_pos_of_pos_left y pos
  have co : (s/g).Coprime (y/g) := Nat.coprime_div_gcd_div_gcd gp
  have sm : g*(s/g)=s := Nat.mul_div_cancel' (Nat.gcd_dvd_left s y)
  have ym : g*(y/g)=y := Nat.mul_div_cancel' (Nat.gcd_dvd_right s y)
  have di : (s/g)^2 ∣ t*(y/g)^2 := by
    apply Nat.dvd_of_mul_dvd_mul_left (pow_pos gp 2)
    rwa [mul_left_comm _ t,← mul_pow,← mul_pow,sm,ym]
  have z : (s/g)^2 ∣ t := (co.pow 2 2).dvd_of_dvd_mul_right di
  have one : s/g=1 := Nat.isUnit_iff.mp (sf _ (by rwa [← pow_two]))
  rw [one,mul_one] at sm
  exact sm ▸ (show g ∣ y from Nat.gcd_dvd_right _ _)

private lemma lower {s t d n E D H : ℕ} (sp : 0<s) (_tp : 0<t) (dp : 0<d)
    (te : E∣t) (es : E.Coprime s) (ed : E.Coprime d)
    (gd : s.gcd (t^2)=D*H^2) (sf : Squarefree D)
    (gain : s*d^2∣t^2*n) : s*d*E∣H*t*n := by
  let g := s.gcd (t^2)
  have gp : 0<g := Nat.gcd_pos_of_pos_left _ sp
  have sm : s∣g*n := by
    have d1 : s/g∣n := by
      apply (Nat.coprime_div_gcd_div_gcd gp).dvd_of_dvd_mul_left
      apply Nat.dvd_of_mul_dvd_mul_left gp
      rw [← mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_left s (t^2)),
        Nat.mul_div_cancel' (Nat.gcd_dvd_right s (t^2))]
      exact (dvd_mul_right _ _).trans gain
    exact (Nat.mul_div_cancel' (Nat.gcd_dvd_left s (t^2))) ▸ Nat.mul_dvd_mul_left g d1
  obtain ⟨z,hz⟩ := te
  have h : s*d^2 ∣ z^2*n := by
    apply (((es.mul_right (ed.pow_right 2)).symm).pow_right 2).dvd_of_dvd_mul_left
    rw [← mul_assoc,← mul_pow,← hz]
    exact gain
  have sq : (s*d)^2∣D*(H*z*n)^2 := by
    rw [show D*(H*z*n)^2 = g*n*(z^2*n) by change D*(H*z*n)^2=s.gcd (t^2)*n*(z^2*n);rw [gd];ring,
      show (s*d)^2=s*(s*d^2) by ring]
    exact Nat.mul_dvd_mul sm h
  have dv := divide (Nat.mul_pos sp dp) sf sq
  rw [hz,show H*(E*z)*n=H*z*n*E by ring]
  exact Nat.mul_dvd_mul dv (dvd_refl _)


open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1 Finset
variable {N : ℕ} [NeZero N] {S T : Finset (ZMod N)}

private def U (S : Finset (ZMod N)) (m : ℕ) :=
  (S ×ˢ S).filter fun z => (z.1-z.2).val.Coprime m

private lemma orbit_size (y : ZMod N) :
    N.totient ≤ (univ.image fun u : (ZMod N)ˣ => ↑u*y).card * y.val.gcd N := by
  let g := y.val.gcd N
  have gp : 0<g := Nat.gcd_pos_of_pos_right _ (NeZero.pos N)
  let A := univ.image fun u : (ZMod N)ˣ => ↑u*y
  let f (u : (ZMod N)ˣ) := (↑u*y,(u:ZMod N).val*g/N)
  have h : (univ : Finset (ZMod N)ˣ).card ≤ (A ×ˢ range g).card := by
    apply card_le_card_of_injOn f
    · intro u _
      refine mem_product.mpr ⟨mem_image_of_mem _ (mem_univ _),mem_range.mpr ?_⟩
      change (u:ZMod N).val*g/N < g
      rw [Nat.div_lt_iff_lt_mul (NeZero.pos N),mul_comm g]
      exact Nat.mul_lt_mul_of_pos_right (ZMod.val_lt _) gp
    · intro u _ v _ h
      have e : (u:ZMod N)*y=↑v*y := congrArg Prod.fst h
      have d : (u:ZMod N).val*g/N=(v:ZMod N).val*g/N := congrArg Prod.snd h
      have m : (u:ZMod N).val*g%N=(v:ZMod N).val*g%N := by
        have z : ((u:ZMod N).val:ZMod N)*(g:ZMod N)=(v:ZMod N).val*(g:ZMod N) := by
          simp only [ZMod.natCast_zmod_val,g,← ZMod.mul_inv_eq_gcd,← mul_assoc,e]
        rw [← Nat.cast_mul,← Nat.cast_mul] at z
        simpa only [ZMod.val_natCast] using congrArg ZMod.val z
      apply Units.ext
      apply ZMod.val_injective N
      apply Nat.eq_of_mul_eq_mul_right gp
      exact (Nat.mod_add_div _ _).symm.trans (by rw [m,d,Nat.mod_add_div])
  rwa [card_product,card_range,card_univ,ZMod.card_units_eq_totient] at h

private lemma orbit_bound (m : ℕ) (d : m∣N)
    (inv : ∀ (u : (ZMod N)ˣ) (z : ZMod N), nu S (↑u*z)=nu S z)
    (y : ZMod N) (co : m.Coprime y.val) :
    (univ.image fun u : (ZMod N)ˣ => ↑u*y).card * nu S y ≤ (U S m).card := by
  let A := univ.image fun u : (ZMod N)ˣ => ↑u*y
  let f := ZMod.castHom d (ZMod m)
  have unit : IsUnit (f y) := by
    rw [← ZMod.natCast_zmod_val y,map_natCast]
    exact (ZMod.isUnit_iff_coprime _ _).mpr co.symm
  let X := (S ×ˢ S).filter fun z => z.1-z.2 ∈ A
  have sub : X ⊆ U S m := by
    intro z hz
    obtain ⟨p,h⟩ := mem_filter.mp hz
    obtain ⟨u,_,e⟩ := mem_image.mp h
    refine mem_filter.mpr ⟨p,?_⟩
    rw [← ZMod.isUnit_iff_coprime,← map_natCast f,ZMod.natCast_zmod_val,← e,map_mul]
    exact (u.isUnit.map f).mul unit
  apply le_trans _ (card_le_card sub)
  rw [card_eq_sum_card_fiberwise (s:=X) (t:=A) (f:=fun z => z.1-z.2)
      (fun z hz => (mem_filter.mp hz).2),← smul_eq_mul,← sum_const]
  apply le_of_eq
  refine sum_congr rfl fun z hz => ?_
  obtain ⟨u,_,rfl⟩ := mem_image.mp hz
  rw [← inv u y]
  unfold nu
  congr 1
  ext w
  simp only [X, mem_filter]
  grind

private lemma outside {p : ℕ} (hp : p.Prime) (d : p ∣ N) (prim : IsPrimitive S)
    (i : ZMod p) : ∃ x ∈ S, (x.val:ZMod p) ≠ i := by
  let : Fact p.Prime := ⟨hp⟩
  let f := ZMod.castHom d (ZMod p)
  obtain ⟨z,hz⟩ := ZMod.castHom_surjective d i
  have ht : f.toAddMonoidHom.ker ≠ ⊤ := by
    intro eq
    have h : (1:ZMod N) ∈ f.toAddMonoidHom.ker := by rw [eq];trivial
    change f 1=0 at h
    exact one_ne_zero ((map_one f).symm.trans h)
  by_contra! h
  apply prim.1 _ ht z
  intro x hx
  change f (x-z)=0
  rw [map_sub,show f z=i from hz,← h x hx,← map_natCast f,ZMod.natCast_zmod_val,sub_self]


private lemma unit_axis {p : ℕ} (hp : p.Prime) (d : p ∣ N) (x y : ZMod N) :
    (x-y).val.Coprime p ↔ (x.val:ZMod p)≠(y.val:ZMod p) := by
  let f := ZMod.castHom d (ZMod p)
  have link (z : ZMod N) : (z.val:ZMod p) = f z := by rw [← map_natCast f,ZMod.natCast_zmod_val]
  rw [Nat.coprime_comm,hp.coprime_iff_not_dvd,← ZMod.natCast_eq_zero_iff,link,link,link,
      map_sub,sub_eq_zero]

private lemma witness {q r E k : ℕ} (hq : q.Prime) (hr : r.Prime)
    (dq : q∣N) (dr : r∣N) (d : E∣(q*r)^k) (ne : S.Nonempty)
    (ps : IsPrimitive S) : ∃ z : ZMod N, E.Coprime z.val ∧ 0<nu S z := by
  obtain ⟨x,hx⟩ := ne
  obtain ⟨y,hy,yq⟩ := outside hq dq ps (x.val:ZMod q)
  obtain ⟨z,hz,zr⟩ := outside hr dr ps (x.val:ZMod r)
  have good (i j : ZMod N) (hi : i∈S) (hj : j∈S)
      (u : (i.val:ZMod q)≠(j.val:ZMod q)) (v : (i.val:ZMod r)≠(j.val:ZMod r)) :
      ∃ w : ZMod N, E.Coprime w.val ∧ 0<nu S w := by
    have a := (unit_axis hq dq i j).mpr u
    have b := (unit_axis hr dr i j).mpr v
    exact ⟨i-j,((a.mul_right b).pow_right k).symm.of_dvd_left d,
      card_pos.mpr ⟨(i,j),mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,rfl⟩⟩⟩
  by_cases a : (y.val:ZMod r)=(x.val:ZMod r)
  · by_cases b : (z.val:ZMod q)=(x.val:ZMod q)
    · exact good y z hy hz (by rwa [b]) (by rw [a];exact zr.symm)
    exact good z x hz hx b zr
  exact good y x hy hx yq a

theorem solve : ∀ (N : ℕ) [NeZero N], ∀ S T : Finset (ZMod N), IsFormallyDual S T → IsPrimitive S →
    (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) →
    (∀ x : ZMod N, let d := x.val.gcd N
      (∀ y : ZMod N, y.val.gcd N ∣ d → y.val.gcd N ≠ d → nu S y=0) →
      S.card*d^2 ∣ T.card^2*nu S x) →
    ∀ (q r E k D H : ℕ), q.Prime → r.Prime → q∣N → r∣N → 1<E → E∣(q*r)^k →
      E∣T.card → E.Coprime S.card → S.card.gcd (T.card^2)=D*H^2 → Squarefree D → E*N.totient<H*N := by
  intro N _ S T hd ps inv gain q r E k D H hq hr dq dr big de te es gd sf
  have sp := hd.1.card_pos
  have tp := hd.2.1.card_pos
  have hp : 0<H := by
    have h := Nat.gcd_pos_of_pos_left (T.card^2) sp
    rw [gd] at h
    exact Nat.pos_of_ne_zero (by intro a;rw [a,zero_pow (by decide : 2≠0),mul_zero] at h;omega)
  let A := univ.filter fun z : ZMod N => E.Coprime z.val ∧ 0<nu S z
  have ne : A.Nonempty := by
    obtain ⟨x,h⟩ := witness hq hr dq dr de hd.1 ps
    exact ⟨x,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  have eN := te.trans ((dvd_mul_left _ S.card).trans (card_mul_card_eq hd).dvd)
  let g (z : ZMod N) := z.val.gcd N
  obtain ⟨x,hx,mini⟩ := exists_min_image A g ne
  obtain ⟨_,cx,px⟩ := mem_filter.mp hx
  have gn : S.card*(g x)^2∣T.card^2*nu S x := by
    apply gain x
    intro y div neq
    by_contra! h
    have c : E.Coprime (g y) := (cx.of_dvd_right (Nat.gcd_dvd_left x.val N)).of_dvd_right div
    have cy : E.Coprime y.val := by
      rw [Nat.coprime_iff_gcd_eq_one]
      apply Nat.eq_one_of_dvd_one
      rw [← c.gcd_eq_one]
      exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (Nat.dvd_gcd (Nat.gcd_dvd_right _ _)
        ((Nat.gcd_dvd_left _ _).trans eN))
    have v := mini y (mem_filter.mpr ⟨mem_univ _,cy,Nat.pos_of_ne_zero h⟩)
    exact neq (le_antisymm (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (NeZero.pos N)) div) v)
  have gp : 0<g x := Nat.gcd_pos_of_pos_right _ (NeZero.pos N)
  have low := Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos hp tp) px)
    (lower sp tp gp te es (cx.of_dvd_right (Nat.gcd_dvd_left _ _)) gd sf gn)
  let B := univ.image fun u : (ZMod N)ˣ => ↑u*x
  have up : B.card*nu S x<S.card^2 := by
    apply lt_of_le_of_lt (orbit_bound E eN inv x cx)
    rw [pow_two,← card_product]
    apply card_lt_card
    refine ⟨filter_subset _ _,?_⟩
    obtain ⟨z,hz⟩ := hd.1
    intro subset
    have zz : (z,z) ∈ S ×ˢ S := mem_product.mpr ⟨hz,hz⟩
    have h : (z-z).val.Coprime E := (mem_filter.mp (subset zz)).2
    rw [sub_self,ZMod.val_zero,Nat.coprime_zero_left] at h
    exact big.ne' h
  apply Nat.lt_of_mul_lt_mul_left (a:=S.card)
  calc
    S.card*(E*N.totient) ≤ S.card*(E*(B.card*g x)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (orbit_size x))
    _ = B.card*(S.card*g x*E) := by ring
    _ ≤ B.card*(H*T.card*nu S x) := Nat.mul_le_mul_left _ low
    _ = H*T.card*(B.card*nu S x) := by ring
    _ < H*T.card*S.card^2 := Nat.mul_lt_mul_of_pos_left up (Nat.mul_pos hp tp)
    _ = S.card*(H*(S.card*T.card)) := by ring
    _ = S.card*(H*N) := congrArg (fun z => S.card*(H*z)) (card_mul_card_eq hd)

end DivisorLimit

theorem OMA.solution : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H3 := DivisorLimit.solve
