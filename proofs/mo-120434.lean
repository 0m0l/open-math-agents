import OMAStatements.S_mo_120434
import Mathlib

open OMA.S_mo_120434

namespace OMA.P_mo_120434

abbrev it (M : FrobMod) (n : ℕ) : M.carrier →+ M.carrier :=
  { toFun := M.frob^[n], map_zero' := by induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, map_zero],
    map_add' := by intro a b; induction n with
       | zero => rfl
       | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
           Function.iterate_succ_apply', ih, map_add] }

lemma it_succ (M : FrobMod) (n : ℕ) (x : M.carrier) :
    it M (n+1) x = M.frob (it M n x) := Function.iterate_succ_apply' _ _ _

abbrev nm (M : FrobMod) (n : ℕ) : M.carrier →+ M.carrier :=
  { toFun := frobNorm M n, map_zero' := by induction n with
    | zero => rfl
    | succ n ih => rw [frobNorm, ih]; change 0 + it M n 0 = 0; simp,
    map_add' := by intro a b; induction n with
       | zero => simp [frobNorm]
       | succ n ih =>
         simp only [frobNorm, ih]
         change _ + it M n (a+b) = _ + it M n a + (_ + it M n b)
         rw [map_add]; abel }

abbrev d (M : FrobMod) : M.carrier →+ M.carrier := M.frob - AddMonoidHom.id _

lemma d_eq (M : FrobMod) (x : M.carrier) : d M x = frobSubId M x := rfl

lemma telesc (M : FrobMod) (n : ℕ) (x : M.carrier) :
    d M (nm M n x) = it M n x - x := by
  induction n with
  | zero => change d M 0 = x-x; simp
  | succ n ih =>
    rw [it_succ]
    change d M (nm M n x + it M n x) = M.frob (it M n x) - x
    rw [map_add, ih]
    change _ + (M.frob (it M n x) - it M n x) = _
    abel

lemma nd (M : FrobMod) (n : ℕ) (x : M.carrier) :
    nm M n (d M x) = it M n x - x := by
  induction n with
  | zero => change 0 = x-x; simp
  | succ n ih =>
    rw [it_succ]
    change nm M n (d M x) + it M n (d M x) = M.frob (it M n x) - x
    rw [ih]
    change _ + it M n (M.frob x - x) = _
    rw [map_sub]
    have h : it M n (M.frob x) = M.frob (it M n x) := by
      change (M.frob^[n]) (M.frob x) = M.frob ((M.frob^[n]) x)
      rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
    rw [h]; abel

lemma period_mul (M : FrobMod) (p q : ℕ) (x : M.carrier) (h : it M p x = x) :
    it M (p*q) x = x := by
  induction q with
  | zero => rfl
  | succ q ih =>
    change (M.frob^[p]) x = x at h
    change (M.frob^[p*q]) x = x at ih
    change (M.frob^[p*(q+1)]) x = x
    rw [Nat.mul_succ, Function.iterate_add_apply, h, ih]

lemma norm_add (M : FrobMod) (p q : ℕ) (x : M.carrier) :
    nm M (p+q) x = nm M q x + nm M p (it M q x) := by
  induction p with
  | zero => change _ = _ + 0; simp
  | succ p ih =>
    rw [Nat.succ_add]
    change nm M (p+q) x + it M (p+q) x = nm M q x +
      (nm M p (it M q x) + it M p (it M q x))
    rw [ih]
    change _ + (M.frob^[p+q]) x = _
    rw [Function.iterate_add_apply]; abel

lemma norm_mul (M : FrobMod) (p q : ℕ) (x : M.carrier) (h : it M p x = x) :
    nm M (p*q) x = q • nm M p x := by
  induction q with
  | zero => change 0 = 0 • _; simp
  | succ q ih => rw [Nat.mul_succ, norm_add, h, ih, succ_nsmul, add_comm]

abbrev q (M : FrobMod) : M.carrier →+ Coinvar M :=
  { toFun := Quotient.mk (coinvarSetoid M), map_zero' := rfl, map_add' := fun _ _ => rfl }

lemma qe (M : FrobMod) (x y : M.carrier) :
    q M x = q M y ↔ ∃ z, x-y = d M z := Quotient.eq

abbrev coc (M : FrobMod) (x : M.carrier) : Prop :=
  ∃ n : ℕ, 0 < n ∧ it M n x = x ∧ nm M n x = 0

lemma coc_iff (M : FrobMod) (x : M.carrier) :
    coc M x ↔ ∃ n : ℕ, 0 < n ∧ n • q M x = 0 := by
  constructor
  · intro h
    exact (contH1ToCoinvarTors M (Quotient.mk _ ⟨x,h⟩)).2
  · rintro ⟨n, hn, h⟩
    rw [← map_nsmul] at h
    change q M (n • x) = q M 0 at h
    obtain ⟨z,hz⟩ := (qe M _ _).mp h
    rw [sub_zero] at hz
    obtain ⟨p,hp,hx⟩ := M.discrete x
    obtain ⟨r,hr,hz'⟩ := M.discrete z
    have hx' := period_mul M p r x hx
    have hz'' : it M (p*r) z = z := by
      rw [Nat.mul_comm]; exact period_mul M r p z hz'
    refine ⟨p*r*n, Nat.mul_pos (Nat.mul_pos hp hr) hn,
      period_mul M _ _ _ hx', ?_⟩
    rw [norm_mul M _ _ _ hx', ← map_nsmul, hz, nd, hz'', sub_self]

lemma coc_d (M : FrobMod) (x : M.carrier) : coc M (d M x) := by
  apply (coc_iff M _).mpr
  refine ⟨1, Nat.one_pos, ?_⟩
  rw [one_nsmul]
  change q M (d M x) = q M 0
  exact (qe M _ _).mpr ⟨x, sub_zero _⟩

lemma coc_sub {M : FrobMod} {x y : M.carrier} (hx : coc M x) (hy : coc M y) :
    coc M (x-y) := by
  obtain ⟨n,hn,hx⟩ := (coc_iff M _).mp hx
  obtain ⟨m,hm,hy⟩ := (coc_iff M _).mp hy
  apply (coc_iff M _).mpr
  refine ⟨n*m, Nat.mul_pos hn hm, ?_⟩
  rw [map_sub, nsmul_sub, mul_nsmul, hx, mul_nsmul', hy, smul_zero, smul_zero, sub_self]

abbrev cls (M : FrobMod) (x : M.carrier) (h : coc M x) : ContH1 M :=
  Quotient.mk _ ⟨x,h⟩

lemma ce (M : FrobMod) (x y : M.carrier) (hx : coc M x) (hy : coc M y) :
    cls M x hx = cls M y hy ↔ ∃ z, x-y = d M z := Quotient.eq

lemma cz (M : FrobMod) (x : M.carrier) (hx : coc M x) :
    cls M x hx = contH1Zero M ↔ ∃ z, x = d M z := by
  change (cls M x hx = cls M 0 _) ↔ _
  rw [ce, sub_zero]

lemma eval_bij (M : FrobMod) : Function.Bijective (contH1ToCoinvarTors M) := by
  constructor
  · intro a b
    induction a using Quotient.ind with | _ a =>
    induction b using Quotient.ind with | _ b =>
    intro h
    have hq : q M a.1 = q M b.1 := congrArg Subtype.val h
    exact Quotient.sound ((qe M _ _).mp hq)
  · intro c
    obtain ⟨c,hc⟩ := c
    induction c using Quotient.ind with | _ x =>
    exact ⟨cls M x ((coc_iff M x).mpr hc), Subtype.ext rfl⟩

lemma map_d {A B : FrobMod} (f : FrobHom A B) (x : A.carrier) :
    f.toAddHom (d A x) = d B (f.toAddHom x) := by
  change f.toAddHom (A.frob x - x) = B.frob (f.toAddHom x) - f.toAddHom x
  rw [map_sub, f.comm_frob]

lemma map_it {A B : FrobMod} (f : FrobHom A B) (n : ℕ) (x : A.carrier) :
    f.toAddHom (it A n x) = it B n (f.toAddHom x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [it_succ, it_succ]
    rw [f.comm_frob, ih]

lemma map_nm {A B : FrobMod} (f : FrobHom A B) (n : ℕ) (x : A.carrier) :
    f.toAddHom (nm A n x) = nm B n (f.toAddHom x) := by
  induction n with
  | zero => exact map_zero _
  | succ n ih =>
    change f.toAddHom (nm A n x + it A n x) = nm B n (f.toAddHom x) + it B n (f.toAddHom x)
    rw [map_add, ih, map_it]

lemma coc_lift {A B : FrobMod} (f : FrobHom A B) (hf : Function.Injective f.toAddHom)
    (a : A.carrier) (h : coc B (f.toAddHom a)) : coc A a := by
  obtain ⟨n,hn,hf',hz⟩ := h
  refine ⟨n,hn,hf ?_,hf ?_⟩
  · rwa [map_it]
  · rwa [map_nm, map_zero]

end OMA.P_mo_120434

open OMA.P_mo_120434

namespace OMA.P_mo_120434

lemma map_cls {A B : FrobMod} (f : FrobHom A B) (x : A.carrier) (h : coc A x) :
    ∃ h' : coc B (f.toAddHom x), contH1Map f (cls A x h) = cls B (f.toAddHom x) h' := by
  obtain ⟨n,hn,hfix,hzero⟩ := h
  refine ⟨⟨n,hn,?_,?_⟩,rfl⟩
  · rw [← map_it, hfix]
  · rw [← map_nm, hzero, map_zero]

lemma map_zero_cls {A B : FrobMod} (f : FrobHom A B) :
    contH1Map f (contH1Zero A) = contH1Zero B := by
  change cls B (f.toAddHom 0) _ = contH1Zero B
  apply (cz B _ _).mpr
  exact ⟨0, by simp⟩

lemma dfix (M : FrobMod) (x : M.carrier) : d M x = 0 ↔ M.frob x = x := sub_eq_zero

lemma exact_seq (A B C : FrobMod) (ι : FrobHom A B) (π : FrobHom B C)
    (h : ShortExactFrob ι π) :
    ∃ δ : FrobH0 C → ContH1 A,
        Function.Injective (frobH0Map ι) ∧
        (∀ y : FrobH0 B, (frobH0Map π y).1 = 0 ↔ ∃ x : FrobH0 A, frobH0Map ι x = y) ∧
        (∀ z : FrobH0 C, δ z = contH1Zero A ↔ ∃ y : FrobH0 B, frobH0Map π y = z) ∧
        (∀ a : ContH1 A, contH1Map ι a = contH1Zero B ↔ ∃ z : FrobH0 C, δ z = a) ∧
        (∀ b : ContH1 B, contH1Map π b = contH1Zero C ↔ ∃ a : ContH1 A, contH1Map ι a = b) ∧
        (IsTorsionCoinvar A → Function.Surjective (contH1Map π)) := by
  classical
  have comp0 (x : A.carrier) : π.toAddHom (ι.toAddHom x) = 0 :=
    (h.exact _).mpr ⟨x,rfl⟩
  choose p hp using h.surj
  have da (z : FrobH0 C) : π.toAddHom (d B (p z.1)) = 0 := by
    rw [map_d, hp, (dfix C _).mpr z.2]
  choose t ht using fun z : FrobH0 C => (h.exact _).mp (da z)
  have hc (z : FrobH0 C) : coc A (t z) := by
    apply coc_lift ι h.inj
    rw [ht]; exact coc_d B _
  let δ (z : FrobH0 C) := cls A (t z) (hc z)
  refine ⟨δ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y he
    apply Subtype.ext; exact h.inj (congrArg Subtype.val he)
  · intro y
    change π.toAddHom y.1 = 0 ↔ _
    constructor
    · intro hy
      obtain ⟨x,hx⟩ := (h.exact _).mp hy
      refine ⟨⟨x,h.inj ?_⟩,Subtype.ext hx⟩
      rw [ι.comm_frob,hx,y.2]
    · rintro ⟨x,rfl⟩
      exact comp0 x.1
  · intro z
    change cls A (t z) _ = contH1Zero A ↔ _
    rw [cz]
    constructor
    · rintro ⟨a,ha⟩
      have hd : d B (p z.1 - ι.toAddHom a) = 0 := by
        rw [map_sub, ← map_d, ← ha, ht, sub_self]
      refine ⟨⟨_,(dfix B _).mp hd⟩,Subtype.ext ?_⟩
      change π.toAddHom (p z.1 - ι.toAddHom a) = z.1
      rw [map_sub,hp,comp0,sub_zero]
    · rintro ⟨y,hy⟩
      have hy' : π.toAddHom y.1 = z.1 := congrArg Subtype.val hy
      have hz : π.toAddHom (p z.1-y.1) = 0 := by rw [map_sub,hp,hy',sub_self]
      obtain ⟨a,ha⟩ := (h.exact _).mp hz
      refine ⟨a,h.inj ?_⟩
      rw [ht,map_d,ha,map_sub,(dfix B _).mpr y.2,sub_zero]
  · intro a
    induction a using Quotient.ind with | _ a =>
    obtain ⟨x,hx⟩ := a
    change contH1Map ι (cls A x hx) = _ ↔ _
    obtain ⟨hx',he⟩ := map_cls ι x hx
    rw [he,cz]
    constructor
    · rintro ⟨b,hb⟩
      have hz : d C (π.toAddHom b) = 0 := by
        rw [← map_d,← hb,comp0]
      let z : FrobH0 C := ⟨π.toAddHom b,(dfix C _).mp hz⟩
      refine ⟨z,(ce A _ _ _ _).mpr ?_⟩
      have hk : π.toAddHom (p z.1-b) = 0 := by
        rw [map_sub,hp]; exact sub_self _
      obtain ⟨a,ha⟩ := (h.exact _).mp hk
      refine ⟨a,h.inj ?_⟩
      rw [map_sub,ht,hb,map_d,ha,map_sub]
    · rintro ⟨z,hz⟩
      change cls A (t z) _ = cls A x hx at hz
      obtain ⟨a,ha⟩ := (ce A _ _ _ _).mp hz
      have hh := congrArg ι.toAddHom ha
      rw [map_sub,ht,map_d] at hh
      refine ⟨p z.1 - ι.toAddHom a, ?_⟩
      rw [map_sub]; rw [sub_eq_iff_eq_add] at hh; rw [hh]; abel
  · intro b
    induction b using Quotient.ind with | _ b =>
    obtain ⟨x,hx⟩ := b
    change contH1Map π (cls B x hx) = _ ↔ _
    obtain ⟨hx',he⟩ := map_cls π x hx
    rw [he,cz]
    constructor
    · rintro ⟨c,hc'⟩
      have hh : π.toAddHom (x-d B (p c)) = 0 := by
        rw [map_sub,map_d,hp,hc',sub_self]
      obtain ⟨a,ha⟩ := (h.exact _).mp hh
      have hac : coc A a := coc_lift ι h.inj a (by rw [ha]; exact coc_sub hx (coc_d B (p c)))
      obtain ⟨_,he'⟩ := map_cls ι a hac
      refine ⟨cls A a hac,he'.trans ((ce B _ _ _ _).mpr ⟨-p c,?_⟩)⟩
      rw [ha,map_neg]; abel
    · rintro ⟨a,ha⟩
      induction a using Quotient.ind with | _ a =>
      obtain ⟨a,hac⟩ := a
      change contH1Map ι (cls A a hac) = cls B x hx at ha
      obtain ⟨_,he'⟩ := map_cls ι a hac
      rw [he',ce] at ha
      obtain ⟨b,hb⟩ := ha
      have hh := congrArg π.toAddHom hb
      rw [map_sub,comp0,zero_sub,map_d] at hh
      exact ⟨-π.toAddHom b,by rw [map_neg,← hh,neg_neg]⟩
  · intro htors c
    induction c using Quotient.ind with | _ c =>
    obtain ⟨x,hx⟩ := c
    obtain ⟨n,hn,hfix,hzero⟩ := hx
    let b := p x
    have hh : π.toAddHom (nm B n b) = 0 := by
      rw [map_nm,hp]
      exact hzero
    obtain ⟨a,ha⟩ := (h.exact _).mp hh
    obtain ⟨m,hm,htm⟩ := htors (q A a)
    rw [← map_nsmul] at htm
    change q A (m • a) = q A 0 at htm
    obtain ⟨u,hu⟩ := (qe A _ _).mp htm
    rw [sub_zero] at hu
    have hh' := congrArg ι.toAddHom hu
    rw [map_nsmul,ha,map_d] at hh'
    have hnorm (k : ℕ) : q B (nm B k b) = k • q B b := by
      induction k with
      | zero => change q B 0 = 0 • q B b; simp
      | succ k ih =>
        change q B (nm B k b + it B k b) = (k+1) • q B b
        rw [map_add,ih,succ_nsmul]
        congr 1
        exact (qe B _ _).mpr ⟨nm B k b,(telesc B k b).symm⟩
    have hbc : coc B b := by
      apply (coc_iff B _).mpr
      refine ⟨n*m,Nat.mul_pos hn hm,?_⟩
      rw [mul_nsmul, ← hnorm, ← map_nsmul,hh']
      exact (qe B _ _).mpr ⟨_,sub_zero _⟩
    obtain ⟨_,he⟩ := map_cls π b hbc
    exact ⟨cls B b hbc,he.trans (by change cls C (π.toAddHom (p x)) _ = cls C x _; apply (ce C _ _ _ _).mpr; rw [hp,sub_self]; exact ⟨0,(map_zero (d C)).symm⟩)⟩

end OMA.P_mo_120434

namespace OMA.P_mo_120434

lemma list_period {I : Type*} (M : I → FrobMod) (x : ∀ v, (M v).carrier) (S : List I) :
    ∃ n : ℕ, 0 < n ∧ ∀ v ∈ S, it (M v) n (x v) = x v := by
  induction S with
  | nil => exact ⟨1,Nat.one_pos,by simp⟩
  | cons a S ih =>
    obtain ⟨p,hp,hpa⟩ := (M a).discrete (x a)
    obtain ⟨r,hr,hrS⟩ := ih
    refine ⟨p*r,Nat.mul_pos hp hr,?_⟩
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact period_mul _ _ _ _ hpa
    · rw [Nat.mul_comm]; exact period_mul _ _ _ _ (hrS v hv)

lemma combine_period {I : Type*} (M : I → FrobMod) (x : ∀ v, (M v).carrier) (S : List I)
    (n : ℕ) (hn : 0 < n) (hx : ∀ v ∉ S, it (M v) n (x v) = x v) :
    ∃ p : ℕ, 0 < p ∧ ∀ v, it (M v) p (x v) = x v := by
  classical
  obtain ⟨r,hr,hrS⟩ := list_period M x S
  refine ⟨n*r,Nat.mul_pos hn hr,?_⟩
  intro v
  by_cases hv : v ∈ S
  · rw [Nat.mul_comm]; exact period_mul _ _ _ _ (hrS v hv)
  · exact period_mul _ _ _ _ (hx v hv)

lemma it_mem {M : FrobMod} (U : IntegralSub M) (n : ℕ) (x : M.carrier) (hx : U.mem x) :
    U.mem (it M n x) := by
  induction n with
  | zero => exact hx
  | succ n ih => rw [it_succ]; exact U.frob_mem ih

lemma it_d (M : FrobMod) (n : ℕ) (z : M.carrier) :
    it M n (d M z) = d M (it M n z) := by
  change it M n (M.frob z-z) = M.frob (it M n z)-it M n z
  rw [map_sub, ← it_succ]
  rfl

lemma period_preimage (M : FrobMod) (U : IntegralSub M) (E n : ℕ)
    (hE : ∀ w, U.mem w → M.frob w = w → E • w = 0)
    (z : M.carrier) (hz : U.mem z) (h : it M n (d M z) = d M z) :
    it M (n*E) z = z := by
  let w := it M n z - z
  have hw : d M w = 0 := by
    change d M (it M n z - z) = 0
    rw [map_sub,← it_d,h,sub_self]
  have hwf : M.frob w = w := sub_eq_zero.mp hw
  have hwE := hE w (by
    change U.mem (it M n z - z)
    rw [sub_eq_add_neg]
    exact U.add_mem (it_mem U n z hz) (U.neg_mem hz)) hwf
  have hrep (k : ℕ) : it M (n*k) z = z + k • w := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ]
      change (M.frob^[n*k+n]) z = _
      rw [Function.iterate_add_apply]
      change it M (n*k) (it M n z) = _
      have hzw : it M n z = z + w := by dsimp [w]; abel
      rw [hzw,map_add,ih]
      have hfix : it M (n*k) w = w := Function.iterate_fixed hwf _
      rw [hfix,succ_nsmul]; abel
  rw [hrep,hwE,add_zero]

lemma rp_bij {I : Type*} (M : I → FrobMod) (U : ∀ v, IntegralSub (M v))
    (hLang : ∀ v, HasLangSurj (U v)) (E : ℕ) (hE : 0 < E)
    (hfix : ∀ v w, (U v).mem w → (M v).frob w = w → E • w = 0) :
    Function.Bijective (restrictedCoinvarProj M U hLang) := by
  classical
  constructor
  · intro a b
    induction a using Quotient.ind with | _ a =>
    induction b using Quotient.ind with | _ b =>
    intro h
    let R := RestrictedProd M U
    let x : R.carrier := a-b
    have hl (v : I) : ∃ z, x.1 v = d (M v) z := by
      have he : q (M v) (a.1 v) = q (M v) (b.1 v) :=
        congrFun (congrArg Subtype.val h) v
      obtain ⟨z,hz⟩ := (qe (M v) _ _).mp he
      exact ⟨z,by change a.1 v + -b.1 v = _; rwa [← sub_eq_add_neg]⟩
    obtain ⟨S,hS⟩ := x.2.1
    obtain ⟨n,hn,hx⟩ := x.2.2
    have hz (v : I) : ∃ z, x.1 v = d (M v) z ∧ (v ∉ S → (U v).mem z) := by
      by_cases hv : v ∈ S
      · obtain ⟨z,hz⟩ := hl v
        exact ⟨z,hz,by simp [hv]⟩
      · obtain ⟨z,hz,hz'⟩ := hLang v _ (hS v hv)
        exact ⟨z,hz'.symm,fun _ => hz⟩
    choose z hzd hzu using hz
    have hzper : ∀ v ∉ S, it (M v) (n*E) (z v) = z v := by
      intro v hv
      apply period_preimage _ _ _ _ (hfix v) _ (hzu v hv)
      rw [← hzd]; exact hx v
    let y : R.carrier := ⟨z,⟨S,hzu⟩,combine_period M z S (n*E) (Nat.mul_pos hn hE) hzper⟩
    apply (qe R a b).mpr
    refine ⟨y,Subtype.ext (funext fun v => ?_)⟩
    change x.1 v = (M v).frob (z v) + -(z v)
    rw [← sub_eq_add_neg]
    exact hzd v
  · intro c
    obtain ⟨S,hS⟩ := c.2
    have hx (v : I) : ∃ x : (M v).carrier, q (M v) x = c.1 v ∧ (v ∉ S → x = 0) := by
      by_cases hv : v ∈ S
      · obtain ⟨x,hx⟩ := Quotient.exists_rep (c.1 v)
        exact ⟨x,hx,by simp [hv]⟩
      · exact ⟨0,(hS v hv).symm,fun _ => rfl⟩
    choose x hxc hx0 using hx
    have hxp : ∀ v ∉ S, it (M v) 1 (x v) = x v := by
      intro v hv; rw [hx0 v hv,map_zero]
    let y : RestrictedProdCarrier M U :=
      ⟨x,⟨S,fun v hv => hx0 v hv ▸ (U v).zero_mem⟩,
        combine_period M x S 1 Nat.one_pos hxp⟩
    exact ⟨q (RestrictedProd M U) y,Subtype.ext (funext hxc)⟩

abbrev rp_eval {I : Type*} (M : I → FrobMod) (U : ∀ v, IntegralSub (M v)) (v : I) :
    FrobHom (RestrictedProd M U) (M v) :=
  { toAddHom := { toFun := fun x => x.1 v, map_zero' := rfl, map_add' := fun _ _ => rfl }, comm_frob := fun _ => rfl }

lemma rp_vanish {I : Type*} (M : I → FrobMod) (U : ∀ v, IntegralSub (M v))
    (hLang : ∀ v, HasLangSurj (U v))
    (hbij : Function.Injective (restrictedCoinvarProj M U hLang))
    (hlocal : ∀ v : I, ∀ c : ContH1 (M v), c = contH1Zero (M v)) :
    ∀ c : ContH1 (RestrictedProd M U), c = contH1Zero (RestrictedProd M U) := by
  intro c
  induction c using Quotient.ind with | _ a =>
  obtain ⟨a,ha⟩ := a
  let R := RestrictedProd M U
  change cls R a ha = contH1Zero R
  have hq : q R a = q R 0 := by
    apply hbij
    apply Subtype.ext; funext v
    obtain ⟨h,he⟩ := map_cls (rp_eval M U v) a ha
    have hz := (cz (M v) _ h).mp (hlocal v _)
    obtain ⟨z,hz⟩ := hz
    apply (qe (M v) _ _).mpr
    exact ⟨z,by change a.1 v - 0 = _; rwa [sub_zero]⟩
  obtain ⟨z,hz⟩ := (qe R _ _).mp hq
  exact (cz R _ _).mpr ⟨z,by simpa using hz⟩

lemma zmod_case (m : ℕ) (hm : 2 ≤ m) :
    ShortExactFrob (diagZModHom m) (diffZModHom m) ∧
      ∃ c : ContH1 (constZModFrob m), c ≠ contH1Zero (constZModFrob m) := by
  constructor
  · constructor
    · intro x y h; exact congrArg Prod.fst h
    · intro y
      change y.2-y.1 = 0 ↔ ∃ x : ZMod m, (x,x) = y
      constructor
      · intro h; exact ⟨y.1,Prod.ext rfl (sub_eq_zero.mp h).symm⟩
      · rintro ⟨x,rfl⟩; exact sub_self _
    · intro x
      exact ⟨(0,x),sub_zero x⟩
  · let R := constZModFrob m
    let a : R.carrier := (1 : ZMod m)
    have hc : coc R a := by
      apply (coc_iff R _).mpr
      refine ⟨m,by omega,?_⟩
      rw [← map_nsmul]
      have hz : m • a = 0 := by
        change m • (1 : ZMod m) = 0
        rw [nsmul_eq_mul, mul_one, ZMod.natCast_self]
      rw [hz,map_zero]
    refine ⟨cls R a hc,fun h => ?_⟩
    obtain ⟨z,hz⟩ := (cz R _ _).mp h
    change (1 : ZMod m) = z-z at hz
    rw [sub_self] at hz
    letI : Fact (1 < m) := ⟨by omega⟩
    exact (one_ne_zero : (1 : ZMod m) ≠ 0) hz

end OMA.P_mo_120434

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_120434.main := by
  refine ⟨eval_bij,exact_seq,?_,zmod_case⟩
  intro I M U hLang h
  obtain ⟨E,hE,hfix⟩ := h
  have hb := rp_bij M U hLang E hE hfix
  refine ⟨hb,?_⟩
  intro A C ι π h ht hl c
  obtain ⟨δ,_,_,_,_,_,hs⟩ := exact_seq A (RestrictedProd M U) C ι π h
  obtain ⟨b,hb'⟩ := hs ht c
  rw [← hb',rp_vanish M U hLang hb.1 hl b,map_zero_cls]
