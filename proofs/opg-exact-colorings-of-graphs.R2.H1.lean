-- Credit: @tharunekam

import OMAReductions.R_opg_exact_colorings_of_graphs_R2
import Mathlib

open scoped Sym2
open Finset
open OMA.S_opg_exact_colorings_of_graphs
open OMA.R_opg_exact_colorings_of_graphs_R2
namespace OMA.R_opg_exact_colorings_of_graphs_R2_H1_R1

lemma pal_mem {V C : Type*} [DecidableEq V] [DecidableEq C] (edge : V → V → C)
    (d k : C) (U : Finset V) :
    k ∈ insert d (((U ×ˢ U).filter fun p => p.1 ≠ p.2).image fun p => edge p.1 p.2) ↔
      k=d ∨ ∃ u∈U, ∃ v∈U, u≠v ∧ edge u v=k := by
  simp only [mem_insert,mem_image,mem_filter,mem_product,Prod.exists]
  aesop

lemma transfer {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    {c m : ℕ} (hn : Fintype.card V ≤ 2*c) (hc : Fintype.card C=c)
    (edge : Option V → Option V → C) (sym : ∀ i j, edge i j=edge j i)
    (valid :
      let pal := fun U : Finset (Option V) =>
        insert (edge none none) (((U ×ˢ U).filter fun p => p.1 ≠ p.2).image fun p => edge p.1 p.2)
      pal univ=univ ∧ ∀ U, none∈U → (pal U).card≠m) :
    ∃ n ≤ 2*c, ∃ code : Sym2 (Option (Fin n)) → Fin c,
      let color := fun U : Finset (Option (Fin n)) => insert (code s(none,none))
        (((U ×ˢ U).filter fun p => p.1 ≠ p.2).image fun p => code s(p.1,p.2))
      color univ=univ ∧ ∀ U, none∈U → (color U).card≠m := by
  classical
  let t := (Fintype.equivFin V).symm.optionCongr
  let f := Fintype.equivFinOfCardEq hc
  let code := Sym2.lift ⟨fun i j => f (edge (t i) (t j)), fun i j => congrArg f (sym _ _)⟩
  let pal := fun U : Finset (Option V) => insert (edge none none)
    (((U ×ˢ U).filter fun p => p.1≠p.2).image fun p => edge p.1 p.2)
  let pal' := fun U : Finset (Option (Fin (Fintype.card V))) => insert (code s(none,none))
    (((U ×ˢ U).filter fun p => p.1≠p.2).image fun p => code s(p.1,p.2))
  have tt : t none=none := rfl
  have co (U) : pal' U = (pal (U.image t)).image f := by
    ext k
    change k∈insert _ _ ↔ k∈(pal _).image f
    rw [pal_mem (fun u v => code s(u,v)),mem_image]
    simp only [pal,pal_mem,mem_image]
    change (k=f (edge none none) ∨ ∃ u∈U, ∃ v∈U, u≠v ∧ f (edge (t u) (t v))=k) ↔ _
    constructor
    · rintro (rfl|⟨u,hu,v,hv,hn,hk⟩)
      · exact ⟨_,Or.inl rfl,rfl⟩
      · exact ⟨_,Or.inr ⟨_,⟨u,hu,rfl⟩,_,⟨v,hv,rfl⟩,t.injective.ne hn,rfl⟩,hk⟩
    · rintro ⟨k',h,rfl⟩
      rcases h with rfl|⟨u,⟨i,hi,rfl⟩,v,⟨j,hj,rfl⟩,hne,hk⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨i,hi,j,hj,fun e => hne (congrArg t e),congrArg f hk⟩
  change pal univ=univ ∧ ∀ U, none∈U → (pal U).card≠m at valid
  refine ⟨Fintype.card V,hn,code,?_,?_⟩
  · change pal' univ=univ
    rw [co,Finset.image_univ_equiv,valid.1,Finset.image_univ_equiv]
  · intro U hU
    change (pal' U).card ≠ m
    rw [co,card_image_of_injective _ f.injective]
    apply valid.2
    exact tt ▸ mem_image_of_mem t hU

theorem twoSides {a b r s c m : ℕ} (hn : a+b≤2*c) (hc : c=a*b+(r+s)+1)
    (left : Fin a → Option (Fin r)) (right : Fin b → Option (Fin s))
    (lf : (univ.image left).eraseNone=univ) (rf : (univ.image right).eraseNone=univ)
    (ok : ∀ (S : Finset (Fin a)) (T : Finset (Fin b)),
      S.card*T.card+((S.image left).eraseNone.card+(T.image right).eraseNone.card)+1 ≠ m) :
    ∃ n ≤ 2*c, ∃ code : Sym2 (Option (Fin n)) → Fin c,
      let color := fun U : Finset (Option (Fin n)) => insert (code s(none,none))
        (((U ×ˢ U).filter fun p => p.1 ≠ p.2).image fun p => code s(p.1,p.2))
      color univ=univ ∧ ∀ U, none∈U → (color U).card≠m := by
  classical
  let leftColor (i : Fin a) : Option ((Fin a × Fin b) ⊕ (Fin r ⊕ Fin s)) :=
    (left i).map (fun z => .inr (.inl z))
  let rightColor (j : Fin b) : Option ((Fin a × Fin b) ⊕ (Fin r ⊕ Fin s)) :=
    (right j).map (fun z => .inr (.inr z))
  let edge : Option (Fin a ⊕ Fin b) → Option (Fin a ⊕ Fin b) →
      Option ((Fin a × Fin b) ⊕ (Fin r ⊕ Fin s))
    | some (.inl i),some (.inr j) => some (.inl (i,j))
    | some (.inr j),some (.inl i) => some (.inl (i,j))
    | none,some (.inl i) | some (.inl i),none => leftColor i
    | none,some (.inr j) | some (.inr j),none => rightColor j
    | _,_ => none
  have sym (i j) : edge i j=edge j i := by
    rcases i with _|(i|i) <;> rcases j with _|(j|j) <;> rfl
  apply transfer (V:=Fin a ⊕ Fin b) (by simpa using hn) (by simpa using hc.symm) edge sym
  let pal := fun U : Finset (Option (Fin a ⊕ Fin b)) =>
    insert (edge none none) (((U ×ˢ U).filter fun p => p.1 ≠ p.2).image fun p => edge p.1 p.2)
  let L := fun U : Finset (Option (Fin a ⊕ Fin b)) => univ.filter fun i : Fin a => some (.inl i)∈U
  let R := fun U : Finset (Option (Fin a ⊕ Fin b)) => univ.filter fun j : Fin b => some (.inr j)∈U
  let G := fun U : Finset (Option (Fin a ⊕ Fin b)) => ((L U ×ˢ R U).disjSum
    (((L U).image left).eraseNone.disjSum (((R U).image right).eraseNone))).insertNone
  have colors (U : Finset (Option (Fin a ⊕ Fin b))) (hU : none∈U) : pal U = G U := by
    ext k
    change k∈insert _ _ ↔ k∈G U
    rw [pal_mem edge]
    constructor
    · rintro (rfl|⟨u,hu,v,hv,_,rfl⟩)
      · exact none_mem_insertNone
      · have sl (i : Fin a) (hi : some (.inl i : Fin a ⊕ Fin b)∈U) : leftColor i∈G U := by
          cases h : left i with
          | none => simpa only [leftColor,h,Option.map_none] using (none_mem_insertNone (s:=_))
          | some z =>
            simp only [leftColor,h,Option.map_some,G,some_mem_insertNone,inr_mem_disjSum,
              inl_mem_disjSum,mem_eraseNone,mem_image]
            exact ⟨i,by simpa [L] using hi,h⟩
        have sr (j : Fin b) (hj : some (.inr j : Fin a ⊕ Fin b)∈U) : rightColor j∈G U := by
          cases h : right j with
          | none => simpa only [rightColor,h,Option.map_none] using (none_mem_insertNone (s:=_))
          | some z =>
            simp only [rightColor,h,Option.map_some,G,some_mem_insertNone,inr_mem_disjSum,mem_eraseNone,mem_image]
            exact ⟨j,by simpa [R] using hj,h⟩
        have cross (i : Fin a) (j : Fin b) (hi : some (.inl i : Fin a ⊕ Fin b)∈U) (hj : some (.inr j : Fin a ⊕ Fin b)∈U) :
            some (Sum.inl (i,j))∈G U := by simp [G,L,R,hi,hj]
        rcases u with _|(i|j) <;> rcases v with _|(i'|j') <;>
          first | exact none_mem_insertNone | exact sl _ hu | exact sl _ hv | exact sr _ hu | exact sr _ hv
                | exact cross _ _ hu hv | exact cross _ _ hv hu
    · intro h
      rcases k with _|(⟨i,j⟩|(q|q))
      · exact Or.inl rfl
      · obtain ⟨hi,hj⟩ : some (.inl i : Fin a ⊕ Fin b)∈U ∧ some (.inr j : Fin a ⊕ Fin b)∈U := by
          simpa only [G,some_mem_insertNone,inl_mem_disjSum,mem_product,L,R,mem_filter,mem_univ,true_and] using h
        exact Or.inr ⟨_,hi,_,hj,by simp,rfl⟩
      · simp only [G,some_mem_insertNone,inr_mem_disjSum,inl_mem_disjSum,mem_eraseNone,
          mem_image,L,mem_filter,mem_univ,true_and] at h
        obtain ⟨i,hi,e⟩ := h
        exact Or.inr ⟨none,hU,_,hi,by simp,by simp [edge,leftColor,e]⟩
      · simp only [G,some_mem_insertNone,inr_mem_disjSum,mem_eraseNone,
          mem_image,R,mem_filter,mem_univ,true_and] at h
        obtain ⟨j,hj,e⟩ := h
        exact Or.inr ⟨none,hU,_,hj,by simp,by simp [edge,rightColor,e]⟩
  change pal univ=univ ∧ ∀ U, none∈U → (pal U).card≠m
  constructor
  · rw [colors _ (mem_univ _)]
    have l : L univ=univ := by simp [L]
    have rr : R univ=univ := by simp [R]
    change (((L univ ×ˢ R univ).disjSum _).insertNone)=univ
    simp [l,rr,lf,rf]
    ext v; rcases v with _|v <;> simp
  · intro U hU
    rw [colors U hU]
    simp only [G,card_insertNone,card_disjSum,card_product]
    exact ok _ _

theorem sideLabels {d r : ℕ} (hr : r ≤ d) (all : Bool) (single : all=true → r=1) :
    ∃ f : Fin d → Option (Fin r),
      (univ.image f).eraseNone=univ ∧ ∀ S : Finset (Fin d),
        let i := S.card
        let u := (S.image f).eraseNone.card
        if all then u=(if i=0 then 0 else 1)
        else u ≤ i ∧ u ≤ r ∧ i+r ≤ d+u := by
  classical
  cases all with
  | true =>
    obtain rfl := single rfl
    let nz : NeZero d := ⟨by omega⟩
    refine ⟨fun _ => some 0,?_,?_⟩
    · ext j; simp only [mem_eraseNone,mem_image,mem_univ,true_and,iff_true]
      exact ⟨0,congrArg some (Subsingleton.elim _ _)⟩
    · intro S
      by_cases e : S=∅
      · subst S; simp
      · have h := Finset.nonempty_iff_ne_empty.mpr e
        have hi : (S.image fun _ => some (0:Fin 1))={some 0} := Finset.image_const h _
        have only : ({some (0:Fin 1)} : Finset (Option (Fin 1))).eraseNone={0} := by
          ext v; simp [mem_eraseNone]
        simp [hi,only,e]
  | false =>
    let f (j : Fin d) : Option (Fin r) := if h:j.val < r then some ⟨j.val,h⟩ else none
    have ee (S : Finset (Fin d)) : (S.image f).eraseNone=univ.filter (fun j : Fin r => Fin.castLE hr j ∈ S) := by
      ext j
      simp only [mem_eraseNone,mem_image,mem_filter,mem_univ,true_and]
      constructor
      · rintro ⟨i,hi,e⟩
        by_cases h : i.val < r
        · simp only [f,dif_pos h,Option.some.injEq] at e
          have ci : Fin.castLE hr j=i := Fin.ext (congrArg Fin.val e).symm
          exact ci ▸ hi
        · simp [f,h] at e
      · intro hj
        refine ⟨Fin.castLE hr j,hj,?_⟩
        simp [f,j.isLt]
    have emb (A : Finset (Fin r)) (B : Finset (Fin d))
        (incl : ∀ j∈A, Fin.castLE hr j∈B) : A.card ≤ B.card := by
      have inj : Function.Injective (Fin.castLE hr) := fun i j h => Fin.ext (congrArg (fun t : Fin d => t.val) h)
      rw [← Finset.card_image_of_injective A inj]
      apply card_le_card
      rintro z hz; obtain ⟨v,hv,rfl⟩ := mem_image.mp hz; exact incl _ hv
    refine ⟨f,?_,?_⟩
    · rw [ee]; simp
    · intro S
      simp only [Bool.false_eq_true,if_false]
      let K := (S.image f).eraseNone
      have keep : K.card ≤ S.card := by
        apply emb; intro z h; simpa [K,ee] using h
      have drop : Kᶜ.card ≤ Sᶜ.card := by
        apply emb; intro z h; simpa [K,ee] using h
      have kr : K.card ≤ r := by simpa using K.card_le_univ
      have ktotal := Finset.card_add_card_compl K
      have stotal := Finset.card_add_card_compl S
      simp only [Fintype.card_fin] at ktotal stotal
      exact ⟨keep,kr,by dsimp only [K] at *; omega⟩

theorem required {c m : ℕ} (hp : P c m) :
  let possible := fun (q : Bool) (n k i u : ℕ) =>
    if q then u = (if i=0 then 0 else 1) else u ≤ i ∧ u ≤ k ∧ i+k ≤ n+u
  ∀ (a b r s : ℕ) (qa qb : Bool), 0 < a → 0 < b → r ≤ a → s ≤ b →
    c = a*b+(r+s)+1 → (qa=true → r=1) → (qb=true → s=1) →
    ∃ i ≤ a, ∃ j ≤ b, ∃ u v : ℕ, possible qa a r i u ∧ possible qb b s j v ∧
      i*j+(u+v)+1=m := by
  classical
  intro possible a b r s qa qb ha hb hra hsb hc sa sb
  obtain ⟨f,hf,of⟩ := sideLabels hra qa sa
  obtain ⟨g,hg,og⟩ := sideLabels hsb qb sb
  by_contra miss
  apply (avoid_iff_finite.mpr (twoSides (a:=a) (b:=b) (r:=r) (s:=s) ?_ hc f g hf hg ?_)) hp
  · have h1 := Nat.mul_le_mul_left a hb
    have h2 := Nat.mul_le_mul_right b ha
    simp only [Nat.mul_one,Nat.one_mul] at h1 h2
    omega
  · intro S T eqm
    apply miss
    refine ⟨S.card,by simpa using S.card_le_univ,T.card,by simpa using T.card_le_univ,
      _,_,of S,og T,eqm⟩

theorem gap_divides {c m a : ℕ} (hp : P c m) (lt : m<c) (ha : 2 ≤ a)
    (fits : a*(c-m+1) ≤ c-1) : a ∣ c-m := by
  let b := (c-1)/a
  let r := (c-1)%a
  have apos : 0 < a := by omega
  have bg : c-m < b := by
    change c-m+1 ≤ (c-1)/a
    apply (Nat.le_div_iff_mul_le apos).mpr
    simpa [mul_comm] using fits
  have rs : r < a := Nat.mod_lt _ apos
  have size : c=a*b+(r+0)+1 := by
    have h := Nat.mod_add_div (c-1) a
    dsimp only [b,r]; omega
  obtain ⟨i,ia,j,jb,u,v,uh,vh,hit⟩ :=
    required hp a b r 0 false false apos (by omega) rs.le (by omega) size (by simp) (by simp)
  simp only [Bool.false_eq_true,if_false] at uh vh
  have uv : v=0 := by omega
  have full : i=a := by
    by_contra ne
    have x := Nat.mul_le_mul_right b (show i+1 ≤ a by omega)
    rw [Nat.add_mul,Nat.one_mul] at x
    have y := Nat.mul_le_mul_left i jb
    omega
  subst i
  have ur : u=r := by omega
  refine ⟨b-j,?_⟩
  rw [Nat.mul_sub]; omega

theorem square_bound {c m : ℕ} (hp : P c m) (hm : m<c) :
    c ≤ (c-m+1)^2 := by
  by_contra! large
  have test := gap_divides (a:=c-m+1) hp hm (by omega) (by rw [←pow_two]; omega)
  have := Nat.le_of_dvd (show 0 < c-m by omega) test
  omega

def H1 : Prop := ∀ c m : ℕ, 10 < c → 3 ≤ m → m < c → c ≤ 2*m → 2*m ≤ c+2 →
  (let possible := fun (q : Bool) (n k i u : ℕ) =>
    if q then u = (if i=0 then 0 else 1) else u ≤ i ∧ u ≤ k ∧ i+k ≤ n+u
   ∀ (a b r s : ℕ) (qa qb : Bool), 0 < a → 0 < b → r ≤ a → s ≤ b →
    c = a*b+(r+s)+1 → (qa=true → r=1) → (qb=true → s=1) →
    ∃ i ≤ a, ∃ j ≤ b, ∃ u v : ℕ, possible qa a r i u ∧ possible qb b s j v ∧
      i*j+(u+v)+1=m) → ¬ OMA.S_opg_exact_colorings_of_graphs.P c m

def H2 : Prop := ∀ c m : ℕ, 10 < c → 3 ≤ m → m < c → c+2 < 2*m →
  2 ∣ (c-m) → c ≤ (c-m+1)^2 →
  (∀ a : ℕ, 2 ≤ a → a*(c-m+1) ≤ c-1 → a ∣ (c-m)) →
  (let possible := fun (q : Bool) (n k i u : ℕ) =>
    if q then u = (if i=0 then 0 else 1) else u ≤ i ∧ u ≤ k ∧ i+k ≤ n+u
   ∀ (a b r s : ℕ) (qa qb : Bool), 0 < a → 0 < b → r ≤ a → s ≤ b →
    c = a*b+(r+s)+1 → (qa=true → r=1) → (qb=true → s=1) →
    ∃ i ≤ a, ∃ j ≤ b, ∃ u v : ℕ, possible qa a r i u ∧ possible qb b s j v ∧
      i*j+(u+v)+1=m) → ¬ OMA.S_opg_exact_colorings_of_graphs.P c m

theorem main : H1 → H2 → OMA.R_opg_exact_colorings_of_graphs_R2.H1 := by
  intro boundary interior c m hc hm lt near
  apply OMA.R_opg_exact_colorings_of_graphs_R2.avoid_iff_finite.mp
  intro hp
  have numeric := required hp
  by_cases mid : 2*m ≤ c+2
  · exact boundary c m hc hm lt near mid numeric hp
  · have even : 2 ∣ c-m := gap_divides hp lt (by decide) (by omega)
    exact interior c m hc hm lt (by omega) even (square_bound hp lt)
      (fun _ ka fits => gap_divides hp lt ka fits) numeric hp

end OMA.R_opg_exact_colorings_of_graphs_R2_H1_R1

namespace OMACombCase1

namespace Erickson.Cutoffs

theorem quotient_cut {g p P z : Nat} (bound : 48*p^2 ≤ P) (hz : 0 < z)
    (split : g=P*z) : 4*p^2*(5*(2*z)+1) ≤ g := by
  have h1 := Nat.mul_le_mul_right z bound
  have h2 := Nat.mul_le_mul_left (p^2) (show 1 ≤ z by omega)
  have lhs : 4*p^2*(5*(2*z)+1) = 40*(p^2*z) + 4*p^2 := by
    rw [Nat.mul_add, Nat.mul_one]
    congr 1
    calc
      4 * p^2 * (5 * (2*z)) = (4*5*2)*(p^2*z) := by ac_rfl
      _ = _ := by rfl
  have rhs : 48 * p^2 * z = 48 * (p^2 * z) := Nat.mul_assoc _ _ _
  rw [Nat.mul_one] at h2
  omega

theorem four_product {p n a b c d : Nat} (small : 31 ≤ n) (above : p ≤ 32*n)
    (ha : n ≤ a) (hb : 2*n ≤ b) (hc : 4*n ≤ c) (hd : 8*n ≤ d) :
    48*p^2 ≤ a*b*c*d := by
  have square : 768 ≤ n*n := by
    have h := Nat.mul_le_mul small small
    omega
  have hfour := Nat.mul_le_mul_right (n*n) square
  have hps := Nat.pow_le_pow_left above 2
  have hprod := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc) hd
  calc
    48*p^2 ≤ 48*(32*n)^2 := Nat.mul_le_mul_left _ hps
    _ = 64*(768*(n*n)) := by
      rw [Nat.pow_two]
      calc
        _ = (48*32*32)*(n*n) := by ac_rfl
        _ = (64*768)*(n*n) := by rfl
        _ = _ := Nat.mul_assoc _ _ _
    _ ≤ 64*((n*n)*(n*n)) := Nat.mul_le_mul_left _ hfour
    _ = n*(2*n)*(4*n)*(8*n) := by
      calc
        _ = (2*4*8)*((n*n)*(n*n)) := by rfl
        _ = _ := by ac_rfl
    _ ≤ a*b*c*d := hprod

end Erickson.Cutoffs

namespace OMA.EricksonBoundary

def FourSmallPrimes (p a b c d : Nat) : Prop :=
  a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ 5 ≤ a ∧ a < b ∧ b < c ∧ c < d ∧
  d < p ∧ 48*p^2 ≤ a*b*c*d

set_option maxRecDepth 8192 in
theorem four_small_primes {p : Nat} (hp : 29 ≤ p) :
    ∃ a b c d, FourSmallPrimes p a b c d := by
  by_cases first : p ≤ 44
  · refine ⟨13,17,19,23,?_,?_,?_,?_,by decide,by decide,by decide,by decide,by omega,?_⟩
    · decide
    · decide
    · decide
    · decide
    · have hs := Nat.pow_le_pow_left first 2
      omega
  by_cases second : p ≤ 205
  · refine ⟨31,37,41,43,?_,?_,?_,?_,by decide,by decide,by decide,by decide,by omega,?_⟩
    · decide
    · decide
    · decide
    · decide
    · have hs := Nat.pow_le_pow_left second 2
      omega
  by_cases third : p < 512
  · refine ⟨181,191,193,197,?_,?_,?_,?_,by decide,by decide,by decide,by decide,by omega,?_⟩
    · decide
    · decide
    · decide
    · decide
    · have hs := Nat.pow_le_pow_left (show p ≤ 511 by omega) 2
      omega
  let n := (p-1)/16
  have hn : 31 ≤ n := by dsimp [n]; omega
  have low : 16*n < p := by dsimp [n]; omega
  have high : p ≤ 32*n := by dsimp [n]; omega
  obtain ⟨a,ha,hal,hau⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
  obtain ⟨b,hb,hbl,hbu⟩ := Nat.exists_prime_lt_and_le_two_mul (2*n) (by omega)
  obtain ⟨c,hc,hcl,hcu⟩ := Nat.exists_prime_lt_and_le_two_mul (4*n) (by omega)
  obtain ⟨d,hd,hdl,hdu⟩ := Nat.exists_prime_lt_and_le_two_mul (8*n) (by omega)
  refine ⟨a,b,c,d,ha,hb,hc,hd,by omega,by omega,by omega,by omega,by omega,?_⟩
  exact Erickson.Cutoffs.four_product hn high hal.le hbl.le hcl.le hdl.le

end OMA.EricksonBoundary

namespace OMA.EricksonBoundary

def LeastMissing (g p : Nat) : Prop :=
  p.Prime ∧ p ≠ 2 ∧ ¬p ∣ g ∧ ∀ q < p, q.Prime → q ≠ 2 → q ∣ g

theorem exists_least_missing (g : Nat) (hg : 0 < g) : ∃ p, LeastMissing g p := by
  let q := (2*g+1).minFac
  have hp : q.Prime := Nat.minFac_prime (by omega : 2*g+1 ≠ 1)
  have hd : q ∣ 2*g+1 := Nat.minFac_dvd _
  have odd : q ≠ 2 := by
    intro he
    have h := hd
    rw [he] at h
    omega
  have miss : ¬q ∣ g := by
    intro h
    have hmul : q ∣ 2*g := dvd_mul_of_dvd_right h 2
    have hdif := Nat.dvd_sub hd hmul
    have : q ∣ 1 := by simpa only [Nat.add_sub_cancel_left] using hdif
    exact hp.not_dvd_one this
  have witnessed : ∃ p : Nat, p.Prime ∧ p ≠ 2 ∧ ¬p ∣ g := ⟨q,hp,odd,miss⟩
  obtain ⟨pp,p2,pg⟩ := Nat.find_spec witnessed
  refine ⟨Nat.find witnessed,pp,p2,pg,?_⟩
  intro a al ap a2
  by_contra no
  exact Nat.find_min witnessed al ⟨ap,a2,no⟩

theorem small_missing {g p : Nat} (h : LeastMissing g p) (limit : p < 29) :
    p=3 ∨ p=5 ∨ p=7 ∨ p=11 ∨ p=13 ∨ p=17 ∨ p=19 ∨ p=23 := by
  obtain ⟨pp,p2,_,_⟩ := h
  interval_cases p <;> norm_num at *

end OMA.EricksonBoundary

namespace OMA.EricksonBoundary

theorem product_factor {g a b c d : Nat}
    (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime)
    (ab : a < b) (bc : b < c) (cd : c < d)
    (aG : a ∣ g) (bG : b ∣ g) (cG : c ∣ g) (dG : d ∣ g) :
    a*b*c*d ∣ g := by
  have a_b := (Nat.coprime_primes ha hb).mpr ab.ne
  have a_c := (Nat.coprime_primes ha hc).mpr (lt_trans ab bc).ne
  have a_d := (Nat.coprime_primes ha hd).mpr (lt_trans ab (lt_trans bc cd)).ne
  have b_c := (Nat.coprime_primes hb hc).mpr bc.ne
  have b_d := (Nat.coprime_primes hb hd).mpr (lt_trans bc cd).ne
  have c_d := (Nat.coprime_primes hc hd).mpr cd.ne
  have abG := a_b.mul_dvd_of_dvd_of_dvd aG bG
  have abcG := (Nat.coprime_mul_iff_left.mpr ⟨a_c,b_c⟩).mul_dvd_of_dvd_of_dvd abG cG
  exact (Nat.coprime_mul_iff_left.mpr
    ⟨Nat.coprime_mul_iff_left.mpr ⟨a_d,b_d⟩,c_d⟩).mul_dvd_of_dvd_of_dvd abcG dG

theorem prime_survives {g a b c d z q : Nat} (hq : q.Prime)
    (hg : g=(a*b*c*d)*z) (h : q ∣ g)
    (na : ¬q ∣ a) (nb : ¬q ∣ b) (nc : ¬q ∣ c) (nd : ¬q ∣ d) : q ∣ 2*z := by
  rw [hg] at h
  have hz : q ∣ z := by
    rcases hq.dvd_mul.mp h with prod | exact_z
    · rcases hq.dvd_mul.mp prod with abc | d_only
      · rcases hq.dvd_mul.mp abc with ab | c_only
        · exact (hq.dvd_mul.mp ab).elim (fun t => (na t).elim) (fun t => (nb t).elim)
        · exact (nc c_only).elim
      · exact (nd d_only).elim
    · exact exact_z
  exact dvd_mul_of_dvd_right hz 2

theorem quotient_cut {g p P z : Nat} (bound : 48*p^2 ≤ P) (hz : 0 < z)
    (split : g=P*z) : 4*p^2*(5*(2*z)+1) ≤ g := by
  have h1 := Nat.mul_le_mul_right z bound
  have h2 := Nat.mul_le_mul_left (p^2) (show 1 ≤ z by omega)
  nlinarith only [h1,h2,split,Nat.zero_le (p^2*z)]

end OMA.EricksonBoundary

namespace OMA.EricksonBoundary

theorem avoid_candidates (k : Nat) (bad : Fin k → Fin (k+1) → Prop)
    (unique : ∀ q i j, bad q i → bad q j → i=j) :
    ∃ j, ∀ q, ¬bad q j := by
  classical
  by_contra not_found
  have assigned : ∀ j, ∃ q, bad q j := by
    intro j
    by_contra no
    exact not_found ⟨j,fun q h => no ⟨q,h⟩⟩
  let f : Fin (k+1) → Fin k := fun j => Classical.choose (assigned j)
  have blocked (j) : bad (f j) j := Classical.choose_spec (assigned j)
  have inj : Function.Injective f := by
    intro i j e
    exact unique (f j) i j (e ▸ blocked i) (blocked j)
  have count := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_fin] at count
  omega

theorem initial_residue {p M : Nat} (pos : 0 < M) (cop : p.Coprime M) (r m : Nat) :
    ∃ h < M, Nat.ModEq M (r+p*h+2) m := by
  change ∃ h, h < M ∧ (r+p*h+2)%M = m%M
  have onto (t : Nat) : ∃ h, h < M ∧ (p*h)%M=t%M :=
    Nat.exists_mul_mod_eq_of_coprime t cop pos.ne'
  let t := (r+2)%M
  have small : t < M := Nat.mod_lt _ pos
  obtain ⟨h,lt,hm⟩ := onto (m+M-t)
  refine ⟨h,lt,?_⟩
  have order : r+p*h+2=(r+2)+(p*h) := by omega
  have finish : t+(m+M-t)=m+M := by omega
  rw [order, Nat.add_mod]
  change (t+(p*h)%M)%M=m%M
  rw [hm, Nat.add_mod_mod, finish, Nat.add_mod_right]

theorem bad_unique {q p M r m h n : Nat} (prime : q.Prime) (size : n ≤ q)
    (qp : ¬q∣p) (qM : ¬q∣M) (i j : Fin n)
    (hi : Nat.ModEq q (r+p*(h+M*i.val)+1) m)
    (hj : Nat.ModEq q (r+p*(h+M*j.val)+1) m) : i=j := by
  have both := hi.trans hj.symm
  have strip₁ := Nat.ModEq.add_left_cancel' r (Nat.ModEq.add_right_cancel' 1 both)
  have without_p := Nat.ModEq.cancel_left_of_coprime (prime.coprime_iff_not_dvd.mpr qp) strip₁
  have strip₂ := Nat.ModEq.add_left_cancel' h without_p
  have residue := Nat.ModEq.cancel_left_of_coprime (prime.coprime_iff_not_dvd.mpr qM) strip₂
  exact Fin.ext (residue.eq_of_lt_of_lt (lt_of_lt_of_le i.isLt size) (lt_of_lt_of_le j.isLt size))

theorem sieve_candidates {p M k : Nat} (pos : 0 < M) (cop : p.Coprime M)
    (Q : Fin k → Nat) (prime : ∀ t, (Q t).Prime)
    (size : ∀ t, k+1 ≤ Q t) (fresh : ∀ t, ¬Q t ∣ p) (r m : Nat) :
    ∃ h < (k+1)*M, Nat.ModEq M (r+p*h+2) m ∧
      ∀ t, ¬Q t ∣ M → ¬Nat.ModEq (Q t) (r+p*h+1) m := by
  obtain ⟨h0,hlt,base⟩ := initial_residue pos cop r m
  let bad (t : Fin k) (j : Fin (k+1)) :=
    ¬Q t ∣ M ∧ Nat.ModEq (Q t) (r+p*(h0+M*j.val)+1) m
  have uniq : ∀ t i j, bad t i → bad t j → i=j := by
    intro t i j hi hj
    exact bad_unique (prime t) (size t) (fresh t) hi.1 i j hi.2 hj.2
  obtain ⟨j,ok⟩ := avoid_candidates k bad uniq
  refine ⟨h0+M*j.val,?_,?_,fun t hM h => ok t ⟨hM,h⟩⟩
  · have le := Nat.mul_le_mul_left M (show j.val ≤ k by omega)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm k M]
    omega
  · have shift : Nat.ModEq M (h0+M*j.val) h0 := by
      rw [Nat.add_comm]
      exact Nat.ModEq.modulus_mul_add
    exact (((shift.mul_left p).add_left r).add_right 2).trans base

end OMA.EricksonBoundary

namespace OMA.EricksonBoundary

theorem common_safe {q M d m : Nat} (prime : q.Prime) (div : q ∣ M)
    (offset : Nat.ModEq M (d+2) m) : ¬Nat.ModEq q (d+1) m := by
  intro collision
  have eq12 : Nat.ModEq q 1 2 :=
    Nat.ModEq.add_left_cancel' d (collision.trans (Nat.ModEq.of_dvd div offset).symm)
  by_cases h2 : q=2
  · subst q
    norm_num [Nat.ModEq] at eq12
  · have qlarge : 2 < q := by have := prime.two_le; omega
    have one : 1 < q := by omega
    change 1%q=2%q at eq12
    rw [Nat.mod_eq_of_lt one,Nat.mod_eq_of_lt qlarge] at eq12
    omega

theorem forbidden_difference {q d m : Nat} (hlt : d < m) (dvd : q ∣ m-1-d) :
    Nat.ModEq q (d+1) m := by
  have eq : d+1+(m-1-d)=m := by omega
  have r := (Nat.modEq_zero_iff_dvd.mpr dvd).add_left (d+1)
  simpa only [eq,Nat.add_zero] using r.symm

theorem no_divisor {g p c d m : Nat} (missing : ¬p ∣ g)
    (cg : c=m+g) (dm : d < m) (colors : p ∣ c-1-d)
    (below : ∀ q < p, q.Prime → ¬Nat.ModEq q (d+1) m) :
    ∀ i, 2 ≤ i → i ≤ p → ¬i ∣ m-1-d := by
  intro i il iu hit
  let q := i.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega : i≠1)
  have qi : q ∣ i := Nat.minFac_dvd i
  have qp : q ≤ p := (Nat.le_of_dvd (by omega) qi).trans iu
  have qhit : q ∣ m-1-d := qi.trans hit
  by_cases eq : q=p
  · have phit : p ∣ m-1-d := eq ▸ qhit
    have hh := Nat.dvd_sub colors phit
    have dif : c-1-d-(m-1-d)=g := by omega
    exact missing (dif ▸ hh)
  · exact below q (lt_of_le_of_ne qp eq) hq (forbidden_difference dm qhit)

end OMA.EricksonBoundary

namespace OMA.EricksonBoundary

structure SieveParameters (p N : Nat) where
  M : Nat
  k : Nat
  Q : Fin k → Nat
  positive : 0 < M
  coprime : p.Coprime M
  budget : (k+1)*M ≤ N
  prime : ∀ i, (Q i).Prime
  size : ∀ i, k+1 ≤ Q i
  fresh : ∀ i, ¬Q i ∣ p
  covers : ∀ q : Fin p, q.val.Prime → q.val ∣ M ∨ ∃ i, Q i=q.val

theorem sifted_markers {p N : Nat} (cfg : SieveParameters p N) (r m : Nat) :
    ∃ h < N, ∀ q < p, q.Prime → ¬Nat.ModEq q (r+p*h+1) m := by
  obtain ⟨h,hlt,base,avoid⟩ :=
    sieve_candidates cfg.positive cfg.coprime cfg.Q cfg.prime cfg.size cfg.fresh r m
  refine ⟨h,lt_of_lt_of_le hlt cfg.budget,?_⟩
  intro q small prime
  by_cases divides : q ∣ cfg.M
  · exact common_safe prime divides base
  obtain ⟨j,eq⟩ := (cfg.covers ⟨q,small⟩ prime).resolve_left divides
  have hm : ¬cfg.Q j ∣ cfg.M := by simpa only [eq] using divides
  simpa only [eq] using avoid j hm

def configuration3 : SieveParameters 3 2 where
  M := 2
  k := 0
  Q := fun _ => 0
  positive := by decide
  coprime := by decide
  budget := by decide
  prime := by decide
  size := by decide
  fresh := by decide
  covers := by decide

def configuration5 : SieveParameters 5 6 where
  M := 6
  k := 0
  Q := fun _ => 0
  positive := by decide
  coprime := by decide
  budget := by decide
  prime := by decide
  size := by decide
  fresh := by decide
  covers := by decide

def configuration7 : SieveParameters 7 12 where
  M := 6
  k := 1
  Q := ![5]
  positive := by decide
  coprime := by decide
  budget := by decide
  prime := by decide
  size := by decide
  fresh := by decide
  covers := by decide

def configuration11 : SieveParameters 11 18 where
  M := 6
  k := 2
  Q := ![5, 7]
  positive := by decide
  coprime := by decide
  budget := by decide
  prime := by decide
  size := by decide
  fresh := by decide
  covers := by decide

def configuration13 : SieveParameters 13 24 where
  M := 6
  k := 3
  Q := ![5, 7, 11]
  positive := by decide
  coprime := by decide
  budget := by decide
  prime := by decide
  size := by decide
  fresh := by decide
  covers := by decide

def configuration17 : SieveParameters 17 30 where
  M := 6
  k := 4
  Q := ![5, 7, 11, 13]
  positive := by decide
  coprime := by decide
  budget := by decide
  prime := by decide
  size := by decide
  fresh := by decide
  covers := by decide

def configuration19 : SieveParameters 19 150 where
  M := 30
  k := 4
  Q := ![7, 11, 13, 17]
  positive := by decide
  coprime := by decide
  budget := by decide
  prime := by decide
  size := by decide
  fresh := by decide
  covers := by decide

def configuration23 : SieveParameters 23 1050 where
  M := 210
  k := 4
  Q := ![11, 13, 17, 19]
  positive := by decide
  coprime := by decide
  budget := by decide
  prime := by decide
  size := by decide
  fresh := by decide
  covers := by decide

end OMA.EricksonBoundary

namespace OMA.EricksonBoundary

theorem large_configuration {g p : Nat} (positive : 0 < g)
    (least : LeastMissing g p) (large : 29 ≤ p) :
    ∃ (N : Nat) (_ : SieveParameters p N), 4*p^2*(N+1) ≤ g := by
  obtain ⟨prime,odd,miss,below⟩ := least
  obtain ⟨a,b,c,d,pa,pb,pc,pd,a5,ab,bc,cd,dp,product⟩ := four_small_primes large
  have aG := below a (by omega) pa (by omega)
  have bG := below b (by omega) pb (by omega)
  have cG := below c (by omega) pc (by omega)
  have dG := below d dp pd (by omega)
  obtain ⟨z,split⟩ := product_factor pa pb pc pd ab bc cd aG bG cG dG
  have zpos : 0 < z := by
    by_contra! hz
    have eq : z=0 := by omega
    simp only [eq,Nat.mul_zero] at split
    omega
  have zG : z ∣ g := by rw [split]; exact dvd_mul_left _ _
  have cop : p.Coprime (2*z) := by
    apply prime.coprime_iff_not_dvd.mpr
    intro bad
    rcases prime.dvd_mul.mp bad with two | hz
    · have := Nat.le_of_dvd (by decide : 0 < 2) two
      omega
    · exact miss (hz.trans zG)
  let Q : Fin 4 → Nat := ![a,b,c,d]
  have Qprime : ∀ i, (Q i).Prime := by
    intro i
    fin_cases i <;> simp [Q] <;> assumption
  have Qsize : ∀ i, 5 ≤ Q i := by
    intro i
    fin_cases i <;> simp [Q] <;> omega
  have Qbelow : ∀ i, Q i < p := by
    intro i
    fin_cases i <;> simp [Q] <;> omega
  have Qfresh : ∀ i, ¬Q i ∣ p := by
    intro i h
    have eq := (Nat.prime_dvd_prime_iff_eq (Qprime i) prime).mp h
    exact (Qbelow i).ne eq
  let cfg : SieveParameters p (5*(2*z)) := {
    M := 2*z
    k := 4
    Q := Q
    positive := by omega
    coprime := cop
    budget := le_rfl
    prime := Qprime
    size := Qsize
    fresh := Qfresh
    covers := by
      intro q hq
      by_cases h2 : q.val=2
      · left
        rw [h2]
        exact dvd_mul_right _ _
      have qG := below q.val q.isLt hq h2
      by_cases qa : q.val=a
      · exact Or.inr ⟨0, by simpa [Q] using qa.symm⟩
      by_cases qb : q.val=b
      · exact Or.inr ⟨1, by simpa [Q] using qb.symm⟩
      by_cases qc : q.val=c
      · exact Or.inr ⟨2, by simpa [Q] using qc.symm⟩
      by_cases qd : q.val=d
      · exact Or.inr ⟨3, by simpa [Q] using qd.symm⟩
      exact Or.inl (prime_survives hq split qG
        (fun h => qa ((Nat.prime_dvd_prime_iff_eq hq pa).mp h))
        (fun h => qb ((Nat.prime_dvd_prime_iff_eq hq pb).mp h))
        (fun h => qc ((Nat.prime_dvd_prime_iff_eq hq pc).mp h))
        (fun h => qd ((Nat.prime_dvd_prime_iff_eq hq pd).mp h))) }
  exact ⟨_,cfg,quotient_cut product zpos split⟩

end OMA.EricksonBoundary

namespace OMA.EricksonBoundary

theorem triangle_sizes {c m g p N d b L e : Nat}
    (hp : 3 ≤ p) (large : 4*p^2*(N+1) ≤ g) (hd : d < p*N)
    (g_to_c : 2*g ≤ c) (c_to_m : c ≤ 2*m) (g_to_m : g ≤ m)
    (palette : c = p*b+d+1) (division : b = 3*L+e) (extra : e ≤ 5) :
    d ≤ L ∧ b+d+1 < m ∧ p*(L+e)+d+1 < m := by
  have ppos : 0 < p := by omega
  have large' : 4*(p*(p*N))+4*(p*p) ≤ g := by
    calc
      _ = 4*p^2*(N+1) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.pow_two]
        congr 1
        ac_rfl
      _ ≤ g := large
  have hN := Nat.mul_le_mul_right (p*N) hp
  have hp3 := Nat.mul_le_mul_right p hp
  have pd := Nat.mul_lt_mul_of_pos_left hd ppos
  have room : 2*d+2+10*p < m := by omega
  have bd : 3*d+3 ≤ b := by
    apply Nat.le_of_not_lt
    intro hb
    have hle := Nat.mul_le_mul_left p (show b ≤ 3*d+2 by omega)
    have er : p*(3*d+2) = 3*(p*d)+2*p := by
      rw [Nat.mul_add]
      congr 1 <;> ac_rfl
    omega
  have b3 := Nat.mul_le_mul_right b hp
  have pe := Nat.mul_le_mul_left p extra
  have per : p*5=5*p := Nat.mul_comm _ _
  have total : 3*(p*(L+e)) = p*b+2*(p*e) := by
    rw [division,Nat.mul_add,Nat.mul_add,Nat.mul_add]
    have re : 3*(p*L) = p*(3*L) := by ac_rfl
    omega
  omega

theorem realize_sieved_marker {c m g p N h : Nat} (hp : 3 ≤ p)
    (large : 4*p^2*(N+1) ≤ g) (g_to_c : 2*g ≤ c)
    (c_to_m : c ≤ 2*m) (g_to_m : g ≤ m) (hN : h < N) :
    let d := (c-1)%p + p*h
    ∃ b L e : Nat, 0 < L ∧ L%2=1 ∧ e ≤ 5 ∧ d ≤ L ∧ d < m ∧ p∣c-1-d ∧
      b=3*L+e ∧ c=p*b+d+1 ∧ b+d+1 < m ∧ p*(L+e)+d+1 < m := by
  let r := (c-1)%p
  let d := r+p*h
  change ∃ b L e : Nat, 0 < L ∧ L%2=1 ∧ e ≤ 5 ∧ d ≤ L ∧ d < m ∧ p∣c-1-d ∧
    b=3*L+e ∧ c=p*b+d+1 ∧ b+d+1 < m ∧ p*(L+e)+d+1 < m
  have pos : 0 < p := by omega
  have rlt : r < p := Nat.mod_lt _ pos
  have step := Nat.mul_le_mul_left p (show h+1 ≤ N by omega)
  rw [Nat.mul_add, Nat.mul_one] at step
  have dN : d < p*N := by dsimp [d]; omega
  have pN := Nat.mul_le_mul_right (p*N) hp
  have pp := Nat.mul_le_mul_right p hp
  have room : 4*(p*(p*N))+4*(p*p) ≤ g := by
    calc
      _ = 4*p^2*(N+1) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.pow_two]
        congr 1
        ac_rfl
      _ ≤ g := large
  have dm : d < m := by omega
  let a := (c-1)/p
  have base : r+p*a=c-1 := Nat.mod_add_div _ _
  have le : h ≤ a := by
    apply Nat.le_of_not_lt
    intro bad
    have lt := Nat.mul_lt_mul_of_pos_left bad pos
    have dc : r+p*h < c := by dsimp [d] at dN; omega
    omega
  let b := a-h
  have decomp : a=h+b := by dsimp [b]; omega
  rw [decomp,Nat.mul_add] at base
  have palette : c=p*b+d+1 := by dsimp [d]; omega
  have b3 : 3 ≤ b := by
    apply Nat.le_of_not_lt
    intro bad
    have sm := Nat.mul_le_mul_left p (show b ≤ 2 by omega)
    rw [Nat.mul_comm p 2] at sm
    omega
  let L := 2*((b/3-1)/2)+1
  let e := b-3*L
  have odd : L%2=1 := by dsimp [L]; omega
  have divn : b=3*L+e := by dsimp [e,L]; omega
  have extra : e ≤ 5 := by dsimp [e,L]; omega
  obtain ⟨markers,fewL,fewR⟩ := triangle_sizes hp large dN g_to_c c_to_m g_to_m palette divn extra
  exact ⟨b,L,e,by dsimp [L]; omega,odd,extra,markers,dm,⟨b,by omega⟩,divn,palette,fewL,fewR⟩

end OMA.EricksonBoundary

namespace OMA.EricksonBoundary

def finiteExceptions : List (Nat × Nat) := [
  (11, 6), (12, 7), (15, 8), (16, 9), (18, 10), (20, 10),
  (21, 11), (22, 11), (23, 12), (24, 13), (27, 14), (28, 15),
  (32, 16), (33, 17), (35, 18), (36, 19), (42, 22), (44, 22),
  (45, 23), (46, 23), (47, 24), (48, 25), (12, 6), (13, 7),
  (14, 8), (18, 9), (19, 10), (20, 11), (24, 12), (25, 13),
  (26, 14), (36, 18), (37, 19), (38, 20), (48, 24), (49, 25),
  (50, 26), (55, 28), (56, 29), (72, 36), (73, 37), (74, 38),
  (84, 42), (85, 43), (108, 54), (109, 55), (110, 56), (168, 84),
  (169, 85), (170, 86), (230, 116), (30, 15), (31, 16), (32, 17),
  (60, 30), (61, 31), (62, 32), (180, 90), (181, 91), (182, 92),
  (240, 120), (241, 121), (242, 122), (360, 180), (361, 181), (420, 210),
  (421, 211), (422, 212), (840, 420), (841, 421)]

def factorial : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * factorial n

def triangleParams (c m a d : Nat) : Prop :=
  let b := (c-1-d)/a
  let L := 2*((b/3-1)/2)+1
  let e := b-3*L
  2 ≤ a ∧ 0 < L ∧ L % 2 = 1 ∧ d ≤ L ∧ e ≤ 5 ∧ b = 3*L+e ∧
    c = a*b+d+1 ∧ b+d+1 < m ∧ a*(L+e)+d+1 < m ∧
    (m-1-d).gcd (factorial a) = 1

instance (c m a d : Nat) : Decidable (triangleParams c m a d) := by
  unfold triangleParams
  infer_instance

def finiteRow (p gapMultiple index code : Nat) : Bool :=
  let g := gapMultiple * (index / 3)
  let u := index % 3
  let c := 2*g+u
  let m := g+u
  decide (g % p = 0) || decide (c ≤ 10) || decide (m < 3) ||
    (decide (0 < code) && decide (triangleParams c m (code%128) (code/128))) ||
    finiteExceptions.contains (c,m)

private def packedCode (words index : Nat) : Nat :=
  (words >>> (16*index)) % 65536

private def checkBlock (f : Nat → Bool) (lo : Nat) : Nat → Bool
  | 0 => true
  | n+1 => checkBlock f lo n && f (lo+n)

private theorem blockSound {f : Nat → Bool} {lo len : Nat}
    (ok : checkBlock f lo len = true) {i : Nat} (low : lo ≤ i) (high : i < lo+len) :
    f i=true := by
  induction len with
  | zero => omega
  | succ n ih =>
    simp only [checkBlock, Bool.and_eq_true] at ok
    by_cases last : i=lo+n
    · simpa only [last] using ok.2
    · exact ih ok.1 (by omega)

private theorem joinRanges {f : Nat → Bool} {lo mid hi : Nat}
    (left : ∀ i, lo ≤ i → i < mid → f i = true)
    (right : ∀ i, mid ≤ i → i < hi → f i = true) :
    ∀ i, lo ≤ i → i < hi → f i = true := by
  intro i low high
  by_cases below : i < mid
  · exact left i low below
  · exact right i (by omega) high

private abbrev VerifiedRange (f : Nat → Bool) (l h : Nat) := ∀ i, l ≤ i → i < h → f i=true

private theorem verifyBlock (f : Nat → Bool) (lo len : Nat)
    (checked : checkBlock f lo len = true) : VerifiedRange f lo (lo+len) :=
  fun _ low high => blockSound checked low high

def codes3 (i : Nat) : Nat := packedCode 0x283020301830003028302030000000000000103008300030183010300830000000000000283020301830003028302030000000000000103008300030183010300830000000000000283020301830003028302030000000000000103008300030183010300830000000000000283020301830003028302030000000000000103008300030183010300830000000000000283020301830003028302030000000000000103008300030183010300830000000000000283020301830003028302030000000000000103008300030183010300830000000000000283020301830003028302030000000000000103008300030183010300830000000000000283020301830003028302030000000000000103008300030183010300830000000000000283020301830003028302030000000000000103008300030183010300830000000000000283020301830003028302030000000000000103008300030183010300830000000000000283020301830003028302030000000000000103008300030183010300830000000000000283020301830003028302030000000000000103008300030183010300830000000000000283020301830003028302030000000000000103008300030184010400840000000000000283020301830003028302030000000000000103008300030183010300830000000000000000000000000003000000000000000000000000008d000d018401040084000000000000000000000183000300000000000000000000010300830003000000000088000000000000000000000000000700000000000000000000000000850005000000000084000000000000000000000000000000000000000000000000000000000000000000000000000000000000 i
private def rows3 (i : Nat) := finiteRow 3 1 i (codes3 i)

set_option maxRecDepth 4096 in
private theorem block3_0 : VerifiedRange rows3 0 24 :=
  verifyBlock rows3 0 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block3_24 : VerifiedRange rows3 24 48 :=
  verifyBlock rows3 24 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block3_48 : VerifiedRange rows3 48 72 :=
  verifyBlock rows3 48 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block3_72 : VerifiedRange rows3 72 96 :=
  verifyBlock rows3 72 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block3_96 : VerifiedRange rows3 96 120 :=
  verifyBlock rows3 96 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block3_120 : VerifiedRange rows3 120 144 :=
  verifyBlock rows3 120 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block3_144 : VerifiedRange rows3 144 168 :=
  verifyBlock rows3 144 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block3_168 : VerifiedRange rows3 168 192 :=
  verifyBlock rows3 168 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block3_192 : VerifiedRange rows3 192 216 :=
  verifyBlock rows3 192 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block3_216 : VerifiedRange rows3 216 240 :=
  verifyBlock rows3 216 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block3_240 : VerifiedRange rows3 240 264 :=
  verifyBlock rows3 240 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block3_264 : VerifiedRange rows3 264 288 :=
  verifyBlock rows3 264 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block3_288 : VerifiedRange rows3 288 312 :=
  verifyBlock rows3 288 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block3_312 : VerifiedRange rows3 312 324 :=
  verifyBlock rows3 312 12 (by decide +kernel)

theorem small_prime_3 : ∀ i : Fin 324, finiteRow 3 1 i.val (codes3 i.val) = true := by
  intro i
  exact (joinRanges (joinRanges (joinRanges (joinRanges block3_0 block3_24) (joinRanges block3_48 block3_72)) (joinRanges (joinRanges block3_96 block3_120) (joinRanges block3_144 block3_168))) (joinRanges (joinRanges (joinRanges block3_192 block3_216) (joinRanges block3_240 block3_264)) (joinRanges block3_288 block3_312))) i.val (Nat.zero_le _) i.isLt

def codes5 (i : Nat) : Nat := packedCode 0x485040503850405038503050885080507850000000000000285020501850705068506050185010500850105008500050000000000000005098509050485040503850405038503050885080507850000000000000285020501850705068506050185010500850105008500050000000000000005098509050485040503850405038503050885080507850000000000000285020501850705068506050185010500850105008500050000000000000005098509050485040503850405038503050885080507850000000000000285020501850705068506050185010500850105008500050000000000000005098509050485040503850405038503050885080507850000000000000285020501850705068506050185010500850105008500050000000000000005098509050485040503850405038503050885080507850000000000000285020501850705068506050185010500850105008500050000000000000005098509050485040503850405038503050885080507850000000000000285020501850705068506050185010500850105008500050000000000000005098509050485040503850405038503050885080507850000000000000285020501850705068506050185010500850105008500050000000000000005098509050485040503850405038503050885080507850000000000000285020501850705068506050185010500850105008500050000000000000005098509050485040503850405038503050885080507850000000000000285020501850705068506050185010500850105008500050000000000000005098509050485040503850405038503050885080507850000000000000285020501850705068506050185010500850105008500050000000000000005098509050485040503850405038503050885080507850000000000000285020501850705068506050185010500850105008500050000000000000005098509050485040503850405038503050885080507850000000000000285020501850705068506050185010500850105008500050000000000000005098509050485040503850405038503050885080507850000000000000285020501850705068506050185010500850105008500050000000000000005098509050485040503850405038503050885080507850000000000000285020501850705068506050185010500850105008500050000000000000005098509050485040503850405038503050885080507850000000000000285020501850705068506050185010500850105008500050000000000000005098509050485040503850405038503050885080507850000000000000285020501850705068506050185010500850105008500050000000000000005098509050485040503850405038503050885080507850000000000000285020501850705068506050185010500850105008500050000000000000005098509050485040503850405038503050885080507850000000000000285020501850705068506050185010500850105008500050000000000000005028702070485040503850405038503050184010407850000000000000285020501850000068506050185010500850105008500050000000000000005008700070485040503850405038503050184010400840000000000000285020501850000000000000185010500850105008500050000000000000005008d000d018401040385000703850305018401040084000000000000028502050185000000000000018401040084010500850005000000000000000500000000018401040084000000000000018401040084000000000000000000000185000000000000018401040084000000000000000000000000000000000000000000000000000000000000000000000000000000000000 i
private def rows5 (i : Nat) := finiteRow 5 3 i (codes5 i)

set_option maxRecDepth 4096 in
private theorem block5_0 : VerifiedRange rows5 0 24 :=
  verifyBlock rows5 0 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block5_24 : VerifiedRange rows5 24 48 :=
  verifyBlock rows5 24 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block5_48 : VerifiedRange rows5 48 72 :=
  verifyBlock rows5 48 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block5_72 : VerifiedRange rows5 72 96 :=
  verifyBlock rows5 72 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block5_96 : VerifiedRange rows5 96 120 :=
  verifyBlock rows5 96 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block5_120 : VerifiedRange rows5 120 144 :=
  verifyBlock rows5 120 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block5_144 : VerifiedRange rows5 144 168 :=
  verifyBlock rows5 144 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block5_168 : VerifiedRange rows5 168 192 :=
  verifyBlock rows5 168 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block5_192 : VerifiedRange rows5 192 216 :=
  verifyBlock rows5 192 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block5_216 : VerifiedRange rows5 216 240 :=
  verifyBlock rows5 216 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block5_240 : VerifiedRange rows5 240 264 :=
  verifyBlock rows5 240 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block5_264 : VerifiedRange rows5 264 288 :=
  verifyBlock rows5 264 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block5_288 : VerifiedRange rows5 288 312 :=
  verifyBlock rows5 288 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block5_312 : VerifiedRange rows5 312 336 :=
  verifyBlock rows5 312 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block5_336 : VerifiedRange rows5 336 360 :=
  verifyBlock rows5 336 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block5_360 : VerifiedRange rows5 360 384 :=
  verifyBlock rows5 360 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block5_384 : VerifiedRange rows5 384 408 :=
  verifyBlock rows5 384 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block5_408 : VerifiedRange rows5 408 432 :=
  verifyBlock rows5 408 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block5_432 : VerifiedRange rows5 432 456 :=
  verifyBlock rows5 432 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block5_456 : VerifiedRange rows5 456 480 :=
  verifyBlock rows5 456 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block5_480 : VerifiedRange rows5 480 504 :=
  verifyBlock rows5 480 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block5_504 : VerifiedRange rows5 504 528 :=
  verifyBlock rows5 504 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block5_528 : VerifiedRange rows5 528 552 :=
  verifyBlock rows5 528 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block5_552 : VerifiedRange rows5 552 576 :=
  verifyBlock rows5 552 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block5_576 : VerifiedRange rows5 576 600 :=
  verifyBlock rows5 576 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block5_600 : VerifiedRange rows5 600 624 :=
  verifyBlock rows5 600 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block5_624 : VerifiedRange rows5 624 648 :=
  verifyBlock rows5 624 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block5_648 : VerifiedRange rows5 648 672 :=
  verifyBlock rows5 648 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block5_672 : VerifiedRange rows5 672 696 :=
  verifyBlock rows5 672 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block5_696 : VerifiedRange rows5 696 702 :=
  verifyBlock rows5 696 6 (by decide +kernel)

theorem small_prime_5 : ∀ i : Fin 702, finiteRow 5 3 i.val (codes5 i.val) = true := by
  intro i
  exact (joinRanges (joinRanges (joinRanges (joinRanges (joinRanges block5_0 block5_24) (joinRanges block5_48 block5_72)) (joinRanges (joinRanges block5_96 block5_120) (joinRanges block5_144 block5_168))) (joinRanges (joinRanges (joinRanges block5_192 block5_216) (joinRanges block5_240 block5_264)) (joinRanges (joinRanges block5_288 block5_312) (joinRanges block5_336 block5_360)))) (joinRanges (joinRanges (joinRanges (joinRanges block5_384 block5_408) (joinRanges block5_432 block5_456)) (joinRanges (joinRanges block5_480 block5_504) (joinRanges block5_528 block5_552))) (joinRanges (joinRanges (joinRanges block5_576 block5_600) (joinRanges block5_624 block5_648)) (joinRanges block5_672 block5_696)))) i.val (Nat.zero_le _) i.isLt

def codes7 (i : Nat) : Nat := packedCode 0x187010700870000000000000d870d070c870907088708070487040703870007068706070287020701870c070b870b070000000000000a07098709071387130712870107008700071187110710870607058705070187010700870000000000000d870d070c870907088708070487040703870007068706070287020701870c070b870b070000000000000a07098709071387130712870107008700071187110710870607058705070187010700870000000000000d870d070c870907088708070487040703870007068706070287020701870c070b870b070000000000000a07098709071387130712870107008700071187110710870607058705070187010700870000000000000d870d070c870907088708070487040703870007068706070287020701870c070b870b070000000000000a07098709071387130712870107008700071187110710870607058705070187010700870000000000000d870d070c870907088708070487040703870007068706070287020701870c070b870b070000000000000a07098709071387130712870107008700071187110710870607058705070187010700870000000000000d870d070c870907088708070487040703870007068706070287020701870c070b870b070000000000000a07098709071387130712870107008700071187110710870607058705070187010700870000000000000d870d070c870907088708070487040703870007068706070287020701870c070b870b070000000000000a07098709071387130712870107008700071187110710870607058705070187010700870000000000000d870d070c870907088708070487040703870007068706070287020701870c070b870b070000000000000a07098709071387130712870107008700071187110710870607058705070187010700870000000000000d870d070c870907088708070487040703870007068706070287020701870c070b870b070000000000000a07098709071387130712870107008700071187110710870607058705070187010700870000000000000d870d070c870907088708070487040703870007068706070287020701870c070b870b070000000000000a07098709071387130712870107008700071187110710870607058705070187010700870000000000000d870d070c870907088708070487040703870007068706070287020701870c070b870b070000000000000a0709870907018401040084010700870007018401040084060705870507018701070087000000000000018401040084001300000000048704070387000706870607028702070187000000000000000000000000000000000000018401040084010700870007018401040084000000000000000000000000000000000000 i
private def rows7 (i : Nat) := finiteRow 7 15 i (codes7 i)

set_option maxRecDepth 4096 in
private theorem block7_0 : VerifiedRange rows7 0 24 :=
  verifyBlock rows7 0 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block7_24 : VerifiedRange rows7 24 48 :=
  verifyBlock rows7 24 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block7_48 : VerifiedRange rows7 48 72 :=
  verifyBlock rows7 48 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block7_72 : VerifiedRange rows7 72 96 :=
  verifyBlock rows7 72 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block7_96 : VerifiedRange rows7 96 120 :=
  verifyBlock rows7 96 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block7_120 : VerifiedRange rows7 120 144 :=
  verifyBlock rows7 120 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block7_144 : VerifiedRange rows7 144 168 :=
  verifyBlock rows7 144 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block7_168 : VerifiedRange rows7 168 192 :=
  verifyBlock rows7 168 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block7_192 : VerifiedRange rows7 192 216 :=
  verifyBlock rows7 192 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block7_216 : VerifiedRange rows7 216 240 :=
  verifyBlock rows7 216 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block7_240 : VerifiedRange rows7 240 264 :=
  verifyBlock rows7 240 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block7_264 : VerifiedRange rows7 264 288 :=
  verifyBlock rows7 264 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block7_288 : VerifiedRange rows7 288 312 :=
  verifyBlock rows7 288 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block7_312 : VerifiedRange rows7 312 336 :=
  verifyBlock rows7 312 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block7_336 : VerifiedRange rows7 336 360 :=
  verifyBlock rows7 336 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block7_360 : VerifiedRange rows7 360 384 :=
  verifyBlock rows7 360 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block7_384 : VerifiedRange rows7 384 408 :=
  verifyBlock rows7 384 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block7_408 : VerifiedRange rows7 408 432 :=
  verifyBlock rows7 408 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block7_432 : VerifiedRange rows7 432 456 :=
  verifyBlock rows7 432 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block7_456 : VerifiedRange rows7 456 480 :=
  verifyBlock rows7 456 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block7_480 : VerifiedRange rows7 480 504 :=
  verifyBlock rows7 480 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block7_504 : VerifiedRange rows7 504 510 :=
  verifyBlock rows7 504 6 (by decide +kernel)

theorem small_prime_7 : ∀ i : Fin 510, finiteRow 7 15 i.val (codes7 i.val) = true := by
  intro i
  exact (joinRanges (joinRanges (joinRanges (joinRanges (joinRanges block7_0 block7_24) (joinRanges block7_48 block7_72)) (joinRanges (joinRanges block7_96 block7_120) (joinRanges block7_144 block7_168))) (joinRanges (joinRanges (joinRanges block7_192 block7_216) (joinRanges block7_240 block7_264)) (joinRanges (joinRanges block7_288 block7_312) (joinRanges block7_336 block7_360)))) (joinRanges (joinRanges (joinRanges block7_384 block7_408) (joinRanges block7_432 block7_456)) (joinRanges block7_480 block7_504))) i.val (Nat.zero_le _) i.isLt

def codes11 (i : Nat) : Nat := packedCode 0x108b100b0f8b100b0f8b0f0b048b040b038b0f0b0e8b0e0b2f8b2f0b2e8b240b238b230b028b020b018b180b178b170b018b010b008b010b008b000b000000000000000b158b150b208b200b1f8b0a0b098b090b1f8b1f0b1e8b090b088b080b088b080b078b130b128b120b1d8b1d0b1c8b070b068b060b118b110b108b000000000000108b100b0f8b100b0f8b0f0b048b040b038b0f0b0e8b0e0b2f8b2f0b2e8b240b238b230b028b020b018b180b178b170b018b010b008b010b008b000b000000000000000b158b150b208b200b1f8b0a0b098b090b1f8b1f0b1e8b090b088b080b088b080b078b130b128b120b1d8b1d0b1c8b070b068b060b118b110b108b000000000000108b100b0f8b100b0f8b0f0b048b040b038b0f0b0e8b0e0b2f8b2f0b2e8b240b238b230b028b020b018b180b178b170b018b010b008b010b008b000b000000000000000b158b150b208b200b1f8b0a0b098b090b1f8b1f0b1e8b090b088b080b088b080b078b130b128b120b1d8b1d0b1c8b070b068b060b118b110b108b000000000000108b100b0f8b100b0f8b0f0b048b040b038b0f0b0e8b0e0b2f8b2f0b2e8b240b238b230b028b020b018b180b178b170b018b010b008b010b008b000b000000000000000b158b150b0184010400840a0b098b090b018401040084090b088b080b088b080b078b001d00000000018401040084000000000000018401040084000000000000 i
private def rows11 (i : Nat) := finiteRow 11 105 i (codes11 i)

set_option maxRecDepth 4096 in
private theorem block11_0 : VerifiedRange rows11 0 24 :=
  verifyBlock rows11 0 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block11_24 : VerifiedRange rows11 24 48 :=
  verifyBlock rows11 24 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block11_48 : VerifiedRange rows11 48 72 :=
  verifyBlock rows11 48 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block11_72 : VerifiedRange rows11 72 96 :=
  verifyBlock rows11 72 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block11_96 : VerifiedRange rows11 96 120 :=
  verifyBlock rows11 96 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block11_120 : VerifiedRange rows11 120 144 :=
  verifyBlock rows11 120 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block11_144 : VerifiedRange rows11 144 168 :=
  verifyBlock rows11 144 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block11_168 : VerifiedRange rows11 168 192 :=
  verifyBlock rows11 168 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block11_192 : VerifiedRange rows11 192 216 :=
  verifyBlock rows11 192 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block11_216 : VerifiedRange rows11 216 240 :=
  verifyBlock rows11 216 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block11_240 : VerifiedRange rows11 240 264 :=
  verifyBlock rows11 240 24 (by decide +kernel)

theorem small_prime_11 : ∀ i : Fin 264, finiteRow 11 105 i.val (codes11 i.val) = true := by
  intro i
  exact (joinRanges (joinRanges (joinRanges (joinRanges block11_0 block11_24) (joinRanges block11_48 block11_72)) (joinRanges (joinRanges block11_96 block11_120) (joinRanges block11_144 block11_168))) (joinRanges (joinRanges block11_192 block11_216) block11_240)) i.val (Nat.zero_le _) i.isLt

def codes13 (i : Nat) : Nat := packedCode 0x1f0d1e8d1e0d000000000000090d088d080d048d040d038d000d338d330d088d080d078d1e0d1d8d1d0d268d260d258d150d148d140d108d100d0f8d0c0d0b8d0b0d2e8d2e0d2d8d100d0f8d0f0d018401040084000000000000 i
private def rows13 (i : Nat) := finiteRow 13 1155 i (codes13 i)

set_option maxRecDepth 4096 in
private theorem block13_0 : VerifiedRange rows13 0 24 :=
  verifyBlock rows13 0 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block13_24 : VerifiedRange rows13 24 45 :=
  verifyBlock rows13 24 21 (by decide +kernel)

theorem small_prime_13 : ∀ i : Fin 45, finiteRow 13 1155 i.val (codes13 i.val) = true := by
  intro i
  exact (joinRanges block13_0 block13_24) i.val (Nat.zero_le _) i.isLt

def codes17 (i : Nat) : Nat := packedCode 0x1121912111049104110391000000000000 i
private def rows17 (i : Nat) := finiteRow 17 15015 i (codes17 i)

set_option maxRecDepth 4096 in
private theorem block17_0 : VerifiedRange rows17 0 9 :=
  verifyBlock rows17 0 9 (by decide +kernel)

theorem small_prime_17 : ∀ i : Fin 9, finiteRow 17 15015 i.val (codes17 i.val) = true := by
  intro i
  exact block17_0 i.val (Nat.zero_le _) i.isLt

def codes19 (i : Nat) : Nat := packedCode 0x0 i
private def rows19 (i : Nat) := finiteRow 19 255255 i (codes19 i)

set_option maxRecDepth 4096 in
private theorem block19_0 : VerifiedRange rows19 0 3 :=
  verifyBlock rows19 0 3 (by decide +kernel)

theorem small_prime_19 : ∀ i : Fin 3, finiteRow 19 255255 i.val (codes19 i.val) = true := by
  intro i
  exact block19_0 i.val (Nat.zero_le _) i.isLt

def codes23 (i : Nat) : Nat := packedCode 0x0 i
private def rows23 (i : Nat) := finiteRow 23 4849845 i (codes23 i)

set_option maxRecDepth 4096 in
private theorem block23_0 : VerifiedRange rows23 0 3 :=
  verifyBlock rows23 0 3 (by decide +kernel)

theorem small_prime_23 : ∀ i : Fin 3, finiteRow 23 4849845 i.val (codes23 i.val) = true := by
  intro i
  exact block23_0 i.val (Nat.zero_le _) i.isLt

end OMA.EricksonBoundary

namespace OMA.EricksonBoundary

def TriangleGoal (c m : Nat) : Prop :=
  ∃ p L e d : Nat, 0 < p ∧ L%2=1 ∧ d ≤ L ∧ c=p*(3*L+e)+d+1 ∧
    3*L+e+d+1 < m ∧ p*(L+e)+d+1 < m ∧ ∀ i, 2 ≤ i → i ≤ p → ¬i ∣ m-1-d

private theorem factorial_eq (n : Nat) : factorial n=n.factorial := by
  induction n with
  | zero => rfl
  | succ n h => simp only [factorial,Nat.factorial_succ,h]

theorem finite_gives_triangle {c m p d : Nat} (valid : triangleParams c m p d) :
    TriangleGoal c m := by
  let b := (c-1-d)/p
  let L := 2*((b/3-1)/2)+1
  let e := b-3*L
  change 2 ≤ p ∧ 0 < L ∧ L % 2 = 1 ∧ d ≤ L ∧ e ≤ 5 ∧ b = 3*L+e ∧
    c = p*b+d+1 ∧ b+d+1 < m ∧ p*(L+e)+d+1 < m ∧
    (m-1-d).gcd (factorial p) = 1 at valid
  obtain ⟨hp,_,odd,markers,_,division,colors,fewL,fewR,co⟩ := valid
  refine ⟨p,L,e,d,by omega,odd,markers,?_,by omega,fewR,?_⟩
  · simpa only [← division] using colors
  · intro i two top hit
    have fi : i ∣ factorial p := by
      rw [factorial_eq]
      exact Nat.dvd_factorial (by omega) top
    have both := Nat.dvd_gcd hit fi
    rw [co] at both
    have := Nat.le_of_dvd (by decide : 0 < 1) both
    omega

theorem triangle_of_sieve {p N m c g : Nat} (least : LeastMissing g p)
    (cfg : SieveParameters p N) (big : 4*p^2*(N+1) ≤ g)
    (cg : c=m+g) (twice : 2*g ≤ c) (near : c ≤ 2*m) (gm : g ≤ m) :
    TriangleGoal c m := by
  obtain ⟨prime,odd,missing,_⟩ := least
  have p3 : 3 ≤ p := by have := prime.two_le; omega
  let r := (c-1)%p
  obtain ⟨h,hN,sifted⟩ := sifted_markers cfg r m
  let d := r+p*h
  obtain ⟨b,L,e,_,odd,_,markers,dm,divides,decomp,palette,left,right⟩ :=
    realize_sieved_marker p3 big twice near gm hN
  refine ⟨p,L,e,d,by omega,odd,markers,?_,?_,right,?_⟩
  · simpa only [← decomp] using palette
  · simpa only [← decomp] using left
  · exact no_divisor missing cg dm divides sifted

end OMA.EricksonBoundary

namespace Erickson.TriangleDirections

private theorem fin_ext {L : Nat} {x y : Fin L} (hv : x.val=y.val) : x=y := by
  cases x; cases y; cases hv; rfl

def back {L : Nat} (x h : Fin L) : Fin L :=
  ⟨if h.val ≤ x.val then x.val-h.val else L+x.val-h.val, by
    have := x.isLt
    have := h.isLt
    split <;> omega⟩

theorem back_left {L : Nat} (h x y : Fin L) (e : back x h=back y h) : x=y := by
  apply fin_ext
  have he := congrArg Fin.val e
  have hx := x.isLt
  have hy := y.isLt
  have hh := h.isLt
  simp only [back] at he
  split at he <;> split at he <;> omega

theorem back_right {L : Nat} (x h g : Fin L) (e : back x h=back x g) : h=g := by
  apply fin_ext
  have he := congrArg Fin.val e
  have hx := x.isLt
  have hh := h.isLt
  have hg := g.isLt
  simp only [back] at he
  split at he <;> split at he <;> omega

def twice {L : Nat} (h : Fin L) : Fin L :=
  ⟨if 2*h.val < L then 2*h.val else 2*h.val-L, by
    have := h.isLt
    split <;> omega⟩

theorem twice_inj {L : Nat} (odd : L%2=1) (h g : Fin L)
    (e : twice h=twice g) : h=g := by
  apply fin_ext
  have he := congrArg Fin.val e
  have hh := h.isLt
  have hg := g.isLt
  simp only [twice] at he
  split at he <;> split at he <;> omega

theorem back_twice {L : Nat} (x h : Fin L) : back (back x h) h=back x (twice h) := by
  apply fin_ext
  have hx := x.isLt
  have hh := h.isLt
  simp only [back,twice]
  by_cases a : h.val ≤ x.val <;> by_cases b : 2*h.val < L <;>
    simp only [a,b,↓reduceIte] <;> (first | rfl | (split <;> split <;> omega))

abbrev Side (L e : Nat) := Sum (Sum (Fin L) (Sum (Fin L) (Fin L))) (Fin e)

def label {L e : Nat} (h : Fin L) : Side L e → Sum (Fin L) (Fin e)
  | .inl (.inl x) => .inl x
  | .inl (.inr (.inl x)) => .inl (back x h)
  | .inl (.inr (.inr x)) => .inl (back (back x h) h)
  | .inr x => .inr x

private theorem first_second {L : Nat} (x y h g : Fin L)
    (a : x=back y h) (b : x=back y g) : h=g := back_right y h g (a.symm.trans b)

private theorem first_third {L : Nat} (odd : L%2=1) (x y h g : Fin L)
    (a : x=back (back y h) h) (b : x=back (back y g) g) : h=g := by
  rw [back_twice] at a b
  exact twice_inj odd h g (back_right y _ _ (a.symm.trans b))

private theorem second_third {L : Nat} (x y h g : Fin L)
    (a : back x h=back (back y h) h) (b : back x g=back (back y g) g) : h=g :=
  first_second x y h g (back_left h _ _ a) (back_left g _ _ b)

theorem unique_direction {L e : Nat} (odd : L%2=1) (u v : Side L e) (uv : u≠v)
    (h g : Fin L) (a : label h u=label h v) (b : label g u=label g v) : h=g := by
  rcases u with ((x|(x|x))|x) <;> rcases v with ((y|(y|y))|y) <;>
    simp only [ne_eq,label,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq] at a b uv
  all_goals first
    | exact False.elim a
    | exact False.elim (uv a)
    | exact False.elim (uv (back_left h _ _ a))
    | exact False.elim (uv (back_left h _ _ (back_left h _ _ a)))
    | exact first_second _ _ _ _ a b
    | exact first_second _ _ _ _ a.symm b.symm
    | exact first_third odd _ _ _ _ a b
    | exact first_third odd _ _ _ _ a.symm b.symm
    | exact second_third _ _ _ _ a b
    | exact second_third _ _ _ _ a.symm b.symm

end Erickson.TriangleDirections

namespace Erickson.TriangleDirections
open Finset

noncomputable def marker {L e d : ℕ} (hd : d ≤ L) (x y : Side L e) : Option (Fin d) :=
  open Classical in
  if a : ∃ h : Fin d, label (Fin.castLE hd h) x=label (Fin.castLE hd h) y
  then some a.choose else none

theorem marker_hit {L e d : ℕ} (odd : L%2=1) (hd : d ≤ L) {x y : Side L e}
    (xy : x≠y) (h : Fin d) (same : label (Fin.castLE hd h) x=label (Fin.castLE hd h) y) :
    marker hd x y=some h := by
  classical
  have ex : ∃ g : Fin d, label (Fin.castLE hd g) x=label (Fin.castLE hd g) y := ⟨h,same⟩
  simp only [marker,dif_pos ex,Option.some.injEq]
  have direction := unique_direction odd x y xy _ _ ex.choose_spec same
  exact Fin.ext (congrArg (fun t : Fin L => t.val) direction)

theorem marker_symmetric {L e d : ℕ} (odd : L%2=1) (hd : d ≤ L) (x y : Side L e) :
    marker hd x y=marker hd y x := by
  classical
  by_cases xy : x=y
  · subst y; rfl
  by_cases ex : ∃ g : Fin d, label (Fin.castLE hd g) x=label (Fin.castLE hd g) y
  · obtain ⟨h,same⟩ := ex
    rw [marker_hit odd hd xy h same,marker_hit odd hd (Ne.symm xy) h same.symm]
  · have ey : ¬∃ g : Fin d, label (Fin.castLE hd g) y=label (Fin.castLE hd g) x := by
      rintro ⟨g,gg⟩
      exact ex ⟨g,gg.symm⟩
    simp [marker,ex,ey]

noncomputable def markersSeen {L e d : ℕ} (hd : d ≤ L) (T : Finset (Side L e)) : Finset (Fin d) :=
  open Classical in
  (((T ×ˢ T).filter fun xy => xy.1≠xy.2).image fun xy => marker hd xy.1 xy.2).eraseNone

theorem mem_markersSeen {L e d : ℕ} (hd : d ≤ L) (T : Finset (Side L e)) (h : Fin d) :
    h∈markersSeen hd T ↔ ∃ x∈T, ∃ y∈T, x≠y ∧ marker hd x y=some h := by
  classical
  simp only [markersSeen,mem_eraseNone,mem_image,mem_filter,mem_product,Prod.exists]
  constructor
  · rintro ⟨x,y,⟨⟨hx,hy⟩,ne⟩,eq⟩
    exact ⟨x,hx,y,hy,ne,eq⟩
  · rintro ⟨x,hx,y,hy,ne,eq⟩
    exact ⟨x,y,⟨⟨hx,hy⟩,ne⟩,eq⟩

theorem all_markers_seen {L e d : ℕ} (odd : L%2=1) (hd : d ≤ L) (T : Finset (Side L e))
    (large : L+e < T.card) : markersSeen hd T=univ := by
  classical
  apply eq_univ_of_forall
  intro h
  let f := label (e:=e) (Fin.castLE hd h)
  have size : (univ : Finset (Fin L ⊕ Fin e)).card < T.card := by simpa using large
  obtain ⟨x,hx,y,hy,xy,same⟩ := exists_ne_map_eq_of_card_lt_of_maps_to size
    (fun x (_ : x∈T) => mem_univ (f x))
  exact (mem_markersSeen hd T h).mpr ⟨x,hx,y,hy,xy,marker_hit odd hd xy h same⟩

end Erickson.TriangleDirections

namespace Erickson.TriangleDirections
open Finset

abbrev Vertex (p L e : ℕ) := Option (Fin p ⊕ Side L e)
abbrev Shade (p L e d : ℕ) := Option ((Fin p × Side L e) ⊕ Fin d)

noncomputable def edge {p L e d : ℕ} (hd : d ≤ L) : Vertex p L e → Vertex p L e → Shade p L e d
  | some (.inl i),some (.inr j) => some (.inl (i,j))
  | some (.inr j),some (.inl i) => some (.inl (i,j))
  | some (.inr x),some (.inr y) => (marker hd x y).map Sum.inr
  | _,_ => none

theorem edge_sym {p L e d : ℕ} (odd : L%2=1) (hd : d ≤ L) (x y : Vertex p L e) :
    edge hd x y=edge hd y x := by
  rcases x with _|(i|x) <;> rcases y with _|(j|y) <;>
    first | rfl | exact congrArg (Option.map Sum.inr) (marker_symmetric odd hd _ _)

noncomputable def pal {p L e d : ℕ} (hd : d ≤ L) (U : Finset (Vertex p L e)) :
    Finset (Shade p L e d) :=
  open Classical in
  insert (edge hd none none) (((U ×ˢ U).filter fun xy => xy.1≠xy.2).image fun xy => edge hd xy.1 xy.2)

noncomputable def leftPart {p L e : ℕ} (U : Finset (Vertex p L e)) : Finset (Fin p) :=
  open Classical in univ.filter fun i => some (.inl i)∈U

noncomputable def rightPart {p L e : ℕ} (U : Finset (Vertex p L e)) : Finset (Side L e) :=
  open Classical in univ.filter fun j => some (.inr j)∈U

theorem pal_eq {p L e d : ℕ} (hd : d ≤ L) (U : Finset (Vertex p L e)) :
    pal hd U=(((leftPart U ×ˢ rightPart U).disjSum (markersSeen hd (rightPart U))).insertNone) := by
  classical
  let S := leftPart U
  let T := rightPart U
  let G := ((S ×ˢ T).disjSum (markersSeen hd T)).insertNone
  have left_mem (k : Shade p L e d) : k∈pal hd U ↔
      k=none ∨ ∃ x∈U, ∃ y∈U, x≠y ∧ edge hd x y=k :=
    OMA.R_opg_exact_colorings_of_graphs_R2_H1_R1.pal_mem (edge hd) (edge hd none none) k U
  ext k
  change k∈pal hd U ↔ k∈G
  rw [left_mem]
  constructor
  · rintro (rfl | ⟨x,hx,y,hy,xy,rfl⟩)
    · exact none_mem_insertNone
    · have cross (a : Fin p) (b : Side L e)
          (ha : some (.inl a : Fin p ⊕ Side L e)∈U) (hb : some (.inr b : Fin p ⊕ Side L e)∈U) :
          some (Sum.inl (a,b))∈G := by simp [G,S,T,leftPart,rightPart,ha,hb]
      have inside (a b : Side L e) (ha : some (.inr a : Fin p ⊕ Side L e)∈U)
          (hb : some (.inr b : Fin p ⊕ Side L e)∈U) (ne : a≠b) :
          (marker hd a b).map Sum.inr∈G := by
        cases hm : marker hd a b with
        | none => exact none_mem_insertNone
        | some h =>
          simp only [Option.map_some,G,some_mem_insertNone,inr_mem_disjSum,mem_markersSeen]
          exact ⟨a,by simpa [T,rightPart] using ha,b,by simpa [T,rightPart] using hb,ne,hm⟩
      rcases x with _|(a|a) <;> rcases y with _|(b|b) <;>
        first | exact none_mem_insertNone | exact cross _ _ hx hy | exact cross _ _ hy hx
              | exact inside _ _ hx hy (fun eq => xy (by rw [eq]))
  · intro hk
    rcases k with _|(⟨a,b⟩|h)
    · exact Or.inl rfl
    · obtain ⟨ha,hb⟩ : some (.inl a : Fin p ⊕ Side L e)∈U ∧ some (.inr b : Fin p ⊕ Side L e)∈U := by
        simpa only [G,some_mem_insertNone,inl_mem_disjSum,mem_product,S,T,leftPart,rightPart,
          mem_filter,mem_univ,true_and] using hk
      exact Or.inr ⟨_,ha,_,hb,by simp,rfl⟩
    · simp only [G,some_mem_insertNone,inr_mem_disjSum,mem_markersSeen,T,rightPart,
        mem_filter,mem_univ,true_and] at hk
      obtain ⟨x,hx,y,hy,xy,hm⟩ := hk
      exact Or.inr ⟨_,hx,_,hy,by simpa using xy,by simp [edge,hm]⟩

theorem side_card (L e : ℕ) : Fintype.card (Side L e)=3*L+e := by
  simp only [Side,Fintype.card_sum,Fintype.card_fin]
  omega

theorem triangle_pattern {p L e d m : ℕ} (odd : L%2=1) (hd : d ≤ L)
    (few_left : 3*L+e+d+1 < m)
    (few_right : p*(L+e)+d+1 < m)
    (reject : ∀ i : ℕ, 2 ≤ i → i ≤ p → ¬ i ∣ m-1-d) :
    (pal (p:=p) (e:=e) hd univ=univ) ∧
      ∀ U : Finset (Vertex p L e), (pal hd U).card≠m := by
  classical
  constructor
  · rw [pal_eq]
    have hl : leftPart (univ : Finset (Vertex p L e))=univ := by simp [leftPart]
    have hr : rightPart (univ : Finset (Vertex p L e))=univ := by simp [rightPart]
    rw [hl,hr,all_markers_seen odd hd univ (by rw [card_univ,side_card]; omega)]
    ext v
    rcases v with _|(⟨a,b⟩|h) <;> simp
  · intro U hm
    rw [pal_eq] at hm
    simp only [card_insertNone,card_disjSum,card_product] at hm
    let i := (leftPart U).card
    let j := (rightPart U).card
    let k := (markersSeen hd (rightPart U)).card
    change i*j+k+1=m at hm
    have ip : i ≤ p := by simpa [i] using (leftPart U).card_le_univ
    have jb : j ≤ 3*L+e := calc
      j ≤ Fintype.card (Side L e) := (rightPart U).card_le_univ
      _ = 3*L+e := side_card L e
    have kd : k ≤ d := by simpa [k] using (markersSeen hd (rightPart U)).card_le_univ
    have two : 2 ≤ i := by
      by_contra hi
      have h := Nat.mul_le_mul (show i ≤ 1 by omega) jb
      simp only [Nat.one_mul] at h
      omega
    have many : L+e < j := by
      by_contra h
      have h' := Nat.mul_le_mul ip (show j ≤ L+e by omega)
      omega
    have full : k=d := by
      simp [k,all_markers_seen odd hd (rightPart U) many]
    exact reject i two ip ⟨j,by omega⟩

end Erickson.TriangleDirections

namespace Erickson.TriangleDirections
open Finset
open OMA.R_opg_exact_colorings_of_graphs_R2
open OMA.R_opg_exact_colorings_of_graphs_R2_H1_R1

theorem avoid_by_triangles {p L e d c m : ℕ} (hp : 0 < p) (odd : L%2=1) (hd : d ≤ L)
    (hc : c=p*(3*L+e)+d+1) (few_left : 3*L+e+d+1 < m)
    (few_right : p*(L+e)+d+1 < m)
    (reject : ∀ i : ℕ, 2 ≤ i → i ≤ p → ¬i ∣ m-1-d) :
    ¬ OMA.S_opg_exact_colorings_of_graphs.P c m := by
  classical
  apply avoid_iff_finite.mpr
  refine transfer (V:=Fin p ⊕ Side L e) (C:=Shade p L e d) ?_ ?_ (edge hd) (edge_sym odd hd) ?_
  · simp only [Fintype.card_sum,Fintype.card_fin]
    have ha := Nat.le_mul_of_pos_right p (show 0 < 3*L+e by omega)
    have hb := Nat.le_mul_of_pos_left (3*L+e) hp
    omega
  · simp only [Shade,Fintype.card_option,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    rw [show L+(L+L)+e = 3*L+e by omega]
    omega
  · change pal hd univ=univ ∧ ∀ U : Finset (Vertex p L e), none∈U → (pal hd U).card≠m
    obtain ⟨all,avoid⟩ := triangle_pattern odd hd few_left few_right reject
    exact ⟨all,fun U _ => avoid U⟩

end Erickson.TriangleDirections

namespace OMA.EricksonBoundary

structure MarkedCase where
  c : Nat
  m : Nat
  a : Nat
  b : Nat
  r : Nat
  s : Nat
  qa : Bool
  qb : Bool
deriving Inhabited

def sideLo (q : Bool) (n r i : Nat) : Nat :=
  if q then (if i = 0 then 0 else 1) else i+r-n

def sideHi (q : Bool) (r i : Nat) : Nat :=
  if q then (if i = 0 then 0 else 1) else min i r

def markedEntry (w : MarkedCase) : Bool :=
  decide (0 < w.a ∧ 0 < w.b ∧ w.r ≤ w.a ∧ w.s ≤ w.b ∧ w.c = w.a*w.b+(w.r+w.s)+1) &&
  (!w.qa || decide (w.r=1)) && (!w.qb || decide (w.s=1)) &&
  (List.range (w.a+1)).all fun i =>
    (List.range (w.b+1)).all fun j =>
      let lo := i*j+sideLo w.qa w.a w.r i+sideLo w.qb w.b w.s j+1
      let hi := i*j+sideHi w.qa w.r i+sideHi w.qb w.s j+1
      decide (w.m < lo ∨ hi < w.m)

def markedCases : Array MarkedCase := #[
  ⟨12, 7, 1, 5, 1, 5, true, false⟩,
  ⟨15, 8, 3, 4, 1, 1, true, true⟩,
  ⟨16, 9, 1, 7, 1, 7, true, false⟩,
  ⟨18, 10, 3, 5, 1, 1, true, true⟩,
  ⟨21, 11, 2, 6, 2, 6, false, false⟩,
  ⟨24, 13, 1, 11, 1, 11, true, false⟩,
  ⟨27, 14, 3, 8, 1, 1, true, true⟩,
  ⟨28, 15, 1, 13, 1, 13, true, false⟩,
  ⟨32, 16, 5, 6, 0, 1, false, true⟩,
  ⟨33, 17, 5, 6, 1, 1, true, true⟩,
  ⟨36, 19, 3, 8, 3, 8, false, false⟩,
  ⟨42, 22, 3, 13, 1, 1, true, true⟩,
  ⟨44, 22, 4, 8, 3, 8, false, false⟩,
  ⟨45, 23, 5, 8, 4, 0, false, false⟩,
  ⟨46, 23, 5, 9, 0, 0, false, false⟩,
  ⟨47, 24, 5, 9, 0, 1, false, true⟩,
  ⟨48, 25, 5, 9, 1, 1, true, true⟩,
  ⟨18, 9, 4, 4, 0, 1, false, true⟩,
  ⟨19, 10, 4, 4, 1, 1, true, true⟩,
  ⟨20, 11, 3, 5, 0, 4, false, false⟩,
  ⟨25, 13, 4, 4, 4, 4, false, false⟩,
  ⟨26, 14, 5, 5, 0, 0, false, false⟩,
  ⟨36, 18, 5, 7, 0, 0, false, false⟩,
  ⟨37, 19, 5, 7, 0, 1, false, true⟩,
  ⟨38, 20, 5, 7, 1, 1, true, true⟩,
  ⟨49, 25, 4, 9, 3, 9, false, false⟩,
  ⟨50, 26, 5, 9, 4, 0, false, false⟩,
  ⟨55, 28, 4, 13, 1, 1, true, true⟩,
  ⟨56, 29, 1, 27, 1, 27, true, false⟩,
  ⟨72, 36, 5, 14, 0, 1, false, true⟩,
  ⟨73, 37, 5, 14, 1, 1, true, true⟩,
  ⟨84, 42, 9, 9, 1, 1, true, true⟩,
  ⟨85, 43, 4, 16, 4, 16, false, false⟩,
  ⟨108, 54, 7, 15, 1, 1, true, true⟩,
  ⟨169, 85, 9, 16, 9, 15, false, false⟩,
  ⟨170, 86, 13, 13, 0, 0, false, false⟩,
  ⟨230, 116, 7, 28, 6, 27, false, false⟩,
  ⟨30, 15, 4, 7, 0, 1, false, true⟩,
  ⟨31, 16, 4, 7, 1, 1, true, true⟩,
  ⟨32, 17, 3, 7, 3, 7, false, false⟩,
  ⟨62, 32, 7, 7, 6, 6, false, false⟩,
  ⟨182, 92, 7, 22, 6, 21, false, false⟩,
  ⟨240, 120, 7, 34, 0, 1, false, true⟩,
  ⟨241, 121, 7, 34, 1, 1, true, true⟩,
  ⟨242, 122, 9, 26, 7, 0, false, false⟩,
  ⟨360, 180, 7, 51, 0, 2, false, false⟩,
  ⟨361, 181, 7, 51, 1, 2, true, false⟩,
  ⟨421, 211, 7, 52, 6, 50, false, false⟩,
  ⟨422, 212, 9, 46, 7, 0, false, false⟩,
  ⟨840, 420, 9, 93, 0, 2, false, false⟩,
  ⟨841, 421, 9, 93, 1, 2, true, false⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem marked_cases_checked : ∀ i : Fin 51, markedEntry (markedCases[i.val]!) = true := by
  decide +kernel

structure HomogeneousCase where
  c : Nat
  m : Nat
  a : Nat
  b : Nat
  innerA : Nat
  tailA : Nat
  innerB : Nat
  tailB : Nat
  between : Nat
deriving Inhabited

def pickMode (mode count : Nat) : Nat :=
  if mode=0 then 0 else if mode=1 then min 1 count else count

def homogeneousColors (w : HomogeneousCase) (i j : Nat) : Nat :=
  1 + pickMode w.innerA (i*(i-1)/2) + pickMode w.tailA i +
  pickMode w.innerB (j*(j-1)/2) + pickMode w.tailB j + pickMode w.between (i*j)

def homogeneousEntry (w : HomogeneousCase) : Bool :=
  decide (homogeneousColors w w.a w.b = w.c) &&
  (List.range (w.a+1)).all fun i =>
    (List.range (w.b+1)).all fun j =>
      decide (homogeneousColors w i j ≠ w.m)

def homogeneousCases : Array HomogeneousCase := #[
  ⟨11, 6, 2, 2, 1, 2, 1, 2, 2⟩,
  ⟨12, 6, 3, 2, 1, 2, 0, 1, 2⟩,
  ⟨13, 7, 3, 2, 2, 0, 1, 2, 2⟩,
  ⟨14, 8, 3, 2, 1, 2, 1, 2, 2⟩,
  ⟨20, 10, 3, 3, 1, 2, 2, 2, 2⟩,
  ⟨22, 11, 5, 3, 0, 0, 2, 2, 2⟩,
  ⟨23, 12, 4, 3, 0, 2, 2, 2, 2⟩,
  ⟨24, 12, 4, 3, 1, 2, 2, 2, 2⟩,
  ⟨35, 18, 5, 3, 2, 2, 1, 2, 2⟩,
  ⟨48, 24, 6, 4, 2, 2, 1, 1, 2⟩,
  ⟨60, 30, 6, 6, 1, 1, 2, 2, 2⟩,
  ⟨61, 31, 11, 2, 2, 1, 1, 2, 1⟩,
  ⟨74, 38, 6, 6, 2, 1, 2, 2, 2⟩,
  ⟨109, 55, 12, 3, 2, 0, 2, 2, 2⟩,
  ⟨110, 56, 12, 3, 2, 1, 2, 2, 2⟩,
  ⟨168, 84, 13, 5, 2, 2, 2, 1, 2⟩,
  ⟨180, 90, 11, 8, 2, 0, 2, 2, 2⟩,
  ⟨181, 91, 10, 9, 2, 0, 2, 2, 2⟩,
  ⟨420, 210, 16, 13, 2, 0, 2, 2, 2⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem homogeneous_cases_checked : ∀ i : Fin 19,
    homogeneousEntry (homogeneousCases[i.val]!) = true := by decide +kernel

end OMA.EricksonBoundary

namespace OMA.EricksonBoundary

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem residual_coverage : ∀ i : Fin 70,
    (∃ j : Fin 51, let w := markedCases[j.val]!
       (w.c,w.m) = finiteExceptions[i.val]!) ∨
    (∃ j : Fin 19, let w := homogeneousCases[j.val]!
       (w.c,w.m) = finiteExceptions[i.val]!) := by
  decide +kernel

end OMA.EricksonBoundary

namespace OMA.EricksonBoundary

def ParentConstraint (c m : Nat) : Prop :=
  let possible := fun (q : Bool) (n k i u : Nat) =>
    if q then u = (if i = 0 then 0 else 1) else
      u ≤ i ∧ u ≤ k ∧ i + k ≤ n + u
  ∀ (a b r s : Nat) (qa qb : Bool), 0 < a → 0 < b → r ≤ a → s ≤ b →
    c = a*b+(r+s)+1 → (qa = true → r = 1) → (qb = true → s = 1) →
    ∃ i ≤ a, ∃ j ≤ b, ∃ u v : Nat, possible qa a r i u ∧
      possible qb b s j v ∧ i*j+(u+v)+1=m

private theorem marked_side_bounds (q : Bool) (n r i u : Nat)
    (hu : if q then u = (if i=0 then 0 else 1)
      else u ≤ i ∧ u ≤ r ∧ i+r ≤ n+u) :
    sideLo q n r i ≤ u ∧ u ≤ sideHi q r i := by
  cases q <;> simp [sideLo, sideHi] at hu ⊢ <;> omega

theorem marked_parent_impossible (w : MarkedCase) (hw : markedEntry w = true) :
    ¬ ParentConstraint w.c w.m := by
  intro h
  unfold markedEntry at hw
  simp only [Bool.and_eq_true] at hw
  have raw : decide (0 < w.a ∧ 0 < w.b ∧ w.r ≤ w.a ∧ w.s ≤ w.b ∧
      w.c = w.a*w.b+(w.r+w.s)+1) = true := by tauto
  obtain ⟨ha, hb, hr, hs, hc⟩ := of_decide_eq_true raw
  have flagA : (!w.qa || decide (w.r = 1)) = true := by tauto
  have flagB : (!w.qb || decide (w.s = 1)) = true := by tauto
  have hqa : w.qa = true → w.r = 1 := by
    intro e
    simpa [e] using flagA
  have hqb : w.qb = true → w.s = 1 := by
    intro e
    simpa [e] using flagB
  have rows : (List.range (w.a+1)).all (fun i =>
      (List.range (w.b+1)).all fun j =>
        let lo := i*j + sideLo w.qa w.a w.r i + sideLo w.qb w.b w.s j + 1
        let hi := i*j + sideHi w.qa w.r i + sideHi w.qb w.s j + 1
        decide (w.m < lo ∨ hi < w.m)) = true := by tauto
  obtain ⟨i, hi, j, hj, u, v, hu, hv, eq⟩ :=
    h w.a w.b w.r w.s w.qa w.qb ha hb hr hs hc hqa hqb
  have imem : i ∈ List.range (w.a+1) := List.mem_range.mpr (by omega)
  have jmem : j ∈ List.range (w.b+1) := List.mem_range.mpr (by omega)
  have row := List.all_eq_true.mp rows i imem
  have outside := of_decide_eq_true (List.all_eq_true.mp row j jmem)
  have bu := marked_side_bounds w.qa w.a w.r i u hu
  have bv := marked_side_bounds w.qb w.b w.s j v hv
  omega

end OMA.EricksonBoundary

namespace Erickson.Homogeneous

open Finset

inductive Mode where
  | off | shared | unique
deriving DecidableEq

def Mode.count : Mode → Nat → Nat
  | .off, _ => 0
  | .shared, n => if 0 < n then 1 else 0
  | .unique, n => n

def Mode.paint {A : Type*} : Mode → A → Option (Option A)
  | .off, _ => none
  | .shared, _ => some none
  | .unique, a => some (some a)

def Mode.support {A : Type*} [DecidableEq A] (m : Mode) (s : Finset A) :
    Finset (Option A) :=
  match m with
  | .off => ∅
  | .shared => if s.Nonempty then {none} else ∅
  | .unique => s.image some

theorem Mode.mem_support {A : Type*} [DecidableEq A] (m : Mode) (s : Finset A) (q : Option A) :
    q ∈ m.support s ↔ ∃ x ∈ s, m.paint x = some q := by
  cases m with
  | off => simp [Mode.support, Mode.paint]
  | unique => simp [Mode.support, Mode.paint, Finset.mem_image]
  | shared =>
    by_cases hs : s.Nonempty
    · obtain ⟨w, hw⟩ := hs
      simp only [Mode.support, Mode.paint, if_pos (show s.Nonempty from ⟨w, hw⟩), Finset.mem_singleton,
        Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨w, hw, rfl⟩
      · rintro ⟨_, _, h⟩
        exact h.symm
    · have hz : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      subst s
      simp [Mode.support, Mode.paint]

theorem Mode.card_support {A : Type*} [DecidableEq A] (m : Mode) (s : Finset A) :
    (m.support s).card = m.count s.card := by
  cases m with
  | off => simp [Mode.support, Mode.count]
  | unique =>
    change (s.image some).card = s.card
    exact Finset.card_image_of_injective _ (fun _ _ e => Option.some.inj e)
  | shared =>
    by_cases hs : s.Nonempty
    · simp [Mode.support, Mode.count, hs, Finset.card_pos.mpr hs]
    · have hz : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      subst s
      simp [Mode.support, Mode.count]

theorem pair_tokens {A : Type*} [DecidableEq A] {S w : Finset A} :
    w ∈ S.powersetCard 2 ↔ ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ ({i,j} : Finset A) = w := by
  rw [Finset.mem_powersetCard]
  constructor
  · rintro ⟨hs,hc⟩
    obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp hc
    exact ⟨i,hs (by simp),j,hs (by simp),hij,rfl⟩
  · rintro ⟨i,hi,j,hj,hij,rfl⟩
    refine ⟨?_, Finset.card_pair hij⟩
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hi
    · exact hj

structure Modes where
  leftEdges : Mode
  leftMarks : Mode
  rightEdges : Mode
  rightMarks : Mode
  cross : Mode

abbrev Raw (A B : Type*) :=
  (Finset A) ⊕ (A ⊕ ((Finset B) ⊕ (B ⊕ (A × B))))

abbrev Colored (A B : Type*) :=
  (Option (Finset A)) ⊕ ((Option A) ⊕ ((Option (Finset B)) ⊕ ((Option B) ⊕ Option (A × B))))

def rawPalette {A B : Type*} [DecidableEq A] [DecidableEq B] (S : Finset A) (T : Finset B) :
    Finset (Raw A B) :=
  (S.powersetCard 2).disjSum (S.disjSum ((T.powersetCard 2).disjSum (T.disjSum (S ×ˢ T))))

def palette {A B : Type*} [DecidableEq A] [DecidableEq B] (g : Modes) (S : Finset A) (T : Finset B) :
    Finset (Option (Colored A B)) :=
  ((g.leftEdges.support (S.powersetCard 2)).disjSum
    ((g.leftMarks.support S).disjSum ((g.rightEdges.support (T.powersetCard 2)).disjSum
      ((g.rightMarks.support T).disjSum (g.cross.support (S ×ˢ T)))))).insertNone

def Modes.mass (g : Modes) (a b : Nat) :=
  g.leftEdges.count (a.choose 2) + (g.leftMarks.count a +
    (g.rightEdges.count (b.choose 2) + (g.rightMarks.count b + g.cross.count (a*b)))) + 1

theorem palette_card {A B : Type*} [DecidableEq A] [DecidableEq B]
    (g : Modes) (S : Finset A) (T : Finset B) :
    (palette g S T).card = g.mass S.card T.card := by
  simp only [palette, Modes.mass, Finset.card_insertNone, Finset.card_disjSum,
    Mode.card_support, Finset.card_powersetCard, Finset.card_product]

end Erickson.Homogeneous

namespace Erickson.Homogeneous

open Finset

abbrev Vertex (A B : Type*) := Option (A ⊕ B)

def leftSet {A B : Type*} [Fintype A] [DecidableEq A] [DecidableEq B]
    (U : Finset (Vertex A B)) : Finset A := univ.filter fun i => some (.inl i) ∈ U

def rightSet {A B : Type*} [Fintype B] [DecidableEq A] [DecidableEq B]
    (U : Finset (Vertex A B)) : Finset B := univ.filter fun j => some (.inr j) ∈ U

def pattern {A B : Type*} [DecidableEq A] [DecidableEq B] :
    Vertex A B → Vertex A B → Option (Raw A B)
  | none,none => none
  | none,some (.inl i) | some (.inl i),none => some (.inr (.inl i))
  | none,some (.inr j) | some (.inr j),none => some (.inr (.inr (.inr (.inl j))))
  | some (.inl i),some (.inl j) => some (.inl {i,j})
  | some (.inr i),some (.inr j) => some (.inr (.inr (.inl {i,j})))
  | some (.inl i),some (.inr j) | some (.inr j),some (.inl i) =>
    some (.inr (.inr (.inr (.inr (i,j)))))

theorem pattern_symm {A B : Type*} [DecidableEq A] [DecidableEq B]
    (u v : Vertex A B) : pattern u v = pattern v u := by
  rcases u with _ | (i|j) <;> rcases v with _ | (k|l) <;> simp [pattern,Finset.pair_comm]

theorem raw_realized {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (U : Finset (Vertex A B)) (hu : none ∈ U) (w : Raw A B) :
    w ∈ rawPalette (leftSet U) (rightSet U) ↔
      ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧ pattern x y = some w := by
  constructor
  · intro h
    rcases w with q | (i | (q | (j | ⟨i,j⟩)))
    · have hq : q ∈ (leftSet U).powersetCard 2 := by simpa [rawPalette] using h
      obtain ⟨i,hi,j,hj,hn,e⟩ := pair_tokens.mp hq
      exact ⟨some (.inl i),by simpa [leftSet] using hi,some (.inl j),by simpa [leftSet] using hj,
        by simpa using hn,congrArg (fun k => some (Sum.inl k)) e⟩
    · exact ⟨none,hu,some (.inl i),by simpa [rawPalette,leftSet] using h,by simp,rfl⟩
    · have hq : q ∈ (rightSet U).powersetCard 2 := by simpa [rawPalette] using h
      obtain ⟨i,hi,j,hj,hn,e⟩ := pair_tokens.mp hq
      exact ⟨some (.inr i),by simpa [rightSet] using hi,some (.inr j),by simpa [rightSet] using hj,
        by simpa using hn,congrArg (fun k => some (Sum.inr (Sum.inr (Sum.inl k)))) e⟩
    · exact ⟨none,hu,some (.inr j),by simpa [rawPalette,rightSet] using h,by simp,rfl⟩
    · have mem : some (.inl i : A ⊕ B) ∈ U ∧ some (.inr j : A ⊕ B) ∈ U := by
        simpa [rawPalette,leftSet,rightSet] using h
      exact ⟨_,mem.1,_,mem.2,by simp,rfl⟩
  · rintro ⟨x,hx,y,hy,hn,he⟩
    rcases x with _ | (i|j) <;> rcases y with _ | (k|l)
    · exact (hn rfl).elim
    · simp only [pattern, Option.some.injEq] at he
      subst w
      simpa [rawPalette,leftSet] using hy
    · simp only [pattern, Option.some.injEq] at he
      subst w
      simpa [rawPalette,rightSet] using hy
    · simp only [pattern, Option.some.injEq] at he
      subst w
      simpa [rawPalette,leftSet] using hx
    · simp only [pattern, Option.some.injEq] at he
      subst w
      simp only [rawPalette,inl_mem_disjSum,pair_tokens]
      exact ⟨i,by simpa [leftSet] using hx,k,by simpa [leftSet] using hy,by simpa using hn,rfl⟩
    · simp only [pattern, Option.some.injEq] at he
      subst w
      simp [rawPalette,leftSet,rightSet,hx,hy]
    · simp only [pattern, Option.some.injEq] at he
      subst w
      simpa [rawPalette,rightSet] using hx
    · simp only [pattern, Option.some.injEq] at he
      subst w
      simp [rawPalette,leftSet,rightSet,hx,hy]
    · simp only [pattern, Option.some.injEq] at he
      subst w
      simp only [rawPalette,inr_mem_disjSum,inl_mem_disjSum,pair_tokens]
      exact ⟨j,by simpa [rightSet] using hx,l,by simpa [rightSet] using hy,by simpa using hn,rfl⟩

def render {A B : Type*} (g : Modes) : Raw A B → Option (Colored A B)
  | .inl (x) => (g.leftEdges.paint x).map (fun z => .inl (z))
  | .inr (.inl (x)) => (g.leftMarks.paint x).map (fun z => .inr (.inl (z)))
  | .inr (.inr (.inl (x))) => (g.rightEdges.paint x).map (fun z => .inr (.inr (.inl (z))))
  | .inr (.inr (.inr (.inl (x)))) => (g.rightMarks.paint x).map (fun z => .inr (.inr (.inr (.inl (z)))))
  | .inr (.inr (.inr (.inr (x)))) => (g.cross.paint x).map (fun z => .inr (.inr (.inr (.inr (z)))))

theorem rendered_mem {A B : Type*} [DecidableEq A] [DecidableEq B]
    (g : Modes) (S : Finset A) (T : Finset B) (q : Colored A B) :
    some q ∈ palette g S T ↔ ∃ w ∈ rawPalette S T, render g w = some q := by
  constructor
  · intro h
    rcases q with z | (z | (z | (z | z)))
    · simp only [palette,some_mem_insertNone,inl_mem_disjSum,Mode.mem_support] at h
      obtain ⟨x,hx,he⟩ := h
      exact ⟨.inl (x),by simpa [rawPalette] using hx,by simp [render,he]⟩
    · simp only [palette,some_mem_insertNone,inl_mem_disjSum,inr_mem_disjSum,Mode.mem_support] at h
      obtain ⟨x,hx,he⟩ := h
      exact ⟨.inr (.inl (x)),by simpa [rawPalette] using hx,by simp [render,he]⟩
    · simp only [palette,some_mem_insertNone,inl_mem_disjSum,inr_mem_disjSum,Mode.mem_support] at h
      obtain ⟨x,hx,he⟩ := h
      exact ⟨.inr (.inr (.inl (x))),by simpa [rawPalette] using hx,by simp [render,he]⟩
    · simp only [palette,some_mem_insertNone,inl_mem_disjSum,inr_mem_disjSum,Mode.mem_support] at h
      obtain ⟨x,hx,he⟩ := h
      exact ⟨.inr (.inr (.inr (.inl (x)))),by simpa [rawPalette] using hx,by simp [render,he]⟩
    · simp only [palette,some_mem_insertNone,inr_mem_disjSum,Mode.mem_support] at h
      obtain ⟨x,hx,he⟩ := h
      exact ⟨.inr (.inr (.inr (.inr (x)))),by simpa [rawPalette] using hx,by simp [render,he]⟩
  · rintro ⟨w,hw,he⟩
    rcases w with x | (x | (x | (x | x)))
    · cases hx : g.leftEdges.paint x with
      | none => simp [render,hx] at he
      | some z =>
        simp only [render,hx,Option.map_some,Option.some.injEq] at he
        subst q
        simp only [palette,some_mem_insertNone,inl_mem_disjSum,Mode.mem_support]
        exact ⟨x,by simpa [rawPalette] using hw,hx⟩
    · cases hx : g.leftMarks.paint x with
      | none => simp [render,hx] at he
      | some z =>
        simp only [render,hx,Option.map_some,Option.some.injEq] at he
        subst q
        simp only [palette,some_mem_insertNone,inl_mem_disjSum,inr_mem_disjSum,Mode.mem_support]
        exact ⟨x,by simpa [rawPalette] using hw,hx⟩
    · cases hx : g.rightEdges.paint x with
      | none => simp [render,hx] at he
      | some z =>
        simp only [render,hx,Option.map_some,Option.some.injEq] at he
        subst q
        simp only [palette,some_mem_insertNone,inl_mem_disjSum,inr_mem_disjSum,Mode.mem_support]
        exact ⟨x,by simpa [rawPalette] using hw,hx⟩
    · cases hx : g.rightMarks.paint x with
      | none => simp [render,hx] at he
      | some z =>
        simp only [render,hx,Option.map_some,Option.some.injEq] at he
        subst q
        simp only [palette,some_mem_insertNone,inl_mem_disjSum,inr_mem_disjSum,Mode.mem_support]
        exact ⟨x,by simpa [rawPalette] using hw,hx⟩
    · cases hx : g.cross.paint x with
      | none => simp [render,hx] at he
      | some z =>
        simp only [render,hx,Option.map_some,Option.some.injEq] at he
        subst q
        simp only [palette,some_mem_insertNone,inr_mem_disjSum,Mode.mem_support]
        exact ⟨x,by simpa [rawPalette] using hw,hx⟩

def edge {A B : Type*} [DecidableEq A] [DecidableEq B]
    (g : Modes) (u v : Vertex A B) : Option (Colored A B) :=
  if u=v then none else (pattern u v).bind (render g)

theorem edge_symm {A B : Type*} [DecidableEq A] [DecidableEq B]
    (g : Modes) (u v : Vertex A B) : edge g u v = edge g v u := by
  by_cases h : u=v
  · subst v
    rfl
  · have hvu : v ≠ u := Ne.symm h
    simp only [edge,if_neg h,if_neg hvu]
    rw [pattern_symm u v]

def realized {V C : Type*} [DecidableEq V] [DecidableEq C]
    (edgeFn : V → V → C) (base : C) (U : Finset V) :=
  insert base (((U ×ˢ U).filter fun z => z.1 ≠ z.2).image (fun z => edgeFn z.1 z.2))

theorem mem_realized {V C : Type*} [DecidableEq V] [DecidableEq C]
    (edgeFn : V → V → C) (base q : C) (U : Finset V) :
    q ∈ realized edgeFn base U ↔ q=base ∨ ∃ u ∈ U, ∃ v ∈ U, u≠v ∧ edgeFn u v=q := by
  simp only [realized,mem_insert,mem_image,mem_filter,mem_product,Prod.exists]
  aesop

theorem exact_palette {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    [DecidableEq (Option (Colored A B))]
    (g : Modes) (U : Finset (Vertex A B)) (hu : none ∈ U) :
    realized (edge g) none U = palette g (leftSet U) (rightSet U) := by
  ext q
  cases q with
  | none => simp [realized,palette]
  | some q =>
    rw [mem_realized, rendered_mem]
    simp only [Option.some_ne_none,false_or]
    constructor
    · rintro ⟨u,hu',v,hv,hn,e⟩
      cases h : pattern u v with
      | none => simp [edge,hn,h] at e
      | some w =>
        exact ⟨w,(raw_realized U hu w).mpr ⟨u,hu',v,hv,hn,h⟩,by simpa [edge,hn,h] using e⟩
    · rintro ⟨w,hw,e⟩
      obtain ⟨u,hu',v,hv,hn,h⟩ := (raw_realized U hu w).mp hw
      exact ⟨u,hu',v,hv,hn,by simpa [edge,hn,h] using e⟩

theorem actual_palette_card {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    [DecidableEq (Option (Colored A B))]
    (g : Modes) (U : Finset (Vertex A B)) (hu : none ∈ U) :
    (realized (edge g) none U).card = g.mass (leftSet U).card (rightSet U).card := by
  rw [exact_palette g U hu,palette_card]

end Erickson.Homogeneous

namespace Erickson.Homogeneous

open Finset
open OMA.S_opg_exact_colorings_of_graphs
open OMA.R_opg_exact_colorings_of_graphs_R2
open OMA.R_opg_exact_colorings_of_graphs_R2_H1_R1

theorem homogeneous {a b c m : Nat} (g : Modes) (hn : a+b ≤ 2*c)
    (hc : g.mass a b = c)
    (ok : ∀ i : Fin (a+1), ∀ j : Fin (b+1), g.mass i.val j.val ≠ m) : ¬ P c m := by
  classical
  let W := Vertex (Fin a) (Fin b)
  let K : Finset (Option (Colored (Fin a) (Fin b))) := realized (edge g) none (univ : Finset W)
  have belongs (u v : W) : edge g u v ∈ K := by
    change edge g u v ∈ realized (edge g) none univ
    rw [mem_realized]
    by_cases eq : u=v
    · left
      simp [edge,eq]
    · exact Or.inr ⟨u,mem_univ _,v,mem_univ _,eq,rfl⟩
  let e (u v : W) : ↥K := ⟨edge g u v,belongs u v⟩
  have e_base : (e none none).val = none := by simp [e,edge]
  have lift_mem (U : Finset W) (q : ↥K) :
      q ∈ realized e (e none none) U ↔ q.val ∈ realized (edge g) none U := by
    rw [mem_realized,mem_realized]
    constructor
    · rintro (hq | ⟨u,hu,v,hv,ne,col⟩)
      · exact Or.inl ((congrArg (fun z : ↥K => z.val) hq).trans e_base)
      · exact Or.inr ⟨u,hu,v,hv,ne,congrArg (fun z : ↥K => z.val) col⟩
    · rintro (hq | ⟨u,hu,v,hv,ne,col⟩)
      · exact Or.inl (Subtype.ext (hq.trans e_base.symm))
      · exact Or.inr ⟨u,hu,v,hv,ne,Subtype.ext col⟩
  have incl (U : Finset W) : realized (edge g) none U ⊆ K := by
    intro q h
    rw [mem_realized] at h
    rcases h with rfl | ⟨u,_,v,_,_,rfl⟩
    · exact Finset.mem_insert_self _ _
    · exact belongs u v
  have im (U : Finset W) :
      (realized e (e none none) U).image Subtype.val = realized (edge g) none U := by
    ext q
    rw [mem_image]
    constructor
    · rintro ⟨q',hq,rfl⟩
      exact (lift_mem U q').mp hq
    · intro hq
      exact ⟨⟨q,incl U hq⟩,(lift_mem U ⟨q,incl U hq⟩).mpr hq,rfl⟩
  have whole : K.card = c := by
    change (realized (edge g) none (univ : Finset W)).card = c
    rw [actual_palette_card g _ (mem_univ none)]
    simpa [W,leftSet,rightSet] using hc
  have cardK : Fintype.card ↥K = c := by simpa using whole
  apply avoid_iff_finite.mpr
  apply transfer (V := Fin a ⊕ Fin b) (by simpa using hn) cardK e
    (fun u v => Subtype.ext (edge_symm g u v))
  change realized e (e none none) univ = univ ∧
    ∀ U : Finset W, none ∈ U → (realized e (e none none) U).card ≠ m
  constructor
  · ext q
    exact iff_of_true ((lift_mem univ q).mpr q.property) (mem_univ q)
  · intro U hu
    rw [← card_image_of_injective _ Subtype.val_injective, im, actual_palette_card g U hu]
    have hl : (leftSet U).card ≤ a := by simpa using (Finset.card_le_univ (leftSet U))
    have hr : (rightSet U).card ≤ b := by simpa using (Finset.card_le_univ (rightSet U))
    exact ok ⟨_,Nat.lt_succ_of_le hl⟩ ⟨_,Nat.lt_succ_of_le hr⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem case_11_6 : ¬ P 11 6 :=
  homogeneous (a := 2) (b := 2) ⟨.shared,.unique,.shared,.unique,.unique⟩
    (by decide) (by decide) (by decide)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem case_12_6 : ¬ P 12 6 :=
  homogeneous (a := 3) (b := 2) ⟨.shared,.unique,.off,.shared,.unique⟩
    (by decide) (by decide) (by decide)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem case_13_7 : ¬ P 13 7 :=
  homogeneous (a := 3) (b := 2) ⟨.unique,.off,.shared,.unique,.unique⟩
    (by decide) (by decide) (by decide)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem case_14_8 : ¬ P 14 8 :=
  homogeneous (a := 3) (b := 2) ⟨.shared,.unique,.shared,.unique,.unique⟩
    (by decide) (by decide) (by decide)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem case_20_10 : ¬ P 20 10 :=
  homogeneous (a := 3) (b := 3) ⟨.shared,.unique,.unique,.unique,.unique⟩
    (by decide) (by decide) (by decide)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem case_22_11 : ¬ P 22 11 :=
  homogeneous (a := 5) (b := 3) ⟨.off,.off,.unique,.unique,.unique⟩
    (by decide) (by decide) (by decide)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem case_23_12 : ¬ P 23 12 :=
  homogeneous (a := 4) (b := 3) ⟨.off,.unique,.unique,.unique,.unique⟩
    (by decide) (by decide) (by decide)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem case_24_12 : ¬ P 24 12 :=
  homogeneous (a := 4) (b := 3) ⟨.shared,.unique,.unique,.unique,.unique⟩
    (by decide) (by decide) (by decide)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem case_35_18 : ¬ P 35 18 :=
  homogeneous (a := 5) (b := 3) ⟨.unique,.unique,.shared,.unique,.unique⟩
    (by decide) (by decide) (by decide)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem case_48_24 : ¬ P 48 24 :=
  homogeneous (a := 6) (b := 4) ⟨.unique,.unique,.shared,.shared,.unique⟩
    (by decide) (by decide) (by decide)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem case_60_30 : ¬ P 60 30 :=
  homogeneous (a := 6) (b := 6) ⟨.shared,.shared,.unique,.unique,.unique⟩
    (by decide) (by decide) (by decide)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem case_61_31 : ¬ P 61 31 :=
  homogeneous (a := 11) (b := 2) ⟨.unique,.shared,.shared,.unique,.shared⟩
    (by decide) (by decide) (by decide)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem case_74_38 : ¬ P 74 38 :=
  homogeneous (a := 6) (b := 6) ⟨.unique,.shared,.unique,.unique,.unique⟩
    (by decide) (by decide) (by decide)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem case_109_55 : ¬ P 109 55 :=
  homogeneous (a := 12) (b := 3) ⟨.unique,.off,.unique,.unique,.unique⟩
    (by decide) (by decide) (by decide)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem case_110_56 : ¬ P 110 56 :=
  homogeneous (a := 12) (b := 3) ⟨.unique,.shared,.unique,.unique,.unique⟩
    (by decide) (by decide) (by decide)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem case_168_84 : ¬ P 168 84 :=
  homogeneous (a := 13) (b := 5) ⟨.unique,.unique,.unique,.shared,.unique⟩
    (by decide) (by decide) (by decide)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem case_180_90 : ¬ P 180 90 :=
  homogeneous (a := 11) (b := 8) ⟨.unique,.off,.unique,.unique,.unique⟩
    (by decide) (by decide) (by decide)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem case_181_91 : ¬ P 181 91 :=
  homogeneous (a := 10) (b := 9) ⟨.unique,.off,.unique,.unique,.unique⟩
    (by decide) (by decide) (by decide)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem case_420_210 : ¬ P 420 210 :=
  homogeneous (a := 16) (b := 13) ⟨.unique,.off,.unique,.unique,.unique⟩
    (by decide) (by decide) (by decide)

end Erickson.Homogeneous

namespace Erickson.Homogeneous

theorem table_of_explicit (Q : Nat → Nat → Prop)
    (h11 : Q 11 6)
    (h12 : Q 12 6)
    (h13 : Q 13 7)
    (h14 : Q 14 8)
    (h20 : Q 20 10)
    (h22 : Q 22 11)
    (h23 : Q 23 12)
    (h24 : Q 24 12)
    (h35 : Q 35 18)
    (h48 : Q 48 24)
    (h60 : Q 60 30)
    (h61 : Q 61 31)
    (h74 : Q 74 38)
    (h109 : Q 109 55)
    (h110 : Q 110 56)
    (h168 : Q 168 84)
    (h180 : Q 180 90)
    (h181 : Q 181 91)
    (h420 : Q 420 210) :
    ∀ j : Fin 19, let w := OMA.EricksonBoundary.homogeneousCases[j.val]!
      Q w.c w.m := by
  refine Fin.cases h11 ?_
  refine Fin.cases h12 ?_
  refine Fin.cases h13 ?_
  refine Fin.cases h14 ?_
  refine Fin.cases h20 ?_
  refine Fin.cases h22 ?_
  refine Fin.cases h23 ?_
  refine Fin.cases h24 ?_
  refine Fin.cases h35 ?_
  refine Fin.cases h48 ?_
  refine Fin.cases h60 ?_
  refine Fin.cases h61 ?_
  refine Fin.cases h74 ?_
  refine Fin.cases h109 ?_
  refine Fin.cases h110 ?_
  refine Fin.cases h168 ?_
  refine Fin.cases h180 ?_
  refine Fin.cases h181 ?_
  refine Fin.cases h420 ?_
  exact fun j => j.elim0

end Erickson.Homogeneous

namespace Erickson.Homogeneous

theorem table_avoids : ∀ j : Fin 19,
    let w := OMA.EricksonBoundary.homogeneousCases[j.val]!
    ¬ OMA.S_opg_exact_colorings_of_graphs.P w.c w.m :=
  table_of_explicit (fun c m => ¬ OMA.S_opg_exact_colorings_of_graphs.P c m)
    case_11_6
    case_12_6
    case_13_7
    case_14_8
    case_20_10
    case_22_11
    case_23_12
    case_24_12
    case_35_18
    case_48_24
    case_60_30
    case_61_31
    case_74_38
    case_109_55
    case_110_56
    case_168_84
    case_180_90
    case_181_91
    case_420_210

end Erickson.Homogeneous

namespace OMA.EricksonBoundary

def FiniteOutcome (c m : Nat) : Prop :=
  TriangleGoal c m ∨ ¬ ParentConstraint c m ∨
    ∃ j : Fin 19, let w := homogeneousCases[j.val]!
      (w.c,w.m) = (c,m)

private theorem finite_exception_outcome {c m : Nat}
    (hm : (c,m) ∈ finiteExceptions) : FiniteOutcome c m := by
  obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp hm
  have len : finiteExceptions.length = 70 := by decide
  have he : finiteExceptions[j]! = (c,m) := by
    rw [getElem!_pos finiteExceptions j hj]
    exact eq
  rcases residual_coverage ⟨j,by omega⟩ with marked | other
  · obtain ⟨i,hi⟩ := marked
    have ident := hi.trans he
    have hc : (markedCases[i.val]!).c = c := congrArg Prod.fst ident
    have hcm : (markedCases[i.val]!).m = m := congrArg Prod.snd ident
    apply Or.inr ∘ Or.inl
    rw [← hc, ← hcm]
    exact marked_parent_impossible _ (marked_cases_checked i)
  · obtain ⟨i,hi⟩ := other
    exact Or.inr (Or.inr ⟨i,hi.trans he⟩)

private theorem row_outcome {p s k u code : Nat}
    (u3 : u < 3) (miss : ¬p ∣ s*k) (large : 10 < 2*(s*k)+u)
    (three : 3 ≤ s*k+u) (row : finiteRow p s (3*k+u) code = true) :
    FiniteOutcome (2*(s*k)+u) (s*k+u) := by
  have div3 : (3*k+u)/3 = k := by omega
  have mod3 : (3*k+u)%3 = u := by omega
  have nmod : ¬s*k%p = 0 := fun h => miss (Nat.dvd_of_mod_eq_zero h)
  simp only [finiteRow,div3,mod3,Bool.or_eq_true,Bool.and_eq_true,
    decide_eq_true_eq,List.contains_iff_mem] at row
  rcases row with ((((h|h)|h)|h)|h)
  · exact (nmod h).elim
  · omega
  · omega
  · exact Or.inl (finite_gives_triangle h.2)
  · exact finite_exception_outcome h

def smallCut : Nat → Nat
  | 3 => 108
  | 5 => 700
  | 7 => 2548
  | 11 => 9196
  | 13 => 16900
  | 17 => 35836
  | 19 => 218044
  | 23 => 2223916
  | _ => 0

theorem small_table_outcome {g p c m u : Nat}
    (least : LeastMissing g p) (p29 : p < 29) (below : g < smallCut p)
    (u3 : u < 3) (hc : c = 2*g+u) (hm : m = g+u)
    (large : 10 < c) (three : 3 ≤ m) : FiniteOutcome c m := by
  subst c
  subst m
  have miss := least.2.2.1
  have prior := least.2.2.2
  have stride5 (hp : 3 < p) : 3 ∣ g := by
    have curr := prior 3 hp (by decide) (by decide)
    exact curr
  have stride7 (hp : 5 < p) : 15 ∣ g := by
    have curr := prior 5 hp (by decide) (by decide)
    exact (show Nat.Coprime 3 5 by decide).mul_dvd_of_dvd_of_dvd (stride5 (by omega)) curr
  have stride11 (hp : 7 < p) : 105 ∣ g := by
    have curr := prior 7 hp (by decide) (by decide)
    exact (show Nat.Coprime 15 7 by decide).mul_dvd_of_dvd_of_dvd (stride7 (by omega)) curr
  have stride13 (hp : 11 < p) : 1155 ∣ g := by
    have curr := prior 11 hp (by decide) (by decide)
    exact (show Nat.Coprime 105 11 by decide).mul_dvd_of_dvd_of_dvd (stride11 (by omega)) curr
  have stride17 (hp : 13 < p) : 15015 ∣ g := by
    have curr := prior 13 hp (by decide) (by decide)
    exact (show Nat.Coprime 1155 13 by decide).mul_dvd_of_dvd_of_dvd (stride13 (by omega)) curr
  have stride19 (hp : 17 < p) : 255255 ∣ g := by
    have curr := prior 17 hp (by decide) (by decide)
    exact (show Nat.Coprime 15015 17 by decide).mul_dvd_of_dvd_of_dvd (stride17 (by omega)) curr
  have stride23 (hp : 19 < p) : 4849845 ∣ g := by
    have curr := prior 19 hp (by decide) (by decide)
    exact (show Nat.Coprime 255255 19 by decide).mul_dvd_of_dvd_of_dvd (stride19 (by omega)) curr
  rcases small_missing least p29 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · let k := g
    have eq : g = 1*k := (Nat.one_mul _).symm
    rw [eq] at miss large three ⊢
    have cap : g < 108 := below
    change k < 108 at cap
    exact row_outcome u3 miss large three (small_prime_3 ⟨3*k+u,by omega⟩)
  · obtain ⟨k,rfl⟩ := stride5 (by decide)
    have cap : 3*k < 700 := below
    exact row_outcome u3 miss large three (small_prime_5 ⟨3*k+u,by omega⟩)
  · obtain ⟨k,rfl⟩ := stride7 (by decide)
    have cap : 15*k < 2548 := below
    exact row_outcome u3 miss large three (small_prime_7 ⟨3*k+u,by omega⟩)
  · obtain ⟨k,rfl⟩ := stride11 (by decide)
    have cap : 105*k < 9196 := below
    exact row_outcome u3 miss large three (small_prime_11 ⟨3*k+u,by omega⟩)
  · obtain ⟨k,rfl⟩ := stride13 (by decide)
    have cap : 1155*k < 16900 := below
    exact row_outcome u3 miss large three (small_prime_13 ⟨3*k+u,by omega⟩)
  · obtain ⟨k,rfl⟩ := stride17 (by decide)
    have cap : 15015*k < 35836 := below
    exact row_outcome u3 miss large three (small_prime_17 ⟨3*k+u,by omega⟩)
  · obtain ⟨k,rfl⟩ := stride19 (by decide)
    have cap : 255255*k < 218044 := below
    exact row_outcome u3 miss large three (small_prime_19 ⟨3*k+u,by omega⟩)
  · obtain ⟨k,rfl⟩ := stride23 (by decide)
    have cap : 4849845*k < 2223916 := below
    exact row_outcome u3 miss large three (small_prime_23 ⟨3*k+u,by omega⟩)

theorem finite_boundary {g p N c m : Nat} (least : LeastMissing g p)
    (cases : (p=3 ∧ N=2) ∨ (p=5 ∧ N=6) ∨ (p=7 ∧ N=12) ∨
      (p=11 ∧ N=18) ∨ (p=13 ∧ N=24) ∨ (p=17 ∧ N=30) ∨
      (p=19 ∧ N=150) ∨ (p=23 ∧ N=1050))
    (small : g < 4*p^2*(N+1)) (hc : 10 < c) (hm : 3 ≤ m) (cg : c=m+g)
    (lower : c ≤ 2*m) (upper : 2*m ≤ c+2) (parent : ParentConstraint c m) :
    TriangleGoal c m ∨ ¬ OMA.S_opg_exact_colorings_of_graphs.P c m := by
  have hp : p < 29 ∧ 4*p^2*(N+1) = smallCut p := by
    rcases cases with h|h|h|h|h|h|h|h <;> obtain ⟨rfl,rfl⟩ := h <;> decide
  rw [hp.2] at small
  let u := 2*m-c
  have hu : u < 3 := by dsimp [u]; omega
  have ec : c=2*g+u := by dsimp [u]; omega
  have em : m=g+u := by dsimp [u]; omega
  rcases small_table_outcome least hp.1 small hu ec em hc hm with t|impossible|exceptional
  · exact Or.inl t
  · exact (impossible parent).elim
  · obtain ⟨i,h⟩ := exceptional
    have h1 : (homogeneousCases[i.val]!).c = c := congrArg Prod.fst h
    have h2 : (homogeneousCases[i.val]!).m = m := congrArg Prod.snd h
    apply Or.inr
    rw [← h1, ← h2]
    exact Erickson.Homogeneous.table_avoids i

end OMA.EricksonBoundary

namespace OMA.EricksonBoundary

private theorem triangle_refutes {c m : Nat} (goal : TriangleGoal c m) :
    ¬ OMA.S_opg_exact_colorings_of_graphs.P c m := by
  obtain ⟨p,L,e,d,hp,odd,hd,hc,left,right,reject⟩ := goal
  exact Erickson.TriangleDirections.avoid_by_triangles hp odd hd hc left right reject

private theorem small_configuration {g p : Nat} (least : LeastMissing g p)
    (small : p < 29) : ∃ (N : Nat) (_ : SieveParameters p N),
      (p=3 ∧ N=2) ∨ (p=5 ∧ N=6) ∨ (p=7 ∧ N=12) ∨ (p=11 ∧ N=18) ∨ (p=13 ∧ N=24) ∨ (p=17 ∧ N=30) ∨ (p=19 ∧ N=150) ∨ (p=23 ∧ N=1050) := by
  rcases small_missing least small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨2,configuration3,by decide⟩
  · exact ⟨6,configuration5,by decide⟩
  · exact ⟨12,configuration7,by decide⟩
  · exact ⟨18,configuration11,by decide⟩
  · exact ⟨24,configuration13,by decide⟩
  · exact ⟨30,configuration17,by decide⟩
  · exact ⟨150,configuration19,by decide⟩
  · exact ⟨1050,configuration23,by decide⟩

theorem boundary_lines : OMA.R_opg_exact_colorings_of_graphs_R2_H1_R1.H1 := by
  intro c m hc hm below near upper parent
  let g := c-m
  have hg : 0 < g := by dsimp [g]; omega
  have cg : c=m+g := by dsimp [g]; omega
  have twice : 2*g ≤ c := by dsimp [g]; omega
  have gm : g ≤ m := by dsimp [g]; omega
  obtain ⟨p,least⟩ := exists_least_missing g hg
  by_cases large_prime : 29 ≤ p
  · obtain ⟨N,cfg,threshold⟩ := large_configuration hg least large_prime
    exact triangle_refutes (triangle_of_sieve least cfg threshold cg twice near gm)
  obtain ⟨N,cfg,cases⟩ := small_configuration least (by omega)
  by_cases threshold : 4*p^2*(N+1) ≤ g
  · exact triangle_refutes (triangle_of_sieve least cfg threshold cg twice near gm)
  exact (finite_boundary least cases (by omega) hc hm cg near upper parent).elim
    triangle_refutes id

end OMA.EricksonBoundary

theorem opg_exact_colorings_of_graphs_R2_H1_case1Proof : OMA.R_opg_exact_colorings_of_graphs_R2_H1_R1.H1 :=
  OMA.EricksonBoundary.boundary_lines

end OMACombCase1

namespace OMACombCase2

namespace Erickson.Cutoffs

theorem quotient_cut {g p P z : Nat} (bound : 48*p^2 ≤ P) (hz : 0 < z)
    (split : g=P*z) : 4*p^2*(5*(2*z)+1) ≤ g := by
  have h1 := Nat.mul_le_mul_right z bound
  have h2 := Nat.mul_le_mul_left (p^2) (show 1 ≤ z by omega)
  have lhs : 4*p^2*(5*(2*z)+1) = 40*(p^2*z) + 4*p^2 := by
    rw [Nat.mul_add, Nat.mul_one]
    congr 1
    calc
      4 * p^2 * (5 * (2*z)) = (4*5*2)*(p^2*z) := by ac_rfl
      _ = _ := by rfl
  have rhs : 48 * p^2 * z = 48 * (p^2 * z) := Nat.mul_assoc _ _ _
  rw [Nat.mul_one] at h2
  omega

theorem four_product {p n a b c d : Nat} (small : 31 ≤ n) (above : p ≤ 32*n)
    (ha : n ≤ a) (hb : 2*n ≤ b) (hc : 4*n ≤ c) (hd : 8*n ≤ d) :
    48*p^2 ≤ a*b*c*d := by
  have square : 768 ≤ n*n := by
    have h := Nat.mul_le_mul small small
    omega
  have hfour := Nat.mul_le_mul_right (n*n) square
  have hps := Nat.pow_le_pow_left above 2
  have hprod := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc) hd
  calc
    48*p^2 ≤ 48*(32*n)^2 := Nat.mul_le_mul_left _ hps
    _ = 64*(768*(n*n)) := by
      rw [Nat.pow_two]
      calc
        _ = (48*32*32)*(n*n) := by ac_rfl
        _ = (64*768)*(n*n) := by rfl
        _ = _ := Nat.mul_assoc _ _ _
    _ ≤ 64*((n*n)*(n*n)) := Nat.mul_le_mul_left _ hfour
    _ = n*(2*n)*(4*n)*(8*n) := by
      calc
        _ = (2*4*8)*((n*n)*(n*n)) := by rfl
        _ = _ := by ac_rfl
    _ ≤ a*b*c*d := hprod

end Erickson.Cutoffs

namespace OMA.EricksonBoundary

def FourSmallPrimes (p a b c d : Nat) : Prop :=
  a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ 5 ≤ a ∧ a < b ∧ b < c ∧ c < d ∧
  d < p ∧ 48*p^2 ≤ a*b*c*d

set_option maxRecDepth 8192 in
theorem four_small_primes {p : Nat} (hp : 29 ≤ p) :
    ∃ a b c d, FourSmallPrimes p a b c d := by
  by_cases first : p ≤ 44
  · refine ⟨13,17,19,23,?_,?_,?_,?_,by decide,by decide,by decide,by decide,by omega,?_⟩
    · decide
    · decide
    · decide
    · decide
    · have hs := Nat.pow_le_pow_left first 2
      omega
  by_cases second : p ≤ 205
  · refine ⟨31,37,41,43,?_,?_,?_,?_,by decide,by decide,by decide,by decide,by omega,?_⟩
    · decide
    · decide
    · decide
    · decide
    · have hs := Nat.pow_le_pow_left second 2
      omega
  by_cases third : p < 512
  · refine ⟨181,191,193,197,?_,?_,?_,?_,by decide,by decide,by decide,by decide,by omega,?_⟩
    · decide
    · decide
    · decide
    · decide
    · have hs := Nat.pow_le_pow_left (show p ≤ 511 by omega) 2
      omega
  let n := (p-1)/16
  have hn : 31 ≤ n := by dsimp [n]; omega
  have low : 16*n < p := by dsimp [n]; omega
  have high : p ≤ 32*n := by dsimp [n]; omega
  obtain ⟨a,ha,hal,hau⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
  obtain ⟨b,hb,hbl,hbu⟩ := Nat.exists_prime_lt_and_le_two_mul (2*n) (by omega)
  obtain ⟨c,hc,hcl,hcu⟩ := Nat.exists_prime_lt_and_le_two_mul (4*n) (by omega)
  obtain ⟨d,hd,hdl,hdu⟩ := Nat.exists_prime_lt_and_le_two_mul (8*n) (by omega)
  refine ⟨a,b,c,d,ha,hb,hc,hd,by omega,by omega,by omega,by omega,by omega,?_⟩
  exact Erickson.Cutoffs.four_product hn high hal.le hbl.le hcl.le hdl.le

end OMA.EricksonBoundary

namespace OMA.EricksonBoundary

def LeastMissing (g p : Nat) : Prop :=
  p.Prime ∧ p ≠ 2 ∧ ¬p ∣ g ∧ ∀ q < p, q.Prime → q ≠ 2 → q ∣ g

theorem exists_least_missing (g : Nat) (hg : 0 < g) : ∃ p, LeastMissing g p := by
  let q := (2*g+1).minFac
  have hp : q.Prime := Nat.minFac_prime (by omega : 2*g+1 ≠ 1)
  have hd : q ∣ 2*g+1 := Nat.minFac_dvd _
  have odd : q ≠ 2 := by
    intro he
    have h := hd
    rw [he] at h
    omega
  have miss : ¬q ∣ g := by
    intro h
    have hmul : q ∣ 2*g := dvd_mul_of_dvd_right h 2
    have hdif := Nat.dvd_sub hd hmul
    have : q ∣ 1 := by simpa only [Nat.add_sub_cancel_left] using hdif
    exact hp.not_dvd_one this
  have witnessed : ∃ p : Nat, p.Prime ∧ p ≠ 2 ∧ ¬p ∣ g := ⟨q,hp,odd,miss⟩
  obtain ⟨pp,p2,pg⟩ := Nat.find_spec witnessed
  refine ⟨Nat.find witnessed,pp,p2,pg,?_⟩
  intro a al ap a2
  by_contra no
  exact Nat.find_min witnessed al ⟨ap,a2,no⟩

theorem small_missing {g p : Nat} (h : LeastMissing g p) (limit : p < 29) :
    p=3 ∨ p=5 ∨ p=7 ∨ p=11 ∨ p=13 ∨ p=17 ∨ p=19 ∨ p=23 := by
  obtain ⟨pp,p2,_,_⟩ := h
  interval_cases p <;> norm_num at *

end OMA.EricksonBoundary

namespace OMA.EricksonBoundary

theorem product_factor {g a b c d : Nat}
    (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime)
    (ab : a < b) (bc : b < c) (cd : c < d)
    (aG : a ∣ g) (bG : b ∣ g) (cG : c ∣ g) (dG : d ∣ g) :
    a*b*c*d ∣ g := by
  have a_b := (Nat.coprime_primes ha hb).mpr ab.ne
  have a_c := (Nat.coprime_primes ha hc).mpr (lt_trans ab bc).ne
  have a_d := (Nat.coprime_primes ha hd).mpr (lt_trans ab (lt_trans bc cd)).ne
  have b_c := (Nat.coprime_primes hb hc).mpr bc.ne
  have b_d := (Nat.coprime_primes hb hd).mpr (lt_trans bc cd).ne
  have c_d := (Nat.coprime_primes hc hd).mpr cd.ne
  have abG := a_b.mul_dvd_of_dvd_of_dvd aG bG
  have abcG := (Nat.coprime_mul_iff_left.mpr ⟨a_c,b_c⟩).mul_dvd_of_dvd_of_dvd abG cG
  exact (Nat.coprime_mul_iff_left.mpr
    ⟨Nat.coprime_mul_iff_left.mpr ⟨a_d,b_d⟩,c_d⟩).mul_dvd_of_dvd_of_dvd abcG dG

theorem prime_survives {g a b c d z q : Nat} (hq : q.Prime)
    (hg : g=(a*b*c*d)*z) (h : q ∣ g)
    (na : ¬q ∣ a) (nb : ¬q ∣ b) (nc : ¬q ∣ c) (nd : ¬q ∣ d) : q ∣ 2*z := by
  rw [hg] at h
  have hz : q ∣ z := by
    rcases hq.dvd_mul.mp h with prod | exact_z
    · rcases hq.dvd_mul.mp prod with abc | d_only
      · rcases hq.dvd_mul.mp abc with ab | c_only
        · exact (hq.dvd_mul.mp ab).elim (fun t => (na t).elim) (fun t => (nb t).elim)
        · exact (nc c_only).elim
      · exact (nd d_only).elim
    · exact exact_z
  exact dvd_mul_of_dvd_right hz 2

theorem quotient_cut {g p P z : Nat} (bound : 48*p^2 ≤ P) (hz : 0 < z)
    (split : g=P*z) : 4*p^2*(5*(2*z)+1) ≤ g := by
  have h1 := Nat.mul_le_mul_right z bound
  have h2 := Nat.mul_le_mul_left (p^2) (show 1 ≤ z by omega)
  nlinarith only [h1,h2,split,Nat.zero_le (p^2*z)]

end OMA.EricksonBoundary

namespace OMA.EricksonBoundary

theorem avoid_candidates (k : Nat) (bad : Fin k → Fin (k+1) → Prop)
    (unique : ∀ q i j, bad q i → bad q j → i=j) :
    ∃ j, ∀ q, ¬bad q j := by
  classical
  by_contra not_found
  have assigned : ∀ j, ∃ q, bad q j := by
    intro j
    by_contra no
    exact not_found ⟨j,fun q h => no ⟨q,h⟩⟩
  let f : Fin (k+1) → Fin k := fun j => Classical.choose (assigned j)
  have blocked (j) : bad (f j) j := Classical.choose_spec (assigned j)
  have inj : Function.Injective f := by
    intro i j e
    exact unique (f j) i j (e ▸ blocked i) (blocked j)
  have count := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_fin] at count
  omega

theorem initial_residue {p M : Nat} (pos : 0 < M) (cop : p.Coprime M) (r m : Nat) :
    ∃ h < M, Nat.ModEq M (r+p*h+2) m := by
  change ∃ h, h < M ∧ (r+p*h+2)%M = m%M
  have onto (t : Nat) : ∃ h, h < M ∧ (p*h)%M=t%M :=
    Nat.exists_mul_mod_eq_of_coprime t cop pos.ne'
  let t := (r+2)%M
  have small : t < M := Nat.mod_lt _ pos
  obtain ⟨h,lt,hm⟩ := onto (m+M-t)
  refine ⟨h,lt,?_⟩
  have order : r+p*h+2=(r+2)+(p*h) := by omega
  have finish : t+(m+M-t)=m+M := by omega
  rw [order, Nat.add_mod]
  change (t+(p*h)%M)%M=m%M
  rw [hm, Nat.add_mod_mod, finish, Nat.add_mod_right]

theorem bad_unique {q p M r m h n : Nat} (prime : q.Prime) (size : n ≤ q)
    (qp : ¬q∣p) (qM : ¬q∣M) (i j : Fin n)
    (hi : Nat.ModEq q (r+p*(h+M*i.val)+1) m)
    (hj : Nat.ModEq q (r+p*(h+M*j.val)+1) m) : i=j := by
  have both := hi.trans hj.symm
  have strip₁ := Nat.ModEq.add_left_cancel' r (Nat.ModEq.add_right_cancel' 1 both)
  have without_p := Nat.ModEq.cancel_left_of_coprime (prime.coprime_iff_not_dvd.mpr qp) strip₁
  have strip₂ := Nat.ModEq.add_left_cancel' h without_p
  have residue := Nat.ModEq.cancel_left_of_coprime (prime.coprime_iff_not_dvd.mpr qM) strip₂
  exact Fin.ext (residue.eq_of_lt_of_lt (lt_of_lt_of_le i.isLt size) (lt_of_lt_of_le j.isLt size))

theorem sieve_candidates {p M k : Nat} (pos : 0 < M) (cop : p.Coprime M)
    (Q : Fin k → Nat) (prime : ∀ t, (Q t).Prime)
    (size : ∀ t, k+1 ≤ Q t) (fresh : ∀ t, ¬Q t ∣ p) (r m : Nat) :
    ∃ h < (k+1)*M, Nat.ModEq M (r+p*h+2) m ∧
      ∀ t, ¬Q t ∣ M → ¬Nat.ModEq (Q t) (r+p*h+1) m := by
  obtain ⟨h0,hlt,base⟩ := initial_residue pos cop r m
  let bad (t : Fin k) (j : Fin (k+1)) :=
    ¬Q t ∣ M ∧ Nat.ModEq (Q t) (r+p*(h0+M*j.val)+1) m
  have uniq : ∀ t i j, bad t i → bad t j → i=j := by
    intro t i j hi hj
    exact bad_unique (prime t) (size t) (fresh t) hi.1 i j hi.2 hj.2
  obtain ⟨j,ok⟩ := avoid_candidates k bad uniq
  refine ⟨h0+M*j.val,?_,?_,fun t hM h => ok t ⟨hM,h⟩⟩
  · have le := Nat.mul_le_mul_left M (show j.val ≤ k by omega)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm k M]
    omega
  · have shift : Nat.ModEq M (h0+M*j.val) h0 := by
      rw [Nat.add_comm]
      exact Nat.ModEq.modulus_mul_add
    exact (((shift.mul_left p).add_left r).add_right 2).trans base

end OMA.EricksonBoundary

namespace OMA.EricksonBoundary

theorem common_safe {q M d m : Nat} (prime : q.Prime) (div : q ∣ M)
    (offset : Nat.ModEq M (d+2) m) : ¬Nat.ModEq q (d+1) m := by
  intro collision
  have eq12 : Nat.ModEq q 1 2 :=
    Nat.ModEq.add_left_cancel' d (collision.trans (Nat.ModEq.of_dvd div offset).symm)
  by_cases h2 : q=2
  · subst q
    norm_num [Nat.ModEq] at eq12
  · have qlarge : 2 < q := by have := prime.two_le; omega
    have one : 1 < q := by omega
    change 1%q=2%q at eq12
    rw [Nat.mod_eq_of_lt one,Nat.mod_eq_of_lt qlarge] at eq12
    omega

theorem forbidden_difference {q d m : Nat} (hlt : d < m) (dvd : q ∣ m-1-d) :
    Nat.ModEq q (d+1) m := by
  have eq : d+1+(m-1-d)=m := by omega
  have r := (Nat.modEq_zero_iff_dvd.mpr dvd).add_left (d+1)
  simpa only [eq,Nat.add_zero] using r.symm

theorem no_divisor {g p c d m : Nat} (missing : ¬p ∣ g)
    (cg : c=m+g) (dm : d < m) (colors : p ∣ c-1-d)
    (below : ∀ q < p, q.Prime → ¬Nat.ModEq q (d+1) m) :
    ∀ i, 2 ≤ i → i ≤ p → ¬i ∣ m-1-d := by
  intro i il iu hit
  let q := i.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega : i≠1)
  have qi : q ∣ i := Nat.minFac_dvd i
  have qp : q ≤ p := (Nat.le_of_dvd (by omega) qi).trans iu
  have qhit : q ∣ m-1-d := qi.trans hit
  by_cases eq : q=p
  · have phit : p ∣ m-1-d := eq ▸ qhit
    have hh := Nat.dvd_sub colors phit
    have dif : c-1-d-(m-1-d)=g := by omega
    exact missing (dif ▸ hh)
  · exact below q (lt_of_le_of_ne qp eq) hq (forbidden_difference dm qhit)

end OMA.EricksonBoundary

namespace OMA.EricksonBoundary

structure SieveParameters (p N : Nat) where
  M : Nat
  k : Nat
  Q : Fin k → Nat
  positive : 0 < M
  coprime : p.Coprime M
  budget : (k+1)*M ≤ N
  prime : ∀ i, (Q i).Prime
  size : ∀ i, k+1 ≤ Q i
  fresh : ∀ i, ¬Q i ∣ p
  covers : ∀ q : Fin p, q.val.Prime → q.val ∣ M ∨ ∃ i, Q i=q.val

theorem sifted_markers {p N : Nat} (cfg : SieveParameters p N) (r m : Nat) :
    ∃ h < N, ∀ q < p, q.Prime → ¬Nat.ModEq q (r+p*h+1) m := by
  obtain ⟨h,hlt,base,avoid⟩ :=
    sieve_candidates cfg.positive cfg.coprime cfg.Q cfg.prime cfg.size cfg.fresh r m
  refine ⟨h,lt_of_lt_of_le hlt cfg.budget,?_⟩
  intro q small prime
  by_cases divides : q ∣ cfg.M
  · exact common_safe prime divides base
  obtain ⟨j,eq⟩ := (cfg.covers ⟨q,small⟩ prime).resolve_left divides
  have hm : ¬cfg.Q j ∣ cfg.M := by simpa only [eq] using divides
  simpa only [eq] using avoid j hm

def configuration3 : SieveParameters 3 2 where
  M := 2
  k := 0
  Q := fun _ => 0
  positive := by decide
  coprime := by decide
  budget := by decide
  prime := by decide
  size := by decide
  fresh := by decide
  covers := by decide

def configuration5 : SieveParameters 5 6 where
  M := 6
  k := 0
  Q := fun _ => 0
  positive := by decide
  coprime := by decide
  budget := by decide
  prime := by decide
  size := by decide
  fresh := by decide
  covers := by decide

def configuration7 : SieveParameters 7 12 where
  M := 6
  k := 1
  Q := ![5]
  positive := by decide
  coprime := by decide
  budget := by decide
  prime := by decide
  size := by decide
  fresh := by decide
  covers := by decide

def configuration11 : SieveParameters 11 18 where
  M := 6
  k := 2
  Q := ![5, 7]
  positive := by decide
  coprime := by decide
  budget := by decide
  prime := by decide
  size := by decide
  fresh := by decide
  covers := by decide

def configuration13 : SieveParameters 13 24 where
  M := 6
  k := 3
  Q := ![5, 7, 11]
  positive := by decide
  coprime := by decide
  budget := by decide
  prime := by decide
  size := by decide
  fresh := by decide
  covers := by decide

def configuration17 : SieveParameters 17 30 where
  M := 6
  k := 4
  Q := ![5, 7, 11, 13]
  positive := by decide
  coprime := by decide
  budget := by decide
  prime := by decide
  size := by decide
  fresh := by decide
  covers := by decide

def configuration19 : SieveParameters 19 150 where
  M := 30
  k := 4
  Q := ![7, 11, 13, 17]
  positive := by decide
  coprime := by decide
  budget := by decide
  prime := by decide
  size := by decide
  fresh := by decide
  covers := by decide

def configuration23 : SieveParameters 23 1050 where
  M := 210
  k := 4
  Q := ![11, 13, 17, 19]
  positive := by decide
  coprime := by decide
  budget := by decide
  prime := by decide
  size := by decide
  fresh := by decide
  covers := by decide

end OMA.EricksonBoundary

namespace OMA.EricksonBoundary

theorem large_configuration {g p : Nat} (positive : 0 < g)
    (least : LeastMissing g p) (large : 29 ≤ p) :
    ∃ (N : Nat) (_ : SieveParameters p N), 4*p^2*(N+1) ≤ g := by
  obtain ⟨prime,odd,miss,below⟩ := least
  obtain ⟨a,b,c,d,pa,pb,pc,pd,a5,ab,bc,cd,dp,product⟩ := four_small_primes large
  have aG := below a (by omega) pa (by omega)
  have bG := below b (by omega) pb (by omega)
  have cG := below c (by omega) pc (by omega)
  have dG := below d dp pd (by omega)
  obtain ⟨z,split⟩ := product_factor pa pb pc pd ab bc cd aG bG cG dG
  have zpos : 0 < z := by
    by_contra! hz
    have eq : z=0 := by omega
    simp only [eq,Nat.mul_zero] at split
    omega
  have zG : z ∣ g := by rw [split]; exact dvd_mul_left _ _
  have cop : p.Coprime (2*z) := by
    apply prime.coprime_iff_not_dvd.mpr
    intro bad
    rcases prime.dvd_mul.mp bad with two | hz
    · have := Nat.le_of_dvd (by decide : 0 < 2) two
      omega
    · exact miss (hz.trans zG)
  let Q : Fin 4 → Nat := ![a,b,c,d]
  have Qprime : ∀ i, (Q i).Prime := by
    intro i
    fin_cases i <;> simp [Q] <;> assumption
  have Qsize : ∀ i, 5 ≤ Q i := by
    intro i
    fin_cases i <;> simp [Q] <;> omega
  have Qbelow : ∀ i, Q i < p := by
    intro i
    fin_cases i <;> simp [Q] <;> omega
  have Qfresh : ∀ i, ¬Q i ∣ p := by
    intro i h
    have eq := (Nat.prime_dvd_prime_iff_eq (Qprime i) prime).mp h
    exact (Qbelow i).ne eq
  let cfg : SieveParameters p (5*(2*z)) := {
    M := 2*z
    k := 4
    Q := Q
    positive := by omega
    coprime := cop
    budget := le_rfl
    prime := Qprime
    size := Qsize
    fresh := Qfresh
    covers := by
      intro q hq
      by_cases h2 : q.val=2
      · left
        rw [h2]
        exact dvd_mul_right _ _
      have qG := below q.val q.isLt hq h2
      by_cases qa : q.val=a
      · exact Or.inr ⟨0, by simpa [Q] using qa.symm⟩
      by_cases qb : q.val=b
      · exact Or.inr ⟨1, by simpa [Q] using qb.symm⟩
      by_cases qc : q.val=c
      · exact Or.inr ⟨2, by simpa [Q] using qc.symm⟩
      by_cases qd : q.val=d
      · exact Or.inr ⟨3, by simpa [Q] using qd.symm⟩
      exact Or.inl (prime_survives hq split qG
        (fun h => qa ((Nat.prime_dvd_prime_iff_eq hq pa).mp h))
        (fun h => qb ((Nat.prime_dvd_prime_iff_eq hq pb).mp h))
        (fun h => qc ((Nat.prime_dvd_prime_iff_eq hq pc).mp h))
        (fun h => qd ((Nat.prime_dvd_prime_iff_eq hq pd).mp h))) }
  exact ⟨_,cfg,quotient_cut product zpos split⟩

end OMA.EricksonBoundary

namespace OMA.EricksonBoundary

theorem triangle_sizes {c m g p N d b L e : Nat}
    (hp : 3 ≤ p) (large : 4*p^2*(N+1) ≤ g) (hd : d < p*N)
    (g_to_c : 2*g ≤ c) (c_to_m : c ≤ 2*m) (g_to_m : g ≤ m)
    (palette : c = p*b+d+1) (division : b = 3*L+e) (extra : e ≤ 5) :
    d ≤ L ∧ b+d+1 < m ∧ p*(L+e)+d+1 < m := by
  have ppos : 0 < p := by omega
  have large' : 4*(p*(p*N))+4*(p*p) ≤ g := by
    calc
      _ = 4*p^2*(N+1) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.pow_two]
        congr 1
        ac_rfl
      _ ≤ g := large
  have hN := Nat.mul_le_mul_right (p*N) hp
  have hp3 := Nat.mul_le_mul_right p hp
  have pd := Nat.mul_lt_mul_of_pos_left hd ppos
  have room : 2*d+2+10*p < m := by omega
  have bd : 3*d+3 ≤ b := by
    apply Nat.le_of_not_lt
    intro hb
    have hle := Nat.mul_le_mul_left p (show b ≤ 3*d+2 by omega)
    have er : p*(3*d+2) = 3*(p*d)+2*p := by
      rw [Nat.mul_add]
      congr 1 <;> ac_rfl
    omega
  have b3 := Nat.mul_le_mul_right b hp
  have pe := Nat.mul_le_mul_left p extra
  have per : p*5=5*p := Nat.mul_comm _ _
  have total : 3*(p*(L+e)) = p*b+2*(p*e) := by
    rw [division,Nat.mul_add,Nat.mul_add,Nat.mul_add]
    have re : 3*(p*L) = p*(3*L) := by ac_rfl
    omega
  omega

theorem realize_sieved_marker {c m g p N h : Nat} (hp : 3 ≤ p)
    (large : 4*p^2*(N+1) ≤ g) (g_to_c : 2*g ≤ c)
    (c_to_m : c ≤ 2*m) (g_to_m : g ≤ m) (hN : h < N) :
    let d := (c-1)%p + p*h
    ∃ b L e : Nat, 0 < L ∧ L%2=1 ∧ e ≤ 5 ∧ d ≤ L ∧ d < m ∧ p∣c-1-d ∧
      b=3*L+e ∧ c=p*b+d+1 ∧ b+d+1 < m ∧ p*(L+e)+d+1 < m := by
  let r := (c-1)%p
  let d := r+p*h
  change ∃ b L e : Nat, 0 < L ∧ L%2=1 ∧ e ≤ 5 ∧ d ≤ L ∧ d < m ∧ p∣c-1-d ∧
    b=3*L+e ∧ c=p*b+d+1 ∧ b+d+1 < m ∧ p*(L+e)+d+1 < m
  have pos : 0 < p := by omega
  have rlt : r < p := Nat.mod_lt _ pos
  have step := Nat.mul_le_mul_left p (show h+1 ≤ N by omega)
  rw [Nat.mul_add, Nat.mul_one] at step
  have dN : d < p*N := by dsimp [d]; omega
  have pN := Nat.mul_le_mul_right (p*N) hp
  have pp := Nat.mul_le_mul_right p hp
  have room : 4*(p*(p*N))+4*(p*p) ≤ g := by
    calc
      _ = 4*p^2*(N+1) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.pow_two]
        congr 1
        ac_rfl
      _ ≤ g := large
  have dm : d < m := by omega
  let a := (c-1)/p
  have base : r+p*a=c-1 := Nat.mod_add_div _ _
  have le : h ≤ a := by
    apply Nat.le_of_not_lt
    intro bad
    have lt := Nat.mul_lt_mul_of_pos_left bad pos
    have dc : r+p*h < c := by dsimp [d] at dN; omega
    omega
  let b := a-h
  have decomp : a=h+b := by dsimp [b]; omega
  rw [decomp,Nat.mul_add] at base
  have palette : c=p*b+d+1 := by dsimp [d]; omega
  have b3 : 3 ≤ b := by
    apply Nat.le_of_not_lt
    intro bad
    have sm := Nat.mul_le_mul_left p (show b ≤ 2 by omega)
    rw [Nat.mul_comm p 2] at sm
    omega
  let L := 2*((b/3-1)/2)+1
  let e := b-3*L
  have odd : L%2=1 := by dsimp [L]; omega
  have divn : b=3*L+e := by dsimp [e,L]; omega
  have extra : e ≤ 5 := by dsimp [e,L]; omega
  obtain ⟨markers,fewL,fewR⟩ := triangle_sizes hp large dN g_to_c c_to_m g_to_m palette divn extra
  exact ⟨b,L,e,by dsimp [L]; omega,odd,extra,markers,dm,⟨b,by omega⟩,divn,palette,fewL,fewR⟩

end OMA.EricksonBoundary

namespace OMA.EricksonBoundary

def TriangleGoal (c m : Nat) : Prop :=
  ∃ p L e d : Nat, 0 < p ∧ L%2=1 ∧ d ≤ L ∧ c=p*(3*L+e)+d+1 ∧
    3*L+e+d+1 < m ∧ p*(L+e)+d+1 < m ∧ ∀ i, 2 ≤ i → i ≤ p → ¬i ∣ m-1-d

theorem triangle_of_sieve {p N m c g : Nat} (least : LeastMissing g p)
    (cfg : SieveParameters p N) (big : 4*p^2*(N+1) ≤ g)
    (cg : c=m+g) (twice : 2*g ≤ c) (near : c ≤ 2*m) (gm : g ≤ m) :
    TriangleGoal c m := by
  obtain ⟨prime,odd,missing,_⟩ := least
  have p3 : 3 ≤ p := by have := prime.two_le; omega
  let r := (c-1)%p
  obtain ⟨h,hN,sifted⟩ := sifted_markers cfg r m
  let d := r+p*h
  obtain ⟨b,L,e,_,odd,_,markers,dm,divides,decomp,palette,left,right⟩ :=
    realize_sieved_marker p3 big twice near gm hN
  refine ⟨p,L,e,d,by omega,odd,markers,?_,?_,right,?_⟩
  · simpa only [← decomp] using palette
  · simpa only [← decomp] using left
  · exact no_divisor missing cg dm divides sifted

end OMA.EricksonBoundary

namespace Erickson.TriangleDirections

private theorem fin_ext {L : Nat} {x y : Fin L} (hv : x.val=y.val) : x=y := by
  cases x; cases y; cases hv; rfl

def back {L : Nat} (x h : Fin L) : Fin L :=
  ⟨if h.val ≤ x.val then x.val-h.val else L+x.val-h.val, by
    have := x.isLt
    have := h.isLt
    split <;> omega⟩

theorem back_left {L : Nat} (h x y : Fin L) (e : back x h=back y h) : x=y := by
  apply fin_ext
  have he := congrArg Fin.val e
  have hx := x.isLt
  have hy := y.isLt
  have hh := h.isLt
  simp only [back] at he
  split at he <;> split at he <;> omega

theorem back_right {L : Nat} (x h g : Fin L) (e : back x h=back x g) : h=g := by
  apply fin_ext
  have he := congrArg Fin.val e
  have hx := x.isLt
  have hh := h.isLt
  have hg := g.isLt
  simp only [back] at he
  split at he <;> split at he <;> omega

def twice {L : Nat} (h : Fin L) : Fin L :=
  ⟨if 2*h.val < L then 2*h.val else 2*h.val-L, by
    have := h.isLt
    split <;> omega⟩

theorem twice_inj {L : Nat} (odd : L%2=1) (h g : Fin L)
    (e : twice h=twice g) : h=g := by
  apply fin_ext
  have he := congrArg Fin.val e
  have hh := h.isLt
  have hg := g.isLt
  simp only [twice] at he
  split at he <;> split at he <;> omega

theorem back_twice {L : Nat} (x h : Fin L) : back (back x h) h=back x (twice h) := by
  apply fin_ext
  have hx := x.isLt
  have hh := h.isLt
  simp only [back,twice]
  by_cases a : h.val ≤ x.val <;> by_cases b : 2*h.val < L <;>
    simp only [a,b,↓reduceIte] <;> (first | rfl | (split <;> split <;> omega))

abbrev Side (L e : Nat) := Sum (Sum (Fin L) (Sum (Fin L) (Fin L))) (Fin e)

def label {L e : Nat} (h : Fin L) : Side L e → Sum (Fin L) (Fin e)
  | .inl (.inl x) => .inl x
  | .inl (.inr (.inl x)) => .inl (back x h)
  | .inl (.inr (.inr x)) => .inl (back (back x h) h)
  | .inr x => .inr x

private theorem first_second {L : Nat} (x y h g : Fin L)
    (a : x=back y h) (b : x=back y g) : h=g := back_right y h g (a.symm.trans b)

private theorem first_third {L : Nat} (odd : L%2=1) (x y h g : Fin L)
    (a : x=back (back y h) h) (b : x=back (back y g) g) : h=g := by
  rw [back_twice] at a b
  exact twice_inj odd h g (back_right y _ _ (a.symm.trans b))

private theorem second_third {L : Nat} (x y h g : Fin L)
    (a : back x h=back (back y h) h) (b : back x g=back (back y g) g) : h=g :=
  first_second x y h g (back_left h _ _ a) (back_left g _ _ b)

theorem unique_direction {L e : Nat} (odd : L%2=1) (u v : Side L e) (uv : u≠v)
    (h g : Fin L) (a : label h u=label h v) (b : label g u=label g v) : h=g := by
  rcases u with ((x|(x|x))|x) <;> rcases v with ((y|(y|y))|y) <;>
    simp only [ne_eq,label,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq] at a b uv
  all_goals first
    | exact False.elim a
    | exact False.elim (uv a)
    | exact False.elim (uv (back_left h _ _ a))
    | exact False.elim (uv (back_left h _ _ (back_left h _ _ a)))
    | exact first_second _ _ _ _ a b
    | exact first_second _ _ _ _ a.symm b.symm
    | exact first_third odd _ _ _ _ a b
    | exact first_third odd _ _ _ _ a.symm b.symm
    | exact second_third _ _ _ _ a b
    | exact second_third _ _ _ _ a.symm b.symm

end Erickson.TriangleDirections

namespace Erickson.TriangleDirections
open Finset

noncomputable def marker {L e d : ℕ} (hd : d ≤ L) (x y : Side L e) : Option (Fin d) :=
  open Classical in
  if a : ∃ h : Fin d, label (Fin.castLE hd h) x=label (Fin.castLE hd h) y
  then some a.choose else none

theorem marker_hit {L e d : ℕ} (odd : L%2=1) (hd : d ≤ L) {x y : Side L e}
    (xy : x≠y) (h : Fin d) (same : label (Fin.castLE hd h) x=label (Fin.castLE hd h) y) :
    marker hd x y=some h := by
  classical
  have ex : ∃ g : Fin d, label (Fin.castLE hd g) x=label (Fin.castLE hd g) y := ⟨h,same⟩
  simp only [marker,dif_pos ex,Option.some.injEq]
  have direction := unique_direction odd x y xy _ _ ex.choose_spec same
  exact Fin.ext (congrArg (fun t : Fin L => t.val) direction)

theorem marker_symmetric {L e d : ℕ} (odd : L%2=1) (hd : d ≤ L) (x y : Side L e) :
    marker hd x y=marker hd y x := by
  classical
  by_cases xy : x=y
  · subst y; rfl
  by_cases ex : ∃ g : Fin d, label (Fin.castLE hd g) x=label (Fin.castLE hd g) y
  · obtain ⟨h,same⟩ := ex
    rw [marker_hit odd hd xy h same,marker_hit odd hd (Ne.symm xy) h same.symm]
  · have ey : ¬∃ g : Fin d, label (Fin.castLE hd g) y=label (Fin.castLE hd g) x := by
      rintro ⟨g,gg⟩
      exact ex ⟨g,gg.symm⟩
    simp [marker,ex,ey]

noncomputable def markersSeen {L e d : ℕ} (hd : d ≤ L) (T : Finset (Side L e)) : Finset (Fin d) :=
  open Classical in
  (((T ×ˢ T).filter fun xy => xy.1≠xy.2).image fun xy => marker hd xy.1 xy.2).eraseNone

theorem mem_markersSeen {L e d : ℕ} (hd : d ≤ L) (T : Finset (Side L e)) (h : Fin d) :
    h∈markersSeen hd T ↔ ∃ x∈T, ∃ y∈T, x≠y ∧ marker hd x y=some h := by
  classical
  simp only [markersSeen,mem_eraseNone,mem_image,mem_filter,mem_product,Prod.exists]
  constructor
  · rintro ⟨x,y,⟨⟨hx,hy⟩,ne⟩,eq⟩
    exact ⟨x,hx,y,hy,ne,eq⟩
  · rintro ⟨x,hx,y,hy,ne,eq⟩
    exact ⟨x,y,⟨⟨hx,hy⟩,ne⟩,eq⟩

theorem all_markers_seen {L e d : ℕ} (odd : L%2=1) (hd : d ≤ L) (T : Finset (Side L e))
    (large : L+e < T.card) : markersSeen hd T=univ := by
  classical
  apply eq_univ_of_forall
  intro h
  let f := label (e:=e) (Fin.castLE hd h)
  have size : (univ : Finset (Fin L ⊕ Fin e)).card < T.card := by simpa using large
  obtain ⟨x,hx,y,hy,xy,same⟩ := exists_ne_map_eq_of_card_lt_of_maps_to size
    (fun x (_ : x∈T) => mem_univ (f x))
  exact (mem_markersSeen hd T h).mpr ⟨x,hx,y,hy,xy,marker_hit odd hd xy h same⟩

end Erickson.TriangleDirections

namespace Erickson.TriangleDirections
open Finset

abbrev Vertex (p L e : ℕ) := Option (Fin p ⊕ Side L e)
abbrev Shade (p L e d : ℕ) := Option ((Fin p × Side L e) ⊕ Fin d)

noncomputable def edge {p L e d : ℕ} (hd : d ≤ L) : Vertex p L e → Vertex p L e → Shade p L e d
  | some (.inl i),some (.inr j) => some (.inl (i,j))
  | some (.inr j),some (.inl i) => some (.inl (i,j))
  | some (.inr x),some (.inr y) => (marker hd x y).map Sum.inr
  | _,_ => none

theorem edge_sym {p L e d : ℕ} (odd : L%2=1) (hd : d ≤ L) (x y : Vertex p L e) :
    edge hd x y=edge hd y x := by
  rcases x with _|(i|x) <;> rcases y with _|(j|y) <;>
    first | rfl | exact congrArg (Option.map Sum.inr) (marker_symmetric odd hd _ _)

noncomputable def pal {p L e d : ℕ} (hd : d ≤ L) (U : Finset (Vertex p L e)) :
    Finset (Shade p L e d) :=
  open Classical in
  insert (edge hd none none) (((U ×ˢ U).filter fun xy => xy.1≠xy.2).image fun xy => edge hd xy.1 xy.2)

noncomputable def leftPart {p L e : ℕ} (U : Finset (Vertex p L e)) : Finset (Fin p) :=
  open Classical in univ.filter fun i => some (.inl i)∈U

noncomputable def rightPart {p L e : ℕ} (U : Finset (Vertex p L e)) : Finset (Side L e) :=
  open Classical in univ.filter fun j => some (.inr j)∈U

theorem pal_eq {p L e d : ℕ} (hd : d ≤ L) (U : Finset (Vertex p L e)) :
    pal hd U=(((leftPart U ×ˢ rightPart U).disjSum (markersSeen hd (rightPart U))).insertNone) := by
  classical
  let S := leftPart U
  let T := rightPart U
  let G := ((S ×ˢ T).disjSum (markersSeen hd T)).insertNone
  have left_mem (k : Shade p L e d) : k∈pal hd U ↔
      k=none ∨ ∃ x∈U, ∃ y∈U, x≠y ∧ edge hd x y=k :=
    OMA.R_opg_exact_colorings_of_graphs_R2_H1_R1.pal_mem (edge hd) (edge hd none none) k U
  ext k
  change k∈pal hd U ↔ k∈G
  rw [left_mem]
  constructor
  · rintro (rfl | ⟨x,hx,y,hy,xy,rfl⟩)
    · exact none_mem_insertNone
    · have cross (a : Fin p) (b : Side L e)
          (ha : some (.inl a : Fin p ⊕ Side L e)∈U) (hb : some (.inr b : Fin p ⊕ Side L e)∈U) :
          some (Sum.inl (a,b))∈G := by simp [G,S,T,leftPart,rightPart,ha,hb]
      have inside (a b : Side L e) (ha : some (.inr a : Fin p ⊕ Side L e)∈U)
          (hb : some (.inr b : Fin p ⊕ Side L e)∈U) (ne : a≠b) :
          (marker hd a b).map Sum.inr∈G := by
        cases hm : marker hd a b with
        | none => exact none_mem_insertNone
        | some h =>
          simp only [Option.map_some,G,some_mem_insertNone,inr_mem_disjSum,mem_markersSeen]
          exact ⟨a,by simpa [T,rightPart] using ha,b,by simpa [T,rightPart] using hb,ne,hm⟩
      rcases x with _|(a|a) <;> rcases y with _|(b|b) <;>
        first | exact none_mem_insertNone | exact cross _ _ hx hy | exact cross _ _ hy hx
              | exact inside _ _ hx hy (fun eq => xy (by rw [eq]))
  · intro hk
    rcases k with _|(⟨a,b⟩|h)
    · exact Or.inl rfl
    · obtain ⟨ha,hb⟩ : some (.inl a : Fin p ⊕ Side L e)∈U ∧ some (.inr b : Fin p ⊕ Side L e)∈U := by
        simpa only [G,some_mem_insertNone,inl_mem_disjSum,mem_product,S,T,leftPart,rightPart,
          mem_filter,mem_univ,true_and] using hk
      exact Or.inr ⟨_,ha,_,hb,by simp,rfl⟩
    · simp only [G,some_mem_insertNone,inr_mem_disjSum,mem_markersSeen,T,rightPart,
        mem_filter,mem_univ,true_and] at hk
      obtain ⟨x,hx,y,hy,xy,hm⟩ := hk
      exact Or.inr ⟨_,hx,_,hy,by simpa using xy,by simp [edge,hm]⟩

theorem side_card (L e : ℕ) : Fintype.card (Side L e)=3*L+e := by
  simp only [Side,Fintype.card_sum,Fintype.card_fin]
  omega

theorem triangle_pattern {p L e d m : ℕ} (odd : L%2=1) (hd : d ≤ L)
    (few_left : 3*L+e+d+1 < m)
    (few_right : p*(L+e)+d+1 < m)
    (reject : ∀ i : ℕ, 2 ≤ i → i ≤ p → ¬ i ∣ m-1-d) :
    (pal (p:=p) (e:=e) hd univ=univ) ∧
      ∀ U : Finset (Vertex p L e), (pal hd U).card≠m := by
  classical
  constructor
  · rw [pal_eq]
    have hl : leftPart (univ : Finset (Vertex p L e))=univ := by simp [leftPart]
    have hr : rightPart (univ : Finset (Vertex p L e))=univ := by simp [rightPart]
    rw [hl,hr,all_markers_seen odd hd univ (by rw [card_univ,side_card]; omega)]
    ext v
    rcases v with _|(⟨a,b⟩|h) <;> simp
  · intro U hm
    rw [pal_eq] at hm
    simp only [card_insertNone,card_disjSum,card_product] at hm
    let i := (leftPart U).card
    let j := (rightPart U).card
    let k := (markersSeen hd (rightPart U)).card
    change i*j+k+1=m at hm
    have ip : i ≤ p := by simpa [i] using (leftPart U).card_le_univ
    have jb : j ≤ 3*L+e := calc
      j ≤ Fintype.card (Side L e) := (rightPart U).card_le_univ
      _ = 3*L+e := side_card L e
    have kd : k ≤ d := by simpa [k] using (markersSeen hd (rightPart U)).card_le_univ
    have two : 2 ≤ i := by
      by_contra hi
      have h := Nat.mul_le_mul (show i ≤ 1 by omega) jb
      simp only [Nat.one_mul] at h
      omega
    have many : L+e < j := by
      by_contra h
      have h' := Nat.mul_le_mul ip (show j ≤ L+e by omega)
      omega
    have full : k=d := by
      simp [k,all_markers_seen odd hd (rightPart U) many]
    exact reject i two ip ⟨j,by omega⟩

end Erickson.TriangleDirections

namespace Erickson.TriangleDirections
open Finset
open OMA.R_opg_exact_colorings_of_graphs_R2
open OMA.R_opg_exact_colorings_of_graphs_R2_H1_R1

theorem avoid_by_triangles {p L e d c m : ℕ} (hp : 0 < p) (odd : L%2=1) (hd : d ≤ L)
    (hc : c=p*(3*L+e)+d+1) (few_left : 3*L+e+d+1 < m)
    (few_right : p*(L+e)+d+1 < m)
    (reject : ∀ i : ℕ, 2 ≤ i → i ≤ p → ¬i ∣ m-1-d) :
    ¬ OMA.S_opg_exact_colorings_of_graphs.P c m := by
  classical
  apply avoid_iff_finite.mpr
  refine transfer (V:=Fin p ⊕ Side L e) (C:=Shade p L e d) ?_ ?_ (edge hd) (edge_sym odd hd) ?_
  · simp only [Fintype.card_sum,Fintype.card_fin]
    have ha := Nat.le_mul_of_pos_right p (show 0 < 3*L+e by omega)
    have hb := Nat.le_mul_of_pos_left (3*L+e) hp
    omega
  · simp only [Shade,Fintype.card_option,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    rw [show L+(L+L)+e = 3*L+e by omega]
    omega
  · change pal hd univ=univ ∧ ∀ U : Finset (Vertex p L e), none∈U → (pal hd U).card≠m
    obtain ⟨all,avoid⟩ := triangle_pattern odd hd few_left few_right reject
    exact ⟨all,fun U _ => avoid U⟩

end Erickson.TriangleDirections

namespace OMA.EricksonBoundary

structure MarkedCase where
  c : Nat
  m : Nat
  a : Nat
  b : Nat
  r : Nat
  s : Nat
  qa : Bool
  qb : Bool
deriving Inhabited

def sideLo (q : Bool) (n r i : Nat) : Nat :=
  if q then (if i = 0 then 0 else 1) else i+r-n

def sideHi (q : Bool) (r i : Nat) : Nat :=
  if q then (if i = 0 then 0 else 1) else min i r

def markedEntry (w : MarkedCase) : Bool :=
  decide (0 < w.a ∧ 0 < w.b ∧ w.r ≤ w.a ∧ w.s ≤ w.b ∧ w.c = w.a*w.b+(w.r+w.s)+1) &&
  (!w.qa || decide (w.r=1)) && (!w.qb || decide (w.s=1)) &&
  (List.range (w.a+1)).all fun i =>
    (List.range (w.b+1)).all fun j =>
      let lo := i*j+sideLo w.qa w.a w.r i+sideLo w.qb w.b w.s j+1
      let hi := i*j+sideHi w.qa w.r i+sideHi w.qb w.s j+1
      decide (w.m < lo ∨ hi < w.m)

structure HomogeneousCase where
  c : Nat
  m : Nat
  a : Nat
  b : Nat
  innerA : Nat
  tailA : Nat
  innerB : Nat
  tailB : Nat
  between : Nat
deriving Inhabited

def pickMode (mode count : Nat) : Nat :=
  if mode=0 then 0 else if mode=1 then min 1 count else count

def homogeneousColors (w : HomogeneousCase) (i j : Nat) : Nat :=
  1 + pickMode w.innerA (i*(i-1)/2) + pickMode w.tailA i +
  pickMode w.innerB (j*(j-1)/2) + pickMode w.tailB j + pickMode w.between (i*j)

def homogeneousEntry (w : HomogeneousCase) : Bool :=
  decide (homogeneousColors w w.a w.b = w.c) &&
  (List.range (w.a+1)).all fun i =>
    (List.range (w.b+1)).all fun j =>
      decide (homogeneousColors w i j ≠ w.m)

end OMA.EricksonBoundary

namespace OMA.EricksonBoundary

def ParentConstraint (c m : Nat) : Prop :=
  let possible := fun (q : Bool) (n k i u : Nat) =>
    if q then u = (if i = 0 then 0 else 1) else
      u ≤ i ∧ u ≤ k ∧ i + k ≤ n + u
  ∀ (a b r s : Nat) (qa qb : Bool), 0 < a → 0 < b → r ≤ a → s ≤ b →
    c = a*b+(r+s)+1 → (qa = true → r = 1) → (qb = true → s = 1) →
    ∃ i ≤ a, ∃ j ≤ b, ∃ u v : Nat, possible qa a r i u ∧
      possible qb b s j v ∧ i*j+(u+v)+1=m

private theorem marked_side_bounds (q : Bool) (n r i u : Nat)
    (hu : if q then u = (if i=0 then 0 else 1)
      else u ≤ i ∧ u ≤ r ∧ i+r ≤ n+u) :
    sideLo q n r i ≤ u ∧ u ≤ sideHi q r i := by
  cases q <;> simp [sideLo, sideHi] at hu ⊢ <;> omega

theorem marked_parent_impossible (w : MarkedCase) (hw : markedEntry w = true) :
    ¬ ParentConstraint w.c w.m := by
  intro h
  unfold markedEntry at hw
  simp only [Bool.and_eq_true] at hw
  have raw : decide (0 < w.a ∧ 0 < w.b ∧ w.r ≤ w.a ∧ w.s ≤ w.b ∧
      w.c = w.a*w.b+(w.r+w.s)+1) = true := by tauto
  obtain ⟨ha, hb, hr, hs, hc⟩ := of_decide_eq_true raw
  have flagA : (!w.qa || decide (w.r = 1)) = true := by tauto
  have flagB : (!w.qb || decide (w.s = 1)) = true := by tauto
  have hqa : w.qa = true → w.r = 1 := by
    intro e
    simpa [e] using flagA
  have hqb : w.qb = true → w.s = 1 := by
    intro e
    simpa [e] using flagB
  have rows : (List.range (w.a+1)).all (fun i =>
      (List.range (w.b+1)).all fun j =>
        let lo := i*j + sideLo w.qa w.a w.r i + sideLo w.qb w.b w.s j + 1
        let hi := i*j + sideHi w.qa w.r i + sideHi w.qb w.s j + 1
        decide (w.m < lo ∨ hi < w.m)) = true := by tauto
  obtain ⟨i, hi, j, hj, u, v, hu, hv, eq⟩ :=
    h w.a w.b w.r w.s w.qa w.qb ha hb hr hs hc hqa hqb
  have imem : i ∈ List.range (w.a+1) := List.mem_range.mpr (by omega)
  have jmem : j ∈ List.range (w.b+1) := List.mem_range.mpr (by omega)
  have row := List.all_eq_true.mp rows i imem
  have outside := of_decide_eq_true (List.all_eq_true.mp row j jmem)
  have bu := marked_side_bounds w.qa w.a w.r i u hu
  have bv := marked_side_bounds w.qb w.b w.s j v hv
  omega

end OMA.EricksonBoundary

namespace Erickson.Homogeneous

open Finset

inductive Mode where
  | off | shared | unique
deriving DecidableEq

def Mode.count : Mode → Nat → Nat
  | .off, _ => 0
  | .shared, n => if 0 < n then 1 else 0
  | .unique, n => n

def Mode.paint {A : Type*} : Mode → A → Option (Option A)
  | .off, _ => none
  | .shared, _ => some none
  | .unique, a => some (some a)

def Mode.support {A : Type*} [DecidableEq A] (m : Mode) (s : Finset A) :
    Finset (Option A) :=
  match m with
  | .off => ∅
  | .shared => if s.Nonempty then {none} else ∅
  | .unique => s.image some

theorem Mode.mem_support {A : Type*} [DecidableEq A] (m : Mode) (s : Finset A) (q : Option A) :
    q ∈ m.support s ↔ ∃ x ∈ s, m.paint x = some q := by
  cases m with
  | off => simp [Mode.support, Mode.paint]
  | unique => simp [Mode.support, Mode.paint, Finset.mem_image]
  | shared =>
    by_cases hs : s.Nonempty
    · obtain ⟨w, hw⟩ := hs
      simp only [Mode.support, Mode.paint, if_pos (show s.Nonempty from ⟨w, hw⟩), Finset.mem_singleton,
        Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨w, hw, rfl⟩
      · rintro ⟨_, _, h⟩
        exact h.symm
    · have hz : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      subst s
      simp [Mode.support, Mode.paint]

theorem Mode.card_support {A : Type*} [DecidableEq A] (m : Mode) (s : Finset A) :
    (m.support s).card = m.count s.card := by
  cases m with
  | off => simp [Mode.support, Mode.count]
  | unique =>
    change (s.image some).card = s.card
    exact Finset.card_image_of_injective _ (fun _ _ e => Option.some.inj e)
  | shared =>
    by_cases hs : s.Nonempty
    · simp [Mode.support, Mode.count, hs, Finset.card_pos.mpr hs]
    · have hz : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      subst s
      simp [Mode.support, Mode.count]

theorem pair_tokens {A : Type*} [DecidableEq A] {S w : Finset A} :
    w ∈ S.powersetCard 2 ↔ ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ ({i,j} : Finset A) = w := by
  rw [Finset.mem_powersetCard]
  constructor
  · rintro ⟨hs,hc⟩
    obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp hc
    exact ⟨i,hs (by simp),j,hs (by simp),hij,rfl⟩
  · rintro ⟨i,hi,j,hj,hij,rfl⟩
    refine ⟨?_, Finset.card_pair hij⟩
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hi
    · exact hj

structure Modes where
  leftEdges : Mode
  leftMarks : Mode
  rightEdges : Mode
  rightMarks : Mode
  cross : Mode

abbrev Raw (A B : Type*) :=
  (Finset A) ⊕ (A ⊕ ((Finset B) ⊕ (B ⊕ (A × B))))

abbrev Colored (A B : Type*) :=
  (Option (Finset A)) ⊕ ((Option A) ⊕ ((Option (Finset B)) ⊕ ((Option B) ⊕ Option (A × B))))

def rawPalette {A B : Type*} [DecidableEq A] [DecidableEq B] (S : Finset A) (T : Finset B) :
    Finset (Raw A B) :=
  (S.powersetCard 2).disjSum (S.disjSum ((T.powersetCard 2).disjSum (T.disjSum (S ×ˢ T))))

def palette {A B : Type*} [DecidableEq A] [DecidableEq B] (g : Modes) (S : Finset A) (T : Finset B) :
    Finset (Option (Colored A B)) :=
  ((g.leftEdges.support (S.powersetCard 2)).disjSum
    ((g.leftMarks.support S).disjSum ((g.rightEdges.support (T.powersetCard 2)).disjSum
      ((g.rightMarks.support T).disjSum (g.cross.support (S ×ˢ T)))))).insertNone

def Modes.mass (g : Modes) (a b : Nat) :=
  g.leftEdges.count (a.choose 2) + (g.leftMarks.count a +
    (g.rightEdges.count (b.choose 2) + (g.rightMarks.count b + g.cross.count (a*b)))) + 1

theorem palette_card {A B : Type*} [DecidableEq A] [DecidableEq B]
    (g : Modes) (S : Finset A) (T : Finset B) :
    (palette g S T).card = g.mass S.card T.card := by
  simp only [palette, Modes.mass, Finset.card_insertNone, Finset.card_disjSum,
    Mode.card_support, Finset.card_powersetCard, Finset.card_product]

end Erickson.Homogeneous

namespace Erickson.Homogeneous

open Finset

abbrev Vertex (A B : Type*) := Option (A ⊕ B)

def leftSet {A B : Type*} [Fintype A] [DecidableEq A] [DecidableEq B]
    (U : Finset (Vertex A B)) : Finset A := univ.filter fun i => some (.inl i) ∈ U

def rightSet {A B : Type*} [Fintype B] [DecidableEq A] [DecidableEq B]
    (U : Finset (Vertex A B)) : Finset B := univ.filter fun j => some (.inr j) ∈ U

def pattern {A B : Type*} [DecidableEq A] [DecidableEq B] :
    Vertex A B → Vertex A B → Option (Raw A B)
  | none,none => none
  | none,some (.inl i) | some (.inl i),none => some (.inr (.inl i))
  | none,some (.inr j) | some (.inr j),none => some (.inr (.inr (.inr (.inl j))))
  | some (.inl i),some (.inl j) => some (.inl {i,j})
  | some (.inr i),some (.inr j) => some (.inr (.inr (.inl {i,j})))
  | some (.inl i),some (.inr j) | some (.inr j),some (.inl i) =>
    some (.inr (.inr (.inr (.inr (i,j)))))

theorem pattern_symm {A B : Type*} [DecidableEq A] [DecidableEq B]
    (u v : Vertex A B) : pattern u v = pattern v u := by
  rcases u with _ | (i|j) <;> rcases v with _ | (k|l) <;> simp [pattern,Finset.pair_comm]

theorem raw_realized {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (U : Finset (Vertex A B)) (hu : none ∈ U) (w : Raw A B) :
    w ∈ rawPalette (leftSet U) (rightSet U) ↔
      ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧ pattern x y = some w := by
  constructor
  · intro h
    rcases w with q | (i | (q | (j | ⟨i,j⟩)))
    · have hq : q ∈ (leftSet U).powersetCard 2 := by simpa [rawPalette] using h
      obtain ⟨i,hi,j,hj,hn,e⟩ := pair_tokens.mp hq
      exact ⟨some (.inl i),by simpa [leftSet] using hi,some (.inl j),by simpa [leftSet] using hj,
        by simpa using hn,congrArg (fun k => some (Sum.inl k)) e⟩
    · exact ⟨none,hu,some (.inl i),by simpa [rawPalette,leftSet] using h,by simp,rfl⟩
    · have hq : q ∈ (rightSet U).powersetCard 2 := by simpa [rawPalette] using h
      obtain ⟨i,hi,j,hj,hn,e⟩ := pair_tokens.mp hq
      exact ⟨some (.inr i),by simpa [rightSet] using hi,some (.inr j),by simpa [rightSet] using hj,
        by simpa using hn,congrArg (fun k => some (Sum.inr (Sum.inr (Sum.inl k)))) e⟩
    · exact ⟨none,hu,some (.inr j),by simpa [rawPalette,rightSet] using h,by simp,rfl⟩
    · have mem : some (.inl i : A ⊕ B) ∈ U ∧ some (.inr j : A ⊕ B) ∈ U := by
        simpa [rawPalette,leftSet,rightSet] using h
      exact ⟨_,mem.1,_,mem.2,by simp,rfl⟩
  · rintro ⟨x,hx,y,hy,hn,he⟩
    rcases x with _ | (i|j) <;> rcases y with _ | (k|l)
    · exact (hn rfl).elim
    · simp only [pattern, Option.some.injEq] at he
      subst w
      simpa [rawPalette,leftSet] using hy
    · simp only [pattern, Option.some.injEq] at he
      subst w
      simpa [rawPalette,rightSet] using hy
    · simp only [pattern, Option.some.injEq] at he
      subst w
      simpa [rawPalette,leftSet] using hx
    · simp only [pattern, Option.some.injEq] at he
      subst w
      simp only [rawPalette,inl_mem_disjSum,pair_tokens]
      exact ⟨i,by simpa [leftSet] using hx,k,by simpa [leftSet] using hy,by simpa using hn,rfl⟩
    · simp only [pattern, Option.some.injEq] at he
      subst w
      simp [rawPalette,leftSet,rightSet,hx,hy]
    · simp only [pattern, Option.some.injEq] at he
      subst w
      simpa [rawPalette,rightSet] using hx
    · simp only [pattern, Option.some.injEq] at he
      subst w
      simp [rawPalette,leftSet,rightSet,hx,hy]
    · simp only [pattern, Option.some.injEq] at he
      subst w
      simp only [rawPalette,inr_mem_disjSum,inl_mem_disjSum,pair_tokens]
      exact ⟨j,by simpa [rightSet] using hx,l,by simpa [rightSet] using hy,by simpa using hn,rfl⟩

def render {A B : Type*} (g : Modes) : Raw A B → Option (Colored A B)
  | .inl (x) => (g.leftEdges.paint x).map (fun z => .inl (z))
  | .inr (.inl (x)) => (g.leftMarks.paint x).map (fun z => .inr (.inl (z)))
  | .inr (.inr (.inl (x))) => (g.rightEdges.paint x).map (fun z => .inr (.inr (.inl (z))))
  | .inr (.inr (.inr (.inl (x)))) => (g.rightMarks.paint x).map (fun z => .inr (.inr (.inr (.inl (z)))))
  | .inr (.inr (.inr (.inr (x)))) => (g.cross.paint x).map (fun z => .inr (.inr (.inr (.inr (z)))))

theorem rendered_mem {A B : Type*} [DecidableEq A] [DecidableEq B]
    (g : Modes) (S : Finset A) (T : Finset B) (q : Colored A B) :
    some q ∈ palette g S T ↔ ∃ w ∈ rawPalette S T, render g w = some q := by
  constructor
  · intro h
    rcases q with z | (z | (z | (z | z)))
    · simp only [palette,some_mem_insertNone,inl_mem_disjSum,Mode.mem_support] at h
      obtain ⟨x,hx,he⟩ := h
      exact ⟨.inl (x),by simpa [rawPalette] using hx,by simp [render,he]⟩
    · simp only [palette,some_mem_insertNone,inl_mem_disjSum,inr_mem_disjSum,Mode.mem_support] at h
      obtain ⟨x,hx,he⟩ := h
      exact ⟨.inr (.inl (x)),by simpa [rawPalette] using hx,by simp [render,he]⟩
    · simp only [palette,some_mem_insertNone,inl_mem_disjSum,inr_mem_disjSum,Mode.mem_support] at h
      obtain ⟨x,hx,he⟩ := h
      exact ⟨.inr (.inr (.inl (x))),by simpa [rawPalette] using hx,by simp [render,he]⟩
    · simp only [palette,some_mem_insertNone,inl_mem_disjSum,inr_mem_disjSum,Mode.mem_support] at h
      obtain ⟨x,hx,he⟩ := h
      exact ⟨.inr (.inr (.inr (.inl (x)))),by simpa [rawPalette] using hx,by simp [render,he]⟩
    · simp only [palette,some_mem_insertNone,inr_mem_disjSum,Mode.mem_support] at h
      obtain ⟨x,hx,he⟩ := h
      exact ⟨.inr (.inr (.inr (.inr (x)))),by simpa [rawPalette] using hx,by simp [render,he]⟩
  · rintro ⟨w,hw,he⟩
    rcases w with x | (x | (x | (x | x)))
    · cases hx : g.leftEdges.paint x with
      | none => simp [render,hx] at he
      | some z =>
        simp only [render,hx,Option.map_some,Option.some.injEq] at he
        subst q
        simp only [palette,some_mem_insertNone,inl_mem_disjSum,Mode.mem_support]
        exact ⟨x,by simpa [rawPalette] using hw,hx⟩
    · cases hx : g.leftMarks.paint x with
      | none => simp [render,hx] at he
      | some z =>
        simp only [render,hx,Option.map_some,Option.some.injEq] at he
        subst q
        simp only [palette,some_mem_insertNone,inl_mem_disjSum,inr_mem_disjSum,Mode.mem_support]
        exact ⟨x,by simpa [rawPalette] using hw,hx⟩
    · cases hx : g.rightEdges.paint x with
      | none => simp [render,hx] at he
      | some z =>
        simp only [render,hx,Option.map_some,Option.some.injEq] at he
        subst q
        simp only [palette,some_mem_insertNone,inl_mem_disjSum,inr_mem_disjSum,Mode.mem_support]
        exact ⟨x,by simpa [rawPalette] using hw,hx⟩
    · cases hx : g.rightMarks.paint x with
      | none => simp [render,hx] at he
      | some z =>
        simp only [render,hx,Option.map_some,Option.some.injEq] at he
        subst q
        simp only [palette,some_mem_insertNone,inl_mem_disjSum,inr_mem_disjSum,Mode.mem_support]
        exact ⟨x,by simpa [rawPalette] using hw,hx⟩
    · cases hx : g.cross.paint x with
      | none => simp [render,hx] at he
      | some z =>
        simp only [render,hx,Option.map_some,Option.some.injEq] at he
        subst q
        simp only [palette,some_mem_insertNone,inr_mem_disjSum,Mode.mem_support]
        exact ⟨x,by simpa [rawPalette] using hw,hx⟩

def edge {A B : Type*} [DecidableEq A] [DecidableEq B]
    (g : Modes) (u v : Vertex A B) : Option (Colored A B) :=
  if u=v then none else (pattern u v).bind (render g)

theorem edge_symm {A B : Type*} [DecidableEq A] [DecidableEq B]
    (g : Modes) (u v : Vertex A B) : edge g u v = edge g v u := by
  by_cases h : u=v
  · subst v
    rfl
  · have hvu : v ≠ u := Ne.symm h
    simp only [edge,if_neg h,if_neg hvu]
    rw [pattern_symm u v]

def realized {V C : Type*} [DecidableEq V] [DecidableEq C]
    (edgeFn : V → V → C) (base : C) (U : Finset V) :=
  insert base (((U ×ˢ U).filter fun z => z.1 ≠ z.2).image (fun z => edgeFn z.1 z.2))

theorem mem_realized {V C : Type*} [DecidableEq V] [DecidableEq C]
    (edgeFn : V → V → C) (base q : C) (U : Finset V) :
    q ∈ realized edgeFn base U ↔ q=base ∨ ∃ u ∈ U, ∃ v ∈ U, u≠v ∧ edgeFn u v=q := by
  simp only [realized,mem_insert,mem_image,mem_filter,mem_product,Prod.exists]
  aesop

theorem exact_palette {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    [DecidableEq (Option (Colored A B))]
    (g : Modes) (U : Finset (Vertex A B)) (hu : none ∈ U) :
    realized (edge g) none U = palette g (leftSet U) (rightSet U) := by
  ext q
  cases q with
  | none => simp [realized,palette]
  | some q =>
    rw [mem_realized, rendered_mem]
    simp only [Option.some_ne_none,false_or]
    constructor
    · rintro ⟨u,hu',v,hv,hn,e⟩
      cases h : pattern u v with
      | none => simp [edge,hn,h] at e
      | some w =>
        exact ⟨w,(raw_realized U hu w).mpr ⟨u,hu',v,hv,hn,h⟩,by simpa [edge,hn,h] using e⟩
    · rintro ⟨w,hw,e⟩
      obtain ⟨u,hu',v,hv,hn,h⟩ := (raw_realized U hu w).mp hw
      exact ⟨u,hu',v,hv,hn,by simpa [edge,hn,h] using e⟩

theorem actual_palette_card {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    [DecidableEq (Option (Colored A B))]
    (g : Modes) (U : Finset (Vertex A B)) (hu : none ∈ U) :
    (realized (edge g) none U).card = g.mass (leftSet U).card (rightSet U).card := by
  rw [exact_palette g U hu,palette_card]

end Erickson.Homogeneous

namespace Erickson.Homogeneous

open Finset
open OMA.S_opg_exact_colorings_of_graphs
open OMA.R_opg_exact_colorings_of_graphs_R2
open OMA.R_opg_exact_colorings_of_graphs_R2_H1_R1

theorem homogeneous {a b c m : Nat} (g : Modes) (hn : a+b ≤ 2*c)
    (hc : g.mass a b = c)
    (ok : ∀ i : Fin (a+1), ∀ j : Fin (b+1), g.mass i.val j.val ≠ m) : ¬ P c m := by
  classical
  let W := Vertex (Fin a) (Fin b)
  let K : Finset (Option (Colored (Fin a) (Fin b))) := realized (edge g) none (univ : Finset W)
  have belongs (u v : W) : edge g u v ∈ K := by
    change edge g u v ∈ realized (edge g) none univ
    rw [mem_realized]
    by_cases eq : u=v
    · left
      simp [edge,eq]
    · exact Or.inr ⟨u,mem_univ _,v,mem_univ _,eq,rfl⟩
  let e (u v : W) : ↥K := ⟨edge g u v,belongs u v⟩
  have e_base : (e none none).val = none := by simp [e,edge]
  have lift_mem (U : Finset W) (q : ↥K) :
      q ∈ realized e (e none none) U ↔ q.val ∈ realized (edge g) none U := by
    rw [mem_realized,mem_realized]
    constructor
    · rintro (hq | ⟨u,hu,v,hv,ne,col⟩)
      · exact Or.inl ((congrArg (fun z : ↥K => z.val) hq).trans e_base)
      · exact Or.inr ⟨u,hu,v,hv,ne,congrArg (fun z : ↥K => z.val) col⟩
    · rintro (hq | ⟨u,hu,v,hv,ne,col⟩)
      · exact Or.inl (Subtype.ext (hq.trans e_base.symm))
      · exact Or.inr ⟨u,hu,v,hv,ne,Subtype.ext col⟩
  have incl (U : Finset W) : realized (edge g) none U ⊆ K := by
    intro q h
    rw [mem_realized] at h
    rcases h with rfl | ⟨u,_,v,_,_,rfl⟩
    · exact Finset.mem_insert_self _ _
    · exact belongs u v
  have im (U : Finset W) :
      (realized e (e none none) U).image Subtype.val = realized (edge g) none U := by
    ext q
    rw [mem_image]
    constructor
    · rintro ⟨q',hq,rfl⟩
      exact (lift_mem U q').mp hq
    · intro hq
      exact ⟨⟨q,incl U hq⟩,(lift_mem U ⟨q,incl U hq⟩).mpr hq,rfl⟩
  have whole : K.card = c := by
    change (realized (edge g) none (univ : Finset W)).card = c
    rw [actual_palette_card g _ (mem_univ none)]
    simpa [W,leftSet,rightSet] using hc
  have cardK : Fintype.card ↥K = c := by simpa using whole
  apply avoid_iff_finite.mpr
  apply transfer (V := Fin a ⊕ Fin b) (by simpa using hn) cardK e
    (fun u v => Subtype.ext (edge_symm g u v))
  change realized e (e none none) univ = univ ∧
    ∀ U : Finset W, none ∈ U → (realized e (e none none) U).card ≠ m
  constructor
  · ext q
    exact iff_of_true ((lift_mem univ q).mpr q.property) (mem_univ q)
  · intro U hu
    rw [← card_image_of_injective _ Subtype.val_injective, im, actual_palette_card g U hu]
    have hl : (leftSet U).card ≤ a := by simpa using (Finset.card_le_univ (leftSet U))
    have hr : (rightSet U).card ≤ b := by simpa using (Finset.card_le_univ (rightSet U))
    exact ok ⟨_,Nat.lt_succ_of_le hl⟩ ⟨_,Nat.lt_succ_of_le hr⟩

end Erickson.Homogeneous

namespace OMA.EricksonBoundary

private theorem triangle_refutes {c m : Nat} (goal : TriangleGoal c m) :
    ¬ OMA.S_opg_exact_colorings_of_graphs.P c m := by
  obtain ⟨p,L,e,d,hp,odd,hd,hc,left,right,reject⟩ := goal
  exact Erickson.TriangleDirections.avoid_by_triangles hp odd hd hc left right reject

private theorem small_configuration {g p : Nat} (least : LeastMissing g p)
    (small : p < 29) : ∃ (N : Nat) (_ : SieveParameters p N),
      (p=3 ∧ N=2) ∨ (p=5 ∧ N=6) ∨ (p=7 ∧ N=12) ∨ (p=11 ∧ N=18) ∨ (p=13 ∧ N=24) ∨ (p=17 ∧ N=30) ∨ (p=19 ∧ N=150) ∨ (p=23 ∧ N=1050) := by
  rcases small_missing least small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨2,configuration3,by decide⟩
  · exact ⟨6,configuration5,by decide⟩
  · exact ⟨12,configuration7,by decide⟩
  · exact ⟨18,configuration11,by decide⟩
  · exact ⟨24,configuration13,by decide⟩
  · exact ⟨30,configuration17,by decide⟩
  · exact ⟨150,configuration19,by decide⟩
  · exact ⟨1050,configuration23,by decide⟩

end OMA.EricksonBoundary

namespace EricksonInterior

def pointsCover (points : List Nat) (first stop : Nat) : Bool :=
  (List.range (stop-first)).all fun i => decide (first+i ∈ points)

private theorem point_listed {points : List Nat} {first stop c : Nat}
    (checked : pointsCover points first stop = true) (low : first ≤ c)
    (high : c < stop) : c ∈ points := by
  have idx : c-first ∈ List.range (stop-first) := List.mem_range.mpr (by omega)
  have hit : first + (c-first) ∈ points :=
    of_decide_eq_true (List.all_eq_true.mp checked (c-first) idx)
  rwa [show first+(c-first)=c by omega] at hit

def checkCover (points : List Nat) (stop first : Nat) : List (Nat × Nat) → Bool
  | [] => pointsCover points first (stop+1)
  | x :: xs => pointsCover points first x.1 && checkCover points stop (x.2+1) xs

theorem cover_sound {points : List Nat} {first stop c : Nat} {spans : List (Nat × Nat)}
    (checked : checkCover points stop first spans = true) (low : first ≤ c)
    (high : c ≤ stop) :
    (∃ v ∈ spans, v.1 ≤ c ∧ c ≤ v.2) ∨ c ∈ points := by
  induction spans generalizing first with
  | nil => exact Or.inr (point_listed checked low (by omega))
  | cons r rs ih =>
    obtain ⟨before,after⟩ := Bool.and_eq_true_iff.mp checked
    by_cases left : c < r.1
    · exact Or.inr (point_listed before low left)
    by_cases right : c ≤ r.2
    · exact Or.inl ⟨r,List.mem_cons_self,by omega,right⟩
    rcases ih after (by omega) with ⟨v,hv,lo,hi⟩ | hp
    · exact Or.inl ⟨v,List.mem_cons_of_mem r hv,lo,hi⟩
    · exact Or.inr hp

end EricksonInterior

namespace EricksonInterior

structure SieveRow where
  prime : Nat
  stride : Nat
  threshold : Nat
deriving DecidableEq

def rows : List SieveRow :=
  [⟨3, 1, 108⟩, ⟨5, 3, 700⟩, ⟨7, 15, 2548⟩, ⟨11, 105, 9196⟩,
   ⟨13, 1155, 16900⟩, ⟨17, 15015, 35836⟩, ⟨19, 255255, 218044⟩,
   ⟨23, 4849845, 2223916⟩]

def gaps (s : SieveRow) : List Nat :=
  ((List.range ((s.threshold - 1) / s.stride + 1)).map (s.stride * ·)).filter
    fun g => decide (0 < g ∧ 2 ∣ g ∧ ¬s.prime ∣ g)

def divisorCap (g initial : Nat) : List Nat → Nat
  | [] => initial
  | a :: rest =>
    if 2 ≤ a ∧ ¬a ∣ g then min (a * (g+1)) (divisorCap g initial rest)
    else divisorCap g initial rest

def lastColor (s : SieveRow) (g : Nat) : Nat :=
  divisorCap g ((g+1)^2) (List.range (s.prime+1))

def firstColor (g : Nat) : Nat := max 11 (2*g+3)

theorem mem_gaps {s : SieveRow} {g : Nat} (stridePos : 0 < s.stride)
    (below : g < s.threshold) (multiple : s.stride ∣ g) (positive : 0 < g)
    (even : 2 ∣ g) (miss : ¬s.prime ∣ g) : g ∈ gaps s := by
  obtain ⟨k,hk⟩ := multiple
  have hkBound : k ≤ (s.threshold - 1) / s.stride := by
    apply (Nat.le_div_iff_mul_le stridePos).2
    rw [Nat.mul_comm k s.stride, ← hk]
    omega
  apply List.mem_filter.mpr
  exact ⟨List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), hk.symm⟩,
    decide_eq_true ⟨positive,even,miss⟩⟩

private theorem cap_sound {g c initial : Nat} (start : c ≤ initial)
    (fits : ∀ a, 2 ≤ a → a*(g+1) ≤ c-1 → a ∣ g) :
    ∀ keys : List Nat, c ≤ divisorCap g initial keys := by
  intro keys
  induction keys with
  | nil => exact start
  | cons a rest ih =>
    simp only [divisorCap]
    split
    next h =>
      have hb : ¬a*(g+1) ≤ c-1 := fun t => h.2 (fits a h.1 t)
      exact Nat.le_min.mpr ⟨by omega, ih⟩
    next => exact ih

theorem registered_color_range {s : SieveRow} {c m g : Nat}
    (gap : g = c-m) (below : m < c) (large : 10 < c) (interior : c+2 < 2*m)
    (square : c ≤ (g+1)^2) (fits : ∀ a, 2 ≤ a → a*(g+1) ≤ c-1 → a ∣ g) :
    firstColor g ≤ c ∧ c ≤ lastColor s g := by
  exact ⟨Nat.max_le.mpr ⟨by omega,by omega⟩,cap_sound square fits _⟩

set_option maxRecDepth 100000 in
theorem checked_bounds :
    (rows.all fun s => (gaps s).all fun g =>
      decide (g ≤ 30030 ∧ lastColor s g ≤ 120124)) = true := by decide +kernel

theorem residual_bounds {s : SieveRow} {g c : Nat} (member : s ∈ rows)
    (gapMember : g ∈ gaps s) (within : c ≤ lastColor s g) : g ≤ 30030 ∧ c ≤ 120124 := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp checked_bounds s member) g gapMember
  have limits : g ≤ 30030 ∧ lastColor s g ≤ 120124 := of_decide_eq_true h
  exact ⟨limits.1,Nat.le_trans within limits.2⟩

def pairCount (s : SieveRow) : Nat :=
  ((gaps s).map fun g => lastColor s g + 1 - firstColor g).sum

set_option maxRecDepth 100000 in
theorem fallback_counts :
    (rows.map (fun s => (gaps s).length)).sum = 249 ∧
    (rows.map (fun s => ((gaps s).filter (fun g => firstColor g ≤ lastColor s g)).length)).sum = 248 ∧
    (rows.map pairCount).sum = 1526811 := by decide +kernel

end EricksonInterior

namespace EricksonInterior

def TriangleWitness (c m : Nat) : Prop :=
  ∃ p L e d : Nat, 0 < p ∧ L%2=1 ∧ d ≤ L ∧ c=p*(3*L+e)+d+1 ∧
    3*L+e+d+1 < m ∧ p*(L+e)+d+1 < m ∧ ∀ i, 2 ≤ i → i ≤ p → ¬ i ∣ m-1-d

def intervalFactorial : Nat → Nat
  | 0 => 1
  | a+1 => (a+1) * intervalFactorial a

private theorem divides_intervalFactorial {i a : Nat} (pos : 0 < i) (le : i ≤ a) :
    i ∣ intervalFactorial a := by
  induction a with
  | zero => omega
  | succ a ih =>
    unfold intervalFactorial
    by_cases eq : i = a+1
    · subst i
      exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_left _ _)

private theorem reject_divisors {v a : Nat} (cop : Nat.gcd v (intervalFactorial a) = 1)
    {i : Nat} (lower : 2 ≤ i) (upper : i ≤ a) : ¬ i ∣ v := by
  intro hi
  have h := Nat.dvd_gcd hi (divides_intervalFactorial (by omega) upper)
  rw [cop] at h
  have := Nat.le_of_dvd (by decide : 0 < 1) h
  omega

def intervalValid (g lo hi a b : Nat) : Bool :=
  let L := 2*((b/3-1)/2)+1
  let e := b-3*L
  decide (2 ≤ a ∧ L%2=1 ∧ b=3*L+e ∧ a*b+1 ≤ lo ∧ hi ≤ a*b+1+L ∧
    g < (a-1)*b ∧ g < 2*a*L ∧ (a*b-g).gcd (intervalFactorial a)=1)

theorem interval_triangle {g lo hi a b c m : Nat}
    (valid : intervalValid g lo hi a b = true) (lower : lo ≤ c) (upper : c ≤ hi)
    (gap : c = m+g) : TriangleWitness c m := by
  let L := 2*((b/3-1)/2)+1
  let e := b-3*L
  have h : 2 ≤ a ∧ L%2=1 ∧ b=3*L+e ∧ a*b+1 ≤ lo ∧ hi ≤ a*b+1+L ∧
      g < (a-1)*b ∧ g < 2*a*L ∧ (a*b-g).gcd (intervalFactorial a)=1 :=
    of_decide_eq_true valid
  obtain ⟨ha,odd,split,start,stop,left,right,coprime⟩ := h
  let d := c-(a*b+1)
  have palette : c = a*b+d+1 := by dsimp [d]; omega
  have algLeft : (a-1)*b+b = a*b := by
    cases a with
    | zero => omega
    | succ a => simp [Nat.succ_mul]
  have algRight : a*b = 2*(a*L)+a*(L+e) := calc
    a*b = a*(2*L+(L+e)) := by congr 1; omega
    _ = a*(2*L) + a*(L+e) := Nat.mul_add _ _ _
    _ = 2*(a*L)+a*(L+e) := by rw [Nat.mul_left_comm a 2 L]
  rw [Nat.mul_assoc] at right
  refine ⟨a,L,e,d,by omega,odd,by omega,?_,by omega,by omega,?_⟩
  · simpa only [← split] using palette
  · intro i hmin hmax
    have target : m-1-d = a*b-g := by omega
    rw [target]
    exact reject_divisors coprime hmin hmax

end EricksonInterior

namespace EricksonInterior

structure IntervalRow where
  lo : Nat
  hi : Nat
  a : Nat
  b : Nat
  deriving DecidableEq

def decodeIntervals (cap cursor : Nat) : List Nat → List IntervalRow
  | [] => []
  | code :: rest =>
    let skip := code % 32
    let a := code / 32 % 64
    let b := code / 2048
    let L := 2*((b/3-1)/2)+1
    let stop := min cap (a*b+1+L)
    ⟨cursor+skip,stop,a,b⟩ :: decodeIntervals cap (stop+1) rest

structure CheckedIntervals where
  gap : Nat
  entries : List IntervalRow
  verified : (entries.all fun z => intervalValid gap z.lo z.hi z.a z.b) = true

end EricksonInterior

namespace EricksonInterior

def intervalGap4 : CheckedIntervals :=
  ⟨4, decodeIntervals 15 11 [
    6240], by decide +kernel⟩

def intervalGap6 : CheckedIntervals :=
  ⟨6, decodeIntervals 28 15 [
    10411], by decide +kernel⟩

def intervalGap8 : CheckedIntervals :=
  ⟨8, decodeIntervals 27 19 [
    6371,10402], by decide +kernel⟩

def intervalGap10 : CheckedIntervals :=
  ⟨10, decodeIntervals 33 23 [
    6368,18532], by decide +kernel⟩

def intervalGap12 : CheckedIntervals :=
  ⟨12, decodeIntervals 65 27 [
    10473,14572,22692], by decide +kernel⟩

def intervalGap14 : CheckedIntervals :=
  ⟨14, decodeIntervals 45 31 [
    18528,22626,26722], by decide +kernel⟩

def intervalGap16 : CheckedIntervals :=
  ⟨16, decodeIntervals 51 35 [
    22624,26722,30818], by decide +kernel⟩

def intervalGap18 : CheckedIntervals :=
  ⟨18, decodeIntervals 76 39 [
    22705,26790], by decide +kernel⟩

def intervalGap20 : CheckedIntervals :=
  ⟨20, decodeIntervals 63 43 [
    30819,34912,39008], by decide +kernel⟩

def intervalGap22 : CheckedIntervals :=
  ⟨22, decodeIntervals 69 47 [
    30816,34912,39008,43104], by decide +kernel⟩

def intervalGap24 : CheckedIntervals :=
  ⟨24, decodeIntervals 125 51 [
    22693,26790,22760,34980,26848,39072,47278,22880], by decide +kernel⟩

def intervalGap26 : CheckedIntervals :=
  ⟨26, decodeIntervals 81 55 [
    34912,39008,43104,47200,51296], by decide +kernel⟩

def intervalGap28 : CheckedIntervals :=
  ⟨28, decodeIntervals 87 59 [
    39008,43104,47200,51296,55392], by decide +kernel⟩

def intervalGap30 : CheckedIntervals :=
  ⟨30, decodeIntervals 124 63 [
    22767,26858,35064], by decide +kernel⟩

def intervalGap32 : CheckedIntervals :=
  ⟨32, decodeIntervals 99 67 [
    43104,47200,51296,55392,59488,63584], by decide +kernel⟩

def intervalGap34 : CheckedIntervals :=
  ⟨34, decodeIntervals 105 71 [
    47200,51296,55392,59488,63584,67680], by decide +kernel⟩

def intervalGap36 : CheckedIntervals :=
  ⟨36, decodeIntervals 185 75 [
    22755,34980,39076,47278,35040,51360,39136,26980,59552,63648,71850], by decide +kernel⟩

def intervalGap38 : CheckedIntervals :=
  ⟨38, decodeIntervals 117 79 [
    51296,55392,59488,63584,67680,75872], by decide +kernel⟩

def intervalGap40 : CheckedIntervals :=
  ⟨40, decodeIntervals 123 83 [
    55392,59488,63584,67680,75872], by decide +kernel⟩

def intervalGap42 : CheckedIntervals :=
  ⟨42, decodeIntervals 172 87 [
    34976,39076,47278,22880,51360,26986,59552,63648,27044], by decide +kernel⟩

def intervalGap44 : CheckedIntervals :=
  ⟨44, decodeIntervals 135 91 [
    59488,63584,67680,75872,84064], by decide +kernel⟩

def intervalGap46 : CheckedIntervals :=
  ⟨46, decodeIntervals 141 95 [
    63584,67680,75872,84064,92256], by decide +kernel⟩

def intervalGap48 : CheckedIntervals :=
  ⟨48, decodeIntervals 245 99 [
    39072,47278,35040,51360,59564,63648,47328,71846,75936,84136,88224,96422], by decide +kernel⟩

def intervalGap50 : CheckedIntervals :=
  ⟨50, decodeIntervals 153 103 [
    67680,75872,84064,92256,100448], by decide +kernel⟩

def intervalGap52 : CheckedIntervals :=
  ⟨52, decodeIntervals 159 107 [
    71776,79968,88160,96352,104544], by decide +kernel⟩

def intervalGap54 : CheckedIntervals :=
  ⟨54, decodeIntervals 220 111 [
    47269,22880,51360,39136,26980,59552,63648,47328,71846,75936,59622,84128,88224], by decide +kernel⟩

def intervalGap56 : CheckedIntervals :=
  ⟨56, decodeIntervals 171 115 [
    75872,84064,92256,100448,108640], by decide +kernel⟩

def intervalGap58 : CheckedIntervals :=
  ⟨58, decodeIntervals 177 119 [
    79968,88160,96352,104544,116832], by decide +kernel⟩

def intervalGap60 : CheckedIntervals :=
  ⟨60, decodeIntervals 427 123 [
    35040,39144,26980,47342,27040,35182,59626,39264,63714,47482,76000,84208,88288,39464,96480,100576,108780,47650,
    76136,121056], by decide +kernel⟩

def intervalGap62 : CheckedIntervals :=
  ⟨62, decodeIntervals 189 127 [
    84064,92256,100448,108640,120928], by decide +kernel⟩

def intervalGap64 : CheckedIntervals :=
  ⟨64, decodeIntervals 195 131 [
    88160,96352,104544,116832,129120], by decide +kernel⟩

def intervalGap66 : CheckedIntervals :=
  ⟨66, decodeIntervals 268 135 [
    39136,59558,63648,27044,71842,75936,59622,84128,88224,96422,100512,76000], by decide +kernel⟩

def intervalChunk00 : List CheckedIntervals :=
  [intervalGap4,intervalGap6,intervalGap8,intervalGap10,intervalGap12,intervalGap14,intervalGap16,intervalGap18,intervalGap20,intervalGap22,intervalGap24,intervalGap26,intervalGap28,intervalGap30,intervalGap32,intervalGap34,intervalGap36,intervalGap38,intervalGap40,intervalGap42,intervalGap44,intervalGap46,intervalGap48,intervalGap50,intervalGap52,intervalGap54,intervalGap56,intervalGap58,intervalGap60,intervalGap62,intervalGap64,intervalGap66]

end EricksonInterior

namespace EricksonInterior

def intervalGap68 : CheckedIntervals :=
  ⟨68, decodeIntervals 207 139 [
    92256,100448,108640,120928,133216], by decide +kernel⟩

def intervalGap70 : CheckedIntervals :=
  ⟨70, decodeIntervals 213 143 [
    96352,104544,116832,129120,141408], by decide +kernel⟩

def intervalGap72 : CheckedIntervals :=
  ⟨72, decodeIntervals 365 147 [
    59552,63648,47328,27040,71842,75936,59622,84128,88224,96422,100512,76000,108704,112800,120994,125088,133280,100576,
    145568], by decide +kernel⟩

def intervalGap74 : CheckedIntervals :=
  ⟨74, decodeIntervals 225 151 [
    100448,108640,120928,133216,145504], by decide +kernel⟩

def intervalGap76 : CheckedIntervals :=
  ⟨76, decodeIntervals 231 155 [
    104544,116832,129120,141408], by decide +kernel⟩

def intervalGap78 : CheckedIntervals :=
  ⟨78, decodeIntervals 316 159 [
    63648,47328,71846,75936,84136,88224,96422,100512,76000,108704,112800,84192,120992,125088], by decide +kernel⟩

def intervalGap80 : CheckedIntervals :=
  ⟨80, decodeIntervals 243 163 [
    108640,120928,133216,145504,161888], by decide +kernel⟩

def intervalGap82 : CheckedIntervals :=
  ⟨82, decodeIntervals 249 167 [
    112736,125024,137312,149600,165984], by decide +kernel⟩

def intervalGap84 : CheckedIntervals :=
  ⟨84, decodeIntervals 425 171 [
    71845,75936,84136,88224,96422,100512,108708,112800,120994,125088,133280,137376,145568,149664,157856,161952,170144], by decide +kernel⟩

def intervalGap86 : CheckedIntervals :=
  ⟨86, decodeIntervals 261 175 [
    116832,129120,141408,157792,174176], by decide +kernel⟩

def intervalGap88 : CheckedIntervals :=
  ⟨88, decodeIntervals 267 179 [
    120928,133216,145504,161888,178272], by decide +kernel⟩

def intervalGap90 : CheckedIntervals :=
  ⟨90, decodeIntervals 364 183 [
    35173,59626,63716,39348,47456,76000,84208,88288,59748,96480,100576,39522], by decide +kernel⟩

def intervalGap92 : CheckedIntervals :=
  ⟨92, decodeIntervals 279 187 [
    125024,137312,149600,165984,182368], by decide +kernel⟩

def intervalGap94 : CheckedIntervals :=
  ⟨94, decodeIntervals 285 191 [
    129120,141408,157792,174176,190560], by decide +kernel⟩

def intervalGap96 : CheckedIntervals :=
  ⟨96, decodeIntervals 485 195 [
    75936,59622,84128,88224,96422,100512,76000,108704,112800,84192,120992,125088,133280,100576,145568,149664,157856,161952,
    170144,174240,182432,194720], by decide +kernel⟩

def intervalGap98 : CheckedIntervals :=
  ⟨98, decodeIntervals 297 199 [
    133216,145504,161888,178272,198752], by decide +kernel⟩

def intervalGap100 : CheckedIntervals :=
  ⟨100, decodeIntervals 303 203 [
    137312,149600,165984,182368,202848], by decide +kernel⟩

def intervalGap102 : CheckedIntervals :=
  ⟨102, decodeIntervals 412 207 [
    84128,88224,96422,100512,76000,108704,112800,120994,125088,133280,100576,145568,149664,157856,161952], by decide +kernel⟩

def intervalGap104 : CheckedIntervals :=
  ⟨104, decodeIntervals 315 211 [
    141408,157792,174176,190560,211040], by decide +kernel⟩

def intervalGap106 : CheckedIntervals :=
  ⟨106, decodeIntervals 321 215 [
    145504,161888,178272,198752], by decide +kernel⟩

def intervalGap108 : CheckedIntervals :=
  ⟨108, decodeIntervals 545 219 [
    88224,96422,100512,76000,108704,112800,84192,120992,125088,133280,137376,145568,149664,157856,161952,170144,174240,182432,
    194720,207008,219296], by decide +kernel⟩

def intervalGap114 : CheckedIntervals :=
  ⟨114, decodeIntervals 460 231 [
    96421,100512,108708,112800,84192,120992,125088,133280,100576,145568,149664,157856,161952,170144,174240,182432], by decide +kernel⟩

def intervalGap120 : CheckedIntervals :=
  ⟨120, decodeIntervals 847 243 [
    39333,76006,84208,88288,59748,96480,100576,39522,108772,47650,63908,121056,125152,84324,137444,76192,59936,145632,
    149728,47840,157922,162016,170210,96674,182496,121184,60128,125280,198880,207072,137568,219360,145760,231648,243940], by decide +kernel⟩

def intervalGap126 : CheckedIntervals :=
  ⟨126, decodeIntervals 508 255 [
    100512,108708,112800,35360,120992,125088,133280,137376,145568,149664,157856,161952,170144,174240,182432,194720,207008], by decide +kernel⟩

def intervalGap132 : CheckedIntervals :=
  ⟨132, decodeIntervals 665 267 [
    108704,112800,35360,120992,125088,133280,100576,145568,149664,157856,161952,170144,174240,182432,194720,207008,219296,231584,
    243872,260256], by decide +kernel⟩

def intervalGap138 : CheckedIntervals :=
  ⟨138, decodeIntervals 556 279 [
    112800,84192,120992,125088,133280,137376,145568,149664,157856,161952,170144,174240,182432,194720,207008,219296], by decide +kernel⟩

def intervalGap144 : CheckedIntervals :=
  ⟨144, decodeIntervals 725 291 [
    84192,120992,125088,133280,100576,145568,149664,157856,161952,170144,174240,182432,194720,207008,219296,231584,243872,260256,
    272544,284832], by decide +kernel⟩

def intervalGap150 : CheckedIntervals :=
  ⟨150, decodeIntervals 604 303 [
    88288,59748,96480,100576,39522,108772,47650,76136,121056,125152,137462,76192,145636,149728,84384,157920,162016,170210], by decide +kernel⟩

def intervalGap156 : CheckedIntervals :=
  ⟨156, decodeIntervals 785 315 [
    125088,133280,100576,145568,149664,157856,161952,170144,174240,182432,194720,207008,219296,231584,243872,260256,272544,284832,
    297120,309408], by decide +kernel⟩

def intervalGap162 : CheckedIntervals :=
  ⟨162, decodeIntervals 652 327 [
    133280,100576,145568,149664,157856,161952,170144,174240,182432,194720,207008,219296,231584,243872,260256], by decide +kernel⟩

def intervalGap168 : CheckedIntervals :=
  ⟨168, decodeIntervals 845 339 [
    137376,145568,149664,157856,161952,170144,174240,182432,194720,207008,219296,231584,243872,260256,272544,284832,297120,309408,
    329888], by decide +kernel⟩

def intervalGap174 : CheckedIntervals :=
  ⟨174, decodeIntervals 700 351 [
    100576,145568,149664,157856,161952,170144,174240,182432,194720,207008,219296,231584,243872,260256,272544], by decide +kernel⟩

def intervalChunk01 : List CheckedIntervals :=
  [intervalGap68,intervalGap70,intervalGap72,intervalGap74,intervalGap76,intervalGap78,intervalGap80,intervalGap82,intervalGap84,intervalGap86,intervalGap88,intervalGap90,intervalGap92,intervalGap94,intervalGap96,intervalGap98,intervalGap100,intervalGap102,intervalGap104,intervalGap106,intervalGap108,intervalGap114,intervalGap120,intervalGap126,intervalGap132,intervalGap138,intervalGap144,intervalGap150,intervalGap156,intervalGap162,intervalGap168,intervalGap174]

end EricksonInterior

namespace EricksonInterior

def intervalGap180 : CheckedIntervals :=
  ⟨180, decodeIntervals 1267 363 [
    39520,108772,47650,63908,121056,125152,84324,137444,59938,145632,149728,84384,157920,162016,170210,96674,182496,186592,
    60128,125280,198880,207072,137568,219360,145760,231648,243940,162144,260320,272608,284896,293088,305376,309472,321760,334048,
    346336,354528], by decide +kernel⟩

def intervalGap186 : CheckedIntervals :=
  ⟨186, decodeIntervals 748 375 [
    149664,157856,161952,170144,174240,182432,194720,207008,219296,231584,243872,260256,272544,284832,297120], by decide +kernel⟩

def intervalGap192 : CheckedIntervals :=
  ⟨192, decodeIntervals 965 387 [
    157856,161952,170144,174240,182432,194720,207008,219296,231584,243872,260256,272544,284832,297120,309408,329888,346272,366752,
    391328], by decide +kernel⟩

def intervalGap198 : CheckedIntervals :=
  ⟨198, decodeIntervals 796 399 [
    161952,170144,174240,182432,194720,207008,219296,231584,243872,260256,272544,284832,297120,309408], by decide +kernel⟩

def intervalGap204 : CheckedIntervals :=
  ⟨204, decodeIntervals 1025 411 [
    161952,170144,174240,182432,194720,207008,219296,231584,243872,260256,272544,284832,297120,309408,329888,346272,366752,391328,
    415904], by decide +kernel⟩

def intervalGap210 : CheckedIntervals :=
  ⟨210, decodeIntervals 844 423 [
    47727,84326,88424,76192,59936,96622,84384,88492,108906,96682,76322,121192,60128,125280,108960,84512,64226,88616,
    137568,121256,145760,149856,88672,60330], by decide +kernel⟩

def intervalGap216 : CheckedIntervals :=
  ⟨216, decodeIntervals 1085 435 [
    174240,182432,194720,207008,219296,231584,243872,260256,272544,284832,297120,309408,329888,346272,366752,391328,415904,440480], by decide +kernel⟩

def intervalGap222 : CheckedIntervals :=
  ⟨222, decodeIntervals 892 447 [
    182432,194720,207008,219296,231584,243872,260256,272544,284832,297120,309408,329888,346272], by decide +kernel⟩

def intervalGap228 : CheckedIntervals :=
  ⟨228, decodeIntervals 1145 459 [
    186528,198816,211104,223392,235680,247968,260256,272544,284832,297120,309408,329888,346272,366752,391328,415904,440480], by decide +kernel⟩

def intervalGap234 : CheckedIntervals :=
  ⟨234, decodeIntervals 940 471 [
    186528,198816,211104,223392,235680,247968,260256,272544,284832,297120,309408,329888,346272,366752], by decide +kernel⟩

def intervalGap240 : CheckedIntervals :=
  ⟨240, decodeIntervals 1687 483 [
    76192,145636,149728,84384,157920,162016,170210,182510,121184,125282,198880,207072,211168,219360,145760,231648,88672,243938,
    162144,260320,272608,284896,293088,305376,309472,321760,334048,346336,354528,370912,383200,395488,407776,415968,432352,452832,
    469216,489696], by decide +kernel⟩

def intervalGap246 : CheckedIntervals :=
  ⟨246, decodeIntervals 988 495 [
    198816,211104,223392,235680,247968,260256,272544,284832,297120,309408,329888,346272,366752,391328], by decide +kernel⟩

def intervalGap252 : CheckedIntervals :=
  ⟨252, decodeIntervals 1265 507 [
    207008,219296,231584,243872,260256,272544,284832,297120,309408,329888,346272,366752,391328,415904,440480,469152,493728], by decide +kernel⟩

def intervalGap258 : CheckedIntervals :=
  ⟨258, decodeIntervals 1036 519 [
    211104,223392,235680,247968,260256,272544,284832,297120,309408,329888,346272,366752,391328,415904], by decide +kernel⟩

def intervalGap264 : CheckedIntervals :=
  ⟨264, decodeIntervals 1325 531 [
    211104,223392,235680,247968,260256,272544,284832,297120,309408,329888,346272,366752,391328,415904,440480,469152,493728,526496], by decide +kernel⟩

def intervalGap270 : CheckedIntervals :=
  ⟨270, decodeIntervals 1084 543 [
    157920,162016,170210,182510,121184,60128,125280,198880,207072,137568,219360,223456,231648,88672,243938,162144,260320,272608,
    284896,293088,305376], by decide +kernel⟩

def intervalGap276 : CheckedIntervals :=
  ⟨276, decodeIntervals 1385 555 [
    223392,235680,247968,260256,272544,284832,297120,309408,329888,346272,366752,391328,415904,440480,469152,493728,526496,555168], by decide +kernel⟩

def intervalGap282 : CheckedIntervals :=
  ⟨282, decodeIntervals 1132 567 [
    231584,243872,260256,272544,284832,297120,309408,329888,346272,366752,391328,415904,440480], by decide +kernel⟩

def intervalGap288 : CheckedIntervals :=
  ⟨288, decodeIntervals 1445 579 [
    235680,247968,260256,272544,284832,297120,309408,329888,346272,366752,391328,415904,440480,469152,493728,526496,555168], by decide +kernel⟩

def intervalGap294 : CheckedIntervals :=
  ⟨294, decodeIntervals 1180 591 [
    235680,247968,260256,272544,284832,297120,309408,329888,346272,366752,391328,415904,440480,469152], by decide +kernel⟩

def intervalGap300 : CheckedIntervals :=
  ⟨300, decodeIntervals 2107 603 [
    170208,96674,182496,121184,60128,198882,207072,137568,219360,145760,231648,243940,162144,260320,272608,284896,293088,305376,
    309472,321760,334048,346336,354528,370912,383200,395488,407776,415968,432352,452832,469216,489696,506080,526560,551136,575712,
    600288], by decide +kernel⟩

def intervalGap306 : CheckedIntervals :=
  ⟨306, decodeIntervals 1228 615 [
    247968,260256,272544,284832,297120,309408,329888,346272,366752,391328,415904,440480,469152,493728], by decide +kernel⟩

def intervalGap312 : CheckedIntervals :=
  ⟨312, decodeIntervals 1565 627 [
    256160,272544,284832,297120,309408,329888,346272,366752,391328,415904,440480,469152,493728,526496,555168,592032,628896], by decide +kernel⟩

def intervalGap318 : CheckedIntervals :=
  ⟨318, decodeIntervals 1276 639 [
    260256,272544,284832,297120,309408,329888,346272,366752,391328,415904,440480,469152,493728], by decide +kernel⟩

def intervalGap324 : CheckedIntervals :=
  ⟨324, decodeIntervals 1625 651 [
    260256,272544,284832,297120,309408,329888,346272,366752,391328,415904,440480,469152,493728,526496,555168,592032,628896], by decide +kernel⟩

def intervalGap330 : CheckedIntervals :=
  ⟨330, decodeIntervals 1324 663 [
    186592,60128,198882,207072,211168,219360,223456,231648,88672,243938,137632,260320,272608,284896,293088,305376,309472,321760,
    334048,346336,354528,370912], by decide +kernel⟩

def intervalGap336 : CheckedIntervals :=
  ⟨336, decodeIntervals 1685 675 [
    272544,284832,297120,309408,329888,346272,366752,391328,415904,440480,469152,493728,526496,555168,592032,628896,665760], by decide +kernel⟩

def intervalGap342 : CheckedIntervals :=
  ⟨342, decodeIntervals 1372 687 [
    280736,297120,309408,329888,346272,366752,391328,415904,440480,469152,493728,526496,555168], by decide +kernel⟩

def intervalGap348 : CheckedIntervals :=
  ⟨348, decodeIntervals 1745 699 [
    284832,297120,309408,329888,346272,366752,391328,415904,440480,469152,493728,526496,555168,592032,628896,665760,702624], by decide +kernel⟩

def intervalGap354 : CheckedIntervals :=
  ⟨354, decodeIntervals 1420 711 [
    284832,297120,309408,329888,346272,366752,391328,415904,440480,469152,493728,526496,555168], by decide +kernel⟩

def intervalGap360 : CheckedIntervals :=
  ⟨360, decodeIntervals 2527 723 [
    211168,219360,145760,231648,88672,243938,162144,260320,272608,284896,293088,305376,309472,321760,334048,346336,354528,370912,
    383200,395488,407776,415968,432352,452832,469216,489696,506080,526560,551136,575712,600288,628960,653536,678112,702688,735456], by decide +kernel⟩

def intervalGap366 : CheckedIntervals :=
  ⟨366, decodeIntervals 1468 735 [
    297120,309408,329888,346272,366752,391328,415904,440480,469152,493728,526496,555168,592032], by decide +kernel⟩

def intervalChunk02 : List CheckedIntervals :=
  [intervalGap180,intervalGap186,intervalGap192,intervalGap198,intervalGap204,intervalGap210,intervalGap216,intervalGap222,intervalGap228,intervalGap234,intervalGap240,intervalGap246,intervalGap252,intervalGap258,intervalGap264,intervalGap270,intervalGap276,intervalGap282,intervalGap288,intervalGap294,intervalGap300,intervalGap306,intervalGap312,intervalGap318,intervalGap324,intervalGap330,intervalGap336,intervalGap342,intervalGap348,intervalGap354,intervalGap360,intervalGap366]

end EricksonInterior

namespace EricksonInterior

def intervalGap372 : CheckedIntervals :=
  ⟨372, decodeIntervals 1865 747 [
    305312,321696,342176,358560,379040,403616,428192,456864,481440,506016,538784,567456,604320,641184,678048,723104], by decide +kernel⟩

def intervalGap378 : CheckedIntervals :=
  ⟨378, decodeIntervals 1516 759 [
    309408,329888,346272,366752,391328,415904,440480,469152,493728,526496,555168,592032], by decide +kernel⟩

def intervalGap384 : CheckedIntervals :=
  ⟨384, decodeIntervals 1925 771 [
    309408,329888,346272,366752,391328,415904,440480,469152,493728,526496,555168,592032,628896,665760,702624,747680], by decide +kernel⟩

def intervalGap390 : CheckedIntervals :=
  ⟨390, decodeIntervals 1564 783 [
    145760,231648,243940,162144,260320,272608,284896,293088,305376,309472,321760,334048,346336,354528,370912,383200,395488,407776,
    415968,432352,452832], by decide +kernel⟩

def intervalGap396 : CheckedIntervals :=
  ⟨396, decodeIntervals 1985 795 [
    321696,342176,358560,379040,403616,428192,456864,481440,506016,538784,567456,604320,641184,678048,723104,764064], by decide +kernel⟩

def intervalGap402 : CheckedIntervals :=
  ⟨402, decodeIntervals 1612 807 [
    329888,346272,366752,391328,415904,440480,469152,493728,526496,555168,592032,628896], by decide +kernel⟩

def intervalGap408 : CheckedIntervals :=
  ⟨408, decodeIntervals 2045 819 [
    333984,354464,370848,395424,420000,444576,469152,493728,526496,555168,592032,628896,665760,702624,747680,796832], by decide +kernel⟩

def intervalGap414 : CheckedIntervals :=
  ⟨414, decodeIntervals 1660 831 [
    333984,354464,370848,395424,420000,444576,469152,493728,526496,555168,592032,628896,665760], by decide +kernel⟩

def intervalGap420 : CheckedIntervals :=
  ⟨420, decodeIntervals 3368 843 [
    60320,76512,162150,64420,170340,145824,84704,149920,182630,109152,162210,125472,199018,170400,207204,211296,125536,219488,
    223584,150054,199072,137824,207282,211360,121568,150122,260448,223648,268640,231840,280928,285024,293216,146156,260512,182880,
    207392,321888,280994,219680,342368,346464,354656,211552,371040,321952,383328,334240,403808,199392,354720,428384,371104,260704,
    457056,469344,477536,489824,493920,506208,518496,526688,538976,555360,567648,493984,506272,612704], by decide +kernel⟩

def intervalGap426 : CheckedIntervals :=
  ⟨426, decodeIntervals 1708 855 [
    346272,366752,391328,415904,440480,469152,493728,526496,555168,592032,628896,665760], by decide +kernel⟩

def intervalGap432 : CheckedIntervals :=
  ⟨432, decodeIntervals 2165 867 [
    354464,370848,395424,420000,444576,469152,493728,526496,555168,592032,628896,665760,702624,747680,796832,850080], by decide +kernel⟩

def intervalGap438 : CheckedIntervals :=
  ⟨438, decodeIntervals 1756 879 [
    358560,379040,403616,428192,456864,481440,506016,538784,567456,604320,641184,678048], by decide +kernel⟩

def intervalGap444 : CheckedIntervals :=
  ⟨444, decodeIntervals 2225 891 [
    358560,379040,403616,428192,456864,481440,506016,538784,567456,604320,641184,678048,723104,764064,813216,862368], by decide +kernel⟩

def intervalGap450 : CheckedIntervals :=
  ⟨450, decodeIntervals 1804 903 [
    260320,272608,284896,293088,305376,309472,321760,334048,346336,354528,370912,383200,395488,407776,415968,432352,452832,469216,
    489696,506080], by decide +kernel⟩

def intervalGap456 : CheckedIntervals :=
  ⟨456, decodeIntervals 2285 915 [
    370848,395424,420000,444576,469152,493728,526496,555168,592032,628896,665760,702624,747680,796832,850080,899232], by decide +kernel⟩

def intervalGap462 : CheckedIntervals :=
  ⟨462, decodeIntervals 1852 927 [
    379040,403616,428192,456864,481440,506016,538784,567456,604320,641184,678048,723104], by decide +kernel⟩

def intervalGap468 : CheckedIntervals :=
  ⟨468, decodeIntervals 2345 939 [
    383136,407712,432288,456864,481440,506016,538784,567456,604320,641184,678048,723104,764064,813216,862368,919712], by decide +kernel⟩

def intervalGap474 : CheckedIntervals :=
  ⟨474, decodeIntervals 1900 951 [
    383136,407712,432288,456864,481440,506016,538784,567456,604320,641184,678048,723104,764064], by decide +kernel⟩

def intervalGap480 : CheckedIntervals :=
  ⟨480, decodeIntervals 3367 963 [
    280800,293088,305376,309472,321760,334048,346336,354528,370912,383200,395488,407776,415968,432352,452832,469216,489696,506080,
    526560,551136,575712,600288,628960,653536,678112,702688,735456,764128,796896,833760,862432,899296,936160,968928], by decide +kernel⟩

def intervalGap486 : CheckedIntervals :=
  ⟨486, decodeIntervals 1948 975 [
    395424,420000,444576,469152,493728,526496,555168,592032,628896,665760,702624,747680,796832], by decide +kernel⟩

def intervalGap492 : CheckedIntervals :=
  ⟨492, decodeIntervals 2465 987 [
    403616,428192,456864,481440,506016,538784,567456,604320,641184,678048,723104,764064,813216,862368,919712,981152], by decide +kernel⟩

def intervalGap498 : CheckedIntervals :=
  ⟨498, decodeIntervals 1996 999 [
    407712,432288,456864,481440,506016,538784,567456,604320,641184,678048,723104,764064,813216], by decide +kernel⟩

def intervalGap504 : CheckedIntervals :=
  ⟨504, decodeIntervals 2525 1011 [
    407712,432288,456864,481440,506016,538784,567456,604320,641184,678048,723104,764064,813216,862368,919712,981152], by decide +kernel⟩

def intervalGap510 : CheckedIntervals :=
  ⟨510, decodeIntervals 2044 1023 [
    293088,305376,309472,321760,334048,346336,354528,370912,383200,395488,407776,415968,432352,452832,469216,489696,506080,526560,
    551136,575712], by decide +kernel⟩

def intervalGap516 : CheckedIntervals :=
  ⟨516, decodeIntervals 2585 1035 [
    420000,444576,469152,493728,526496,555168,592032,628896,665760,702624,747680,796832,850080,899232,956576,1018016], by decide +kernel⟩

def intervalGap522 : CheckedIntervals :=
  ⟨522, decodeIntervals 2092 1047 [
    428192,456864,481440,506016,538784,567456,604320,641184,678048,723104,764064,813216], by decide +kernel⟩

def intervalGap528 : CheckedIntervals :=
  ⟨528, decodeIntervals 2645 1059 [
    432288,456864,481440,506016,538784,567456,604320,641184,678048,723104,764064,813216,862368,919712,981152,1046688], by decide +kernel⟩

def intervalGap534 : CheckedIntervals :=
  ⟨534, decodeIntervals 2140 1071 [
    432288,456864,481440,506016,538784,567456,604320,641184,678048,723104,764064,813216,862368], by decide +kernel⟩

def intervalGap540 : CheckedIntervals :=
  ⟨540, decodeIntervals 3787 1083 [
    309472,321760,334048,346336,354528,370912,383200,395488,407776,415968,432352,452832,469216,489696,506080,526560,551136,575712,
    600288,628960,653536,678112,702688,735456,764128,796896,833760,862432,899296,936160,968928,1009888,1046752,1091808], by decide +kernel⟩

def intervalGap546 : CheckedIntervals :=
  ⟨546, decodeIntervals 2188 1095 [
    444576,469152,493728,526496,555168,592032,628896,665760,702624,747680,796832,850080], by decide +kernel⟩

def intervalGap552 : CheckedIntervals :=
  ⟨552, decodeIntervals 2765 1107 [
    452768,481440,506016,538784,567456,604320,641184,678048,723104,764064,813216,862368,919712,981152,1046688,1116320], by decide +kernel⟩

def intervalGap558 : CheckedIntervals :=
  ⟨558, decodeIntervals 2236 1119 [
    456864,481440,506016,538784,567456,604320,641184,678048,723104,764064,813216,862368], by decide +kernel⟩

def intervalChunk03 : List CheckedIntervals :=
  [intervalGap372,intervalGap378,intervalGap384,intervalGap390,intervalGap396,intervalGap402,intervalGap408,intervalGap414,intervalGap420,intervalGap426,intervalGap432,intervalGap438,intervalGap444,intervalGap450,intervalGap456,intervalGap462,intervalGap468,intervalGap474,intervalGap480,intervalGap486,intervalGap492,intervalGap498,intervalGap504,intervalGap510,intervalGap516,intervalGap522,intervalGap528,intervalGap534,intervalGap540,intervalGap546,intervalGap552,intervalGap558]

end EricksonInterior

namespace EricksonInterior

def intervalGap564 : CheckedIntervals :=
  ⟨564, decodeIntervals 2825 1131 [
    456864,481440,506016,538784,567456,604320,641184,678048,723104,764064,813216,862368,919712,981152,1046688,1116320], by decide +kernel⟩

def intervalGap570 : CheckedIntervals :=
  ⟨570, decodeIntervals 2284 1143 [
    334048,346336,354528,370912,383200,395488,407776,415968,432352,452832,469216,489696,506080,526560,551136,575712,600288,628960,
    653536], by decide +kernel⟩

def intervalGap576 : CheckedIntervals :=
  ⟨576, decodeIntervals 2885 1155 [
    469152,493728,526496,555168,592032,628896,665760,702624,747680,796832,850080,899232,956576,1018016,1083552,1153184], by decide +kernel⟩

def intervalGap582 : CheckedIntervals :=
  ⟨582, decodeIntervals 2332 1167 [
    477344,506016,538784,567456,604320,641184,678048,723104,764064,813216,862368,919712], by decide +kernel⟩

def intervalGap588 : CheckedIntervals :=
  ⟨588, decodeIntervals 2945 1179 [
    481440,506016,538784,567456,604320,641184,678048,723104,764064,813216,862368,919712,981152,1046688,1116320,1190048], by decide +kernel⟩

def intervalGap594 : CheckedIntervals :=
  ⟨594, decodeIntervals 2380 1191 [
    481440,506016,538784,567456,604320,641184,678048,723104,764064,813216,862368,919712], by decide +kernel⟩

def intervalGap600 : CheckedIntervals :=
  ⟨600, decodeIntervals 4207 1203 [
    346336,354528,370912,383200,395488,407776,415968,432352,452832,469216,489696,506080,526560,551136,575712,600288,628960,653536,
    678112,702688,735456,764128,796896,833760,862432,899296,936160,968928,1009888,1046752,1091808,1140960,1194208], by decide +kernel⟩

def intervalGap606 : CheckedIntervals :=
  ⟨606, decodeIntervals 2428 1215 [
    493728,526496,555168,592032,628896,665760,702624,747680,796832,850080,899232,956576], by decide +kernel⟩

def intervalGap612 : CheckedIntervals :=
  ⟨612, decodeIntervals 3065 1227 [
    501920,530592,563360,600224,637088,678048,723104,764064,813216,862368,919712,981152,1046688,1116320,1190048], by decide +kernel⟩

def intervalGap618 : CheckedIntervals :=
  ⟨618, decodeIntervals 2476 1239 [
    506016,538784,567456,604320,641184,678048,723104,764064,813216,862368,919712,981152], by decide +kernel⟩

def intervalGap624 : CheckedIntervals :=
  ⟨624, decodeIntervals 3125 1251 [
    506016,538784,567456,604320,641184,678048,723104,764064,813216,862368,919712,981152,1046688,1116320,1190048,1267872], by decide +kernel⟩

def intervalGap630 : CheckedIntervals :=
  ⟨630, decodeIntervals 2524 1263 [
    199072,137824,207282,211360,76960,150118,260448,223648,268640,231840,280928,285024,293216,305522,309600,268704,321888,211488,
    280992,219680,342368,346464,354656,211552,371040,321952,383328,334240,403808,268832,354720,428384,371104,260704,457056], by decide +kernel⟩

def intervalGap636 : CheckedIntervals :=
  ⟨636, decodeIntervals 3185 1275 [
    518304,551072,587936,624800,665760,702624,747680,796832,850080,899232,956576,1018016,1083552,1153184,1226912], by decide +kernel⟩

def intervalGap642 : CheckedIntervals :=
  ⟨642, decodeIntervals 2572 1287 [
    526496,555168,592032,628896,665760,702624,747680,796832,850080,899232,956576,1018016], by decide +kernel⟩

def intervalGap648 : CheckedIntervals :=
  ⟨648, decodeIntervals 3245 1299 [
    530592,563360,600224,637088,678048,723104,764064,813216,862368,919712,981152,1046688,1116320,1190048,1267872], by decide +kernel⟩

def intervalGap654 : CheckedIntervals :=
  ⟨654, decodeIntervals 2620 1311 [
    530592,563360,600224,637088,678048,723104,764064,813216,862368,919712,981152,1046688], by decide +kernel⟩

def intervalGap660 : CheckedIntervals :=
  ⟨660, decodeIntervals 4627 1323 [
    383200,395488,407776,415968,432352,452832,469216,489696,506080,526560,551136,575712,600288,628960,653536,678112,702688,735456,
    764128,796896,833760,862432,899296,936160,968928,1009888,1046752,1091808,1140960,1194208,1243360,1292512], by decide +kernel⟩

def intervalGap666 : CheckedIntervals :=
  ⟨666, decodeIntervals 2668 1335 [
    542880,575648,612512,653472,690336,735392,784544,833696,886944,944288,1005728,1071264], by decide +kernel⟩

def intervalGap672 : CheckedIntervals :=
  ⟨672, decodeIntervals 3365 1347 [
    551072,587936,624800,665760,702624,747680,796832,850080,899232,956576,1018016,1083552,1153184,1226912,1304736], by decide +kernel⟩

def intervalGap678 : CheckedIntervals :=
  ⟨678, decodeIntervals 2716 1359 [
    555168,592032,628896,665760,702624,747680,796832,850080,899232,956576,1018016,1083552], by decide +kernel⟩

def intervalGap684 : CheckedIntervals :=
  ⟨684, decodeIntervals 3425 1371 [
    555168,592032,628896,665760,702624,747680,796832,850080,899232,956576,1018016,1083552,1153184,1226912,1304736,1390752], by decide +kernel⟩

def intervalGap690 : CheckedIntervals :=
  ⟨690, decodeIntervals 2764 1383 [
    403680,415968,432352,452832,469216,489696,506080,526560,551136,575712,600288,628960,653536,678112,702688,735456,764128,796896], by decide +kernel⟩

def intervalGap696 : CheckedIntervals :=
  ⟨696, decodeIntervals 3485 1395 [
    567456,604320,641184,678048,723104,764064,813216,862368,919712,981152,1046688,1116320,1190048,1267872,1349792], by decide +kernel⟩

def intervalGap720 : CheckedIntervals :=
  ⟨720, decodeIntervals 5047 1443 [
    415968,432352,452832,469216,489696,506080,526560,551136,575712,600288,628960,653536,678112,702688,735456,764128,796896,833760,
    862432,899296,936160,968928,1009888,1046752,1091808,1140960,1194208,1243360,1292512,1353952,1415392], by decide +kernel⟩

def intervalGap750 : CheckedIntervals :=
  ⟨750, decodeIntervals 3004 1503 [
    432352,452832,469216,489696,506080,526560,551136,575712,600288,628960,653536,678112,702688,735456,764128,796896,833760,862432], by decide +kernel⟩

def intervalGap780 : CheckedIntervals :=
  ⟨780, decodeIntervals 5467 1563 [
    456928,477408,493792,514272,538848,555232,579808,600288,628960,653536,678112,702688,735456,764128,796896,833760,862432,899296,
    936160,968928,1009888,1046752,1091808,1140960,1194208,1243360,1292512,1353952,1415392,1476832,1538272], by decide +kernel⟩

def intervalGap810 : CheckedIntervals :=
  ⟨810, decodeIntervals 3244 1623 [
    469216,489696,506080,526560,551136,575712,600288,628960,653536,678112,702688,735456,764128,796896,833760,862432,899296,936160], by decide +kernel⟩

def intervalGap840 : CheckedIntervals :=
  ⟨840, decodeIntervals 7569 1683 [
    309600,268704,321888,125856,280992,285088,342368,346464,354656,211552,371040,321952,383328,334240,403808,268832,354720,428384,
    371104,170912,452960,465248,477536,489824,493920,506208,518496,526688,538976,555360,567648,493984,506272,612704,629088,641376,
    653664,661856,678240,698720,715104,735584,641440,776544,797024,813408,837984,862560,887136,772512,936288,956768,985440,1010016,
    1030496,1059168,1083744,944544,1141088,1169760,1202528,1231200,1268064,1292640,1329504,1366368,1399136], by decide +kernel⟩

def intervalGap870 : CheckedIntervals :=
  ⟨870, decodeIntervals 3484 1743 [
    506080,526560,551136,575712,600288,628960,653536,678112,702688,735456,764128,796896,833760,862432,899296,936160,968928,1009888], by decide +kernel⟩

def intervalGap900 : CheckedIntervals :=
  ⟨900, decodeIntervals 6307 1803 [
    526560,551136,575712,600288,628960,653536,678112,702688,735456,764128,796896,833760,862432,899296,936160,968928,1009888,1046752,
    1091808,1140960,1194208,1243360,1292512,1353952,1415392,1476832,1538272,1599712,1673440,1747168,1829088], by decide +kernel⟩

def intervalGap930 : CheckedIntervals :=
  ⟨930, decodeIntervals 3724 1863 [
    538848,555232,579808,600288,628960,653536,678112,702688,735456,764128,796896,833760,862432,899296,936160,968928,1009888,1046752], by decide +kernel⟩

def intervalGap960 : CheckedIntervals :=
  ⟨960, decodeIntervals 6727 1923 [
    555232,579808,600288,628960,653536,678112,702688,735456,764128,796896,833760,862432,899296,936160,968928,1009888,1046752,1091808,
    1140960,1194208,1243360,1292512,1353952,1415392,1476832,1538272,1599712,1673440,1747168,1829088,1906912], by decide +kernel⟩

def intervalChunk04 : List CheckedIntervals :=
  [intervalGap564,intervalGap570,intervalGap576,intervalGap582,intervalGap588,intervalGap594,intervalGap600,intervalGap606,intervalGap612,intervalGap618,intervalGap624,intervalGap630,intervalGap636,intervalGap642,intervalGap648,intervalGap654,intervalGap660,intervalGap666,intervalGap672,intervalGap678,intervalGap684,intervalGap690,intervalGap696,intervalGap720,intervalGap750,intervalGap780,intervalGap810,intervalGap840,intervalGap870,intervalGap900,intervalGap930,intervalGap960]

end EricksonInterior

namespace EricksonInterior

def intervalGap990 : CheckedIntervals :=
  ⟨990, decodeIntervals 3964 1983 [
    579808,600288,628960,653536,678112,702688,735456,764128,796896,833760,862432,899296,936160,968928,1009888,1046752,1091808,1140960], by decide +kernel⟩

def intervalGap1020 : CheckedIntervals :=
  ⟨1020, decodeIntervals 7147 2043 [
    592096,616672,641248,661728,690400,723168,751840,784608,821472,858336,899296,936160,968928,1009888,1046752,1091808,1140960,1194208,
    1243360,1292512,1353952,1415392,1476832,1538272,1599712,1673440,1747168,1829088,1906912,1992928,2087136], by decide +kernel⟩

def intervalGap1050 : CheckedIntervals :=
  ⟨1050, decodeIntervals 4204 2103 [
    391520,260640,407904,199392,150496,109920,428386,371104,260704,457056,469344,407968,493920,506208,518496,526688,538976,555360,
    567648,493984,506272,612704,629088,641376,653664,567712,678240,698720,715104,735584,641440,776544], by decide +kernel⟩

def intervalGap1080 : CheckedIntervals :=
  ⟨1080, decodeIntervals 7567 2163 [
    628960,653536,678112,702688,735456,764128,796896,833760,862432,899296,936160,968928,1009888,1046752,1091808,1140960,1194208,1243360,
    1292512,1353952,1415392,1476832,1538272,1599712,1673440,1747168,1829088,1906912,1992928,2087136,2185440], by decide +kernel⟩

def intervalGap1110 : CheckedIntervals :=
  ⟨1110, decodeIntervals 4444 2223 [
    649440,678112,702688,735456,764128,796896,833760,862432,899296,936160,968928,1009888,1046752,1091808,1140960,1194208,1243360], by decide +kernel⟩

def intervalGap1140 : CheckedIntervals :=
  ⟨1140, decodeIntervals 7987 2283 [
    661728,690400,723168,751840,784608,821472,858336,899296,936160,968928,1009888,1046752,1091808,1140960,1194208,1243360,1292512,1353952,
    1415392,1476832,1538272,1599712,1673440,1747168,1829088,1906912,1992928,2087136,2185440,2287840], by decide +kernel⟩

def intervalGap1170 : CheckedIntervals :=
  ⟨1170, decodeIntervals 4684 2343 [
    678112,702688,735456,764128,796896,833760,862432,899296,936160,968928,1009888,1046752,1091808,1140960,1194208,1243360,1292512,1353952], by decide +kernel⟩

def intervalGap1200 : CheckedIntervals :=
  ⟨1200, decodeIntervals 8407 2403 [
    702688,735456,764128,796896,833760,862432,899296,936160,968928,1009888,1046752,1091808,1140960,1194208,1243360,1292512,1353952,1415392,
    1476832,1538272,1599712,1673440,1747168,1829088,1906912,1992928,2087136,2185440,2287840,2394336], by decide +kernel⟩

def intervalGap1230 : CheckedIntervals :=
  ⟨1230, decodeIntervals 4924 2463 [
    714976,739552,772320,800992,837856,874720,907488,948448,985312,1030368,1079520,1128672,1181920,1231072,1288416,1349856,1411296], by decide +kernel⟩

def intervalGap1260 : CheckedIntervals :=
  ⟨1260, decodeIntervals 10088 2523 [
    469344,407968,493920,506208,518496,526688,538976,555360,567648,493984,506272,612704,629088,641376,653664,567712,580000,698720,
    715104,735584,641440,776544,797024,813408,837984,862560,887136,907616,924000,948576,825760,997728,1022304,887200,1071456,1091936,
    1120608,1153376,1182048,1214816,1251680,1288544,1325408,1153440,1182112,1427808,1243552,1501536,1538400,1583456,1624416,1673568,1722720,1767776,
    1816928,1870176], by decide +kernel⟩

def intervalGap1290 : CheckedIntervals :=
  ⟨1290, decodeIntervals 5164 2583 [
    751840,784608,821472,858336,899296,936160,968928,1009888,1046752,1091808,1140960,1194208,1243360,1292512,1353952,1415392,1476832], by decide +kernel⟩

def intervalGap1320 : CheckedIntervals :=
  ⟨1320, decodeIntervals 9247 2643 [
    772320,800992,837856,874720,907488,948448,985312,1030368,1079520,1128672,1181920,1231072,1288416,1349856,1411296,1476832,1538272,1599712,
    1673440,1747168,1829088,1906912,1992928,2087136,2185440,2287840,2394336,2504928,2619616], by decide +kernel⟩

def intervalGap1350 : CheckedIntervals :=
  ⟨1350, decodeIntervals 5404 2703 [
    784608,821472,858336,899296,936160,968928,1009888,1046752,1091808,1140960,1194208,1243360,1292512,1353952,1415392,1476832,1538272], by decide +kernel⟩

def intervalGap1380 : CheckedIntervals :=
  ⟨1380, decodeIntervals 9667 2763 [
    800992,837856,874720,907488,948448,985312,1030368,1079520,1128672,1181920,1231072,1288416,1349856,1411296,1476832,1538272,1599712,1673440,
    1747168,1829088,1906912,1992928,2087136,2185440,2287840,2394336,2504928,2619616,2742496], by decide +kernel⟩

def intervalGap1410 : CheckedIntervals :=
  ⟨1410, decodeIntervals 5644 2823 [
    825568,862432,899296,936160,968928,1009888,1046752,1091808,1140960,1194208,1243360,1292512,1353952,1415392,1476832,1538272,1599712], by decide +kernel⟩

def intervalGap1440 : CheckedIntervals :=
  ⟨1440, decodeIntervals 10087 2883 [
    837856,874720,907488,948448,985312,1030368,1079520,1128672,1181920,1231072,1288416,1349856,1411296,1476832,1538272,1599712,1673440,1747168,
    1829088,1906912,1992928,2087136,2185440,2287840,2394336,2504928,2619616,2742496,2865376], by decide +kernel⟩

def intervalGap1470 : CheckedIntervals :=
  ⟨1470, decodeIntervals 5884 2943 [
    354848,555360,567648,493984,506272,612704,629088,641376,653664,567712,580000,698720,715104,735584,641440,776544,797024,813408,
    837984,862560,887136,772512,936288,956768,985440,1010016,1030496,1059168,1083744], by decide +kernel⟩

def intervalGap1500 : CheckedIntervals :=
  ⟨1500, decodeIntervals 10507 3003 [
    874720,907488,948448,985312,1030368,1079520,1128672,1181920,1231072,1288416,1349856,1411296,1476832,1538272,1599712,1673440,1747168,1829088,
    1906912,1992928,2087136,2185440,2287840,2394336,2504928,2619616,2742496,2865376,2996448], by decide +kernel⟩

def intervalGap1530 : CheckedIntervals :=
  ⟨1530, decodeIntervals 6124 3063 [
    895200,936160,968928,1009888,1046752,1091808,1140960,1194208,1243360,1292512,1353952,1415392,1476832,1538272,1599712,1673440,1747168], by decide +kernel⟩

def intervalGap1560 : CheckedIntervals :=
  ⟨1560, decodeIntervals 10927 3123 [
    907488,948448,985312,1030368,1079520,1128672,1181920,1231072,1288416,1349856,1411296,1476832,1538272,1599712,1673440,1747168,1829088,1906912,
    1992928,2087136,2185440,2287840,2394336,2504928,2619616,2742496,2865376,2996448,3135712], by decide +kernel⟩

def intervalGap1590 : CheckedIntervals :=
  ⟨1590, decodeIntervals 6364 3183 [
    923872,960736,1005792,1046752,1091808,1140960,1194208,1243360,1292512,1353952,1415392,1476832,1538272,1599712,1673440,1747168,1829088], by decide +kernel⟩

def intervalGap1620 : CheckedIntervals :=
  ⟨1620, decodeIntervals 11347 3243 [
    948448,985312,1030368,1079520,1128672,1181920,1231072,1288416,1349856,1411296,1476832,1538272,1599712,1673440,1747168,1829088,1906912,1992928,
    2087136,2185440,2287840,2394336,2504928,2619616,2742496,2865376,2996448,3135712,3283168], by decide +kernel⟩

def intervalGap1650 : CheckedIntervals :=
  ⟨1650, decodeIntervals 6604 3303 [
    960736,1005792,1046752,1091808,1140960,1194208,1243360,1292512,1353952,1415392,1476832,1538272,1599712,1673440,1747168,1829088,1906912], by decide +kernel⟩

def intervalGap1680 : CheckedIntervals :=
  ⟨1680, decodeIntervals 15129 3363 [
    404000,629088,641376,653664,567712,580000,698720,715104,735584,641440,776544,797024,813408,837984,862560,887136,772512,936288,
    956768,985440,1010016,1030496,1059168,1083744,944544,1141088,1169760,1202528,1231200,1268064,1292640,1329504,1366368,1399136,1440096,1472864,
    1513824,1558880,1599840,1644896,1694048,1743200,1784160,1829216,1882464,1931616,1988960,2042208,2103648,2152800,2214240,2275680,2333024,2398560,
    2460000,2533728,2607456,2677088,2750816], by decide +kernel⟩

def intervalGap1710 : CheckedIntervals :=
  ⟨1710, decodeIntervals 6844 3423 [
    997600,1042656,1091808,1140960,1194208,1243360,1292512,1353952,1415392,1476832,1538272,1599712,1673440,1747168,1829088,1906912,1992928], by decide +kernel⟩

def intervalGap1740 : CheckedIntervals :=
  ⟨1740, decodeIntervals 12187 3483 [
    1018080,1059040,1108192,1153248,1206496,1263840,1317088,1378528,1439968,1501408,1571040,1644768,1722592,1804512,1890528,1980640,2074848,2173152,
    2275552,2382048,2492640,2607328,2730208,2853088,2988256,3119328,3258592,3406048], by decide +kernel⟩

def intervalGap1770 : CheckedIntervals :=
  ⟨1770, decodeIntervals 7084 3543 [
    1030368,1079520,1128672,1181920,1231072,1288416,1349856,1411296,1476832,1538272,1599712,1673440,1747168,1829088,1906912,1992928], by decide +kernel⟩

def intervalGap1800 : CheckedIntervals :=
  ⟨1800, decodeIntervals 12607 3603 [
    1046752,1091808,1140960,1194208,1243360,1292512,1353952,1415392,1476832,1538272,1599712,1673440,1747168,1829088,1906912,1992928,2087136,2185440,
    2287840,2394336,2504928,2619616,2742496,2865376,2996448,3135712,3283168,3438816,3602656], by decide +kernel⟩

def intervalGap1830 : CheckedIntervals :=
  ⟨1830, decodeIntervals 7324 3663 [
    1071328,1120480,1169632,1214688,1267936,1325280,1386720,1452256,1513696,1583328,1657056,1734880,1816800,1902816,1992928,2087136], by decide +kernel⟩

def intervalGap1860 : CheckedIntervals :=
  ⟨1860, decodeIntervals 13027 3723 [
    1083616,1132768,1181920,1231072,1288416,1349856,1411296,1476832,1538272,1599712,1673440,1747168,1829088,1906912,1992928,2087136,2185440,2287840,
    2394336,2504928,2619616,2742496,2865376,2996448,3135712,3283168,3438816,3602656,3770592], by decide +kernel⟩

def intervalGap1890 : CheckedIntervals :=
  ⟨1890, decodeIntervals 7564 3783 [
    698720,715104,735584,641440,776544,797024,813408,837984,862560,887136,772512,936288,956768,985440,1010016,1030496,1059168,1083744,
    1108320,1141088,1169760,1202528,1231200,1268064,1292640,1329504,1366368,1399136], by decide +kernel⟩

def intervalGap1920 : CheckedIntervals :=
  ⟨1920, decodeIntervals 13447 3843 [
    1120480,1169632,1214688,1267936,1325280,1386720,1452256,1513696,1583328,1657056,1734880,1816800,1902816,1992928,2087136,2185440,2287840,2394336,
    2504928,2619616,2742496,2865376,2996448,3135712,3283168,3438816,3602656,3770592], by decide +kernel⟩

def intervalChunk05 : List CheckedIntervals :=
  [intervalGap990,intervalGap1020,intervalGap1050,intervalGap1080,intervalGap1110,intervalGap1140,intervalGap1170,intervalGap1200,intervalGap1230,intervalGap1260,intervalGap1290,intervalGap1320,intervalGap1350,intervalGap1380,intervalGap1410,intervalGap1440,intervalGap1470,intervalGap1500,intervalGap1530,intervalGap1560,intervalGap1590,intervalGap1620,intervalGap1650,intervalGap1680,intervalGap1710,intervalGap1740,intervalGap1770,intervalGap1800,intervalGap1830,intervalGap1860,intervalGap1890,intervalGap1920]

end EricksonInterior

namespace EricksonInterior

def intervalGap1950 : CheckedIntervals :=
  ⟨1950, decodeIntervals 7804 3903 [
    1140960,1194208,1243360,1292512,1353952,1415392,1476832,1538272,1599712,1673440,1747168,1829088,1906912,1992928,2087136,2185440], by decide +kernel⟩

def intervalGap1980 : CheckedIntervals :=
  ⟨1980, decodeIntervals 13867 3963 [
    1153248,1206496,1263840,1317088,1378528,1439968,1501408,1571040,1644768,1722592,1804512,1890528,1980640,2074848,2173152,2275552,2382048,2492640,
    2607328,2730208,2853088,2988256,3119328,3258592,3406048,3565792,3733728,3909856], by decide +kernel⟩

def intervalGap2010 : CheckedIntervals :=
  ⟨2010, decodeIntervals 8044 4023 [
    1169632,1214688,1267936,1325280,1386720,1452256,1513696,1583328,1657056,1734880,1816800,1902816,1992928,2087136,2185440,2287840], by decide +kernel⟩

def intervalGap2040 : CheckedIntervals :=
  ⟨2040, decodeIntervals 14287 4083 [
    1194208,1243360,1292512,1353952,1415392,1476832,1538272,1599712,1673440,1747168,1829088,1906912,1992928,2087136,2185440,2287840,2394336,2504928,
    2619616,2742496,2865376,2996448,3135712,3283168,3438816,3602656,3770592,3946720,4131040], by decide +kernel⟩

def intervalGap2070 : CheckedIntervals :=
  ⟨2070, decodeIntervals 8284 4143 [
    1206496,1263840,1317088,1378528,1439968,1501408,1571040,1644768,1722592,1804512,1890528,1980640,2074848,2173152,2275552,2382048], by decide +kernel⟩

def intervalGap2100 : CheckedIntervals :=
  ⟨2100, decodeIntervals 16808 4203 [
    661920,801120,821600,715168,862560,887136,772512,936288,956768,985440,1010016,1030496,1059168,1083744,944544,1141088,1169760,1202528,
    1231200,1268064,1292640,1329504,1366368,1399136,1440096,1472864,1513824,1558880,1599840,1644896,1694048,1743200,1784160,1829216,1882464,1931616,
    1988960,2042208,2103648,2152800,2214240,2275680,2333024,2398560,2460000,2533728,2607456,2677088,2750816,2828640,2902368,2988384,3074400], by decide +kernel⟩

def intervalGap2130 : CheckedIntervals :=
  ⟨2130, decodeIntervals 8524 4263 [
    1243360,1292512,1353952,1415392,1476832,1538272,1599712,1673440,1747168,1829088,1906912,1992928,2087136,2185440,2287840,2394336], by decide +kernel⟩

def intervalGap2160 : CheckedIntervals :=
  ⟨2160, decodeIntervals 15127 4323 [
    1263840,1317088,1378528,1439968,1501408,1571040,1644768,1722592,1804512,1890528,1980640,2074848,2173152,2275552,2382048,2492640,2607328,2730208,
    2853088,2988256,3119328,3258592,3406048,3565792,3733728,3909856,4094176,4286688], by decide +kernel⟩

def intervalGap2190 : CheckedIntervals :=
  ⟨2190, decodeIntervals 8764 4383 [
    1276128,1329376,1390816,1452256,1513696,1583328,1657056,1734880,1816800,1902816,1992928,2087136,2185440,2287840,2394336,2504928], by decide +kernel⟩

def intervalGap2220 : CheckedIntervals :=
  ⟨2220, decodeIntervals 15547 4443 [
    1292512,1353952,1415392,1476832,1538272,1599712,1673440,1747168,1829088,1906912,1992928,2087136,2185440,2287840,2394336,2504928,2619616,2742496,
    2865376,2996448,3135712,3283168,3438816,3602656,3770592,3946720,4131040,4327648,4532448], by decide +kernel⟩

def intervalGap2250 : CheckedIntervals :=
  ⟨2250, decodeIntervals 9004 4503 [
    1317088,1378528,1439968,1501408,1571040,1644768,1722592,1804512,1890528,1980640,2074848,2173152,2275552,2382048,2492640,2607328], by decide +kernel⟩

def intervalGap2280 : CheckedIntervals :=
  ⟨2280, decodeIntervals 15967 4563 [
    1329376,1390816,1452256,1513696,1583328,1657056,1734880,1816800,1902816,1992928,2087136,2185440,2287840,2394336,2504928,2619616,2742496,2865376,
    2996448,3135712,3283168,3438816,3602656,3770592,3946720,4131040,4327648,4532448], by decide +kernel⟩

def intervalGap2310 : CheckedIntervals :=
  ⟨2310, decodeIntervals 9244 4623 [
    723360,739744,580128,772512,784800,801184,821664,838048,858528,600672,887200,907680,711200,944544,739872,985504,1010080,1030560,
    723552,1071520,1092000,1108384,1128864,1153440,1182112,1206688,1231264,1255840,981536,997920,1325472,1354144,1386912,1415584,1108512], by decide +kernel⟩

def intervalGap2340 : CheckedIntervals :=
  ⟨2340, decodeIntervals 16387 4683 [
    1366240,1427680,1489120,1558752,1632480,1706208,1784032,1865952,1951968,2042080,2136288,2234592,2336992,2443488,2558176,2676960,2803936,2935008,
    3074272,3217632,3365088,3524832,3688672,3856608,4032736,4217056,4409568,4610272], by decide +kernel⟩

def intervalGap2370 : CheckedIntervals :=
  ⟨2370, decodeIntervals 9484 4743 [
    1386720,1452256,1513696,1583328,1657056,1734880,1816800,1902816,1992928,2087136,2185440,2287840,2394336,2504928,2619616,2742496], by decide +kernel⟩

def intervalGap2400 : CheckedIntervals :=
  ⟨2400, decodeIntervals 16807 4803 [
    1399008,1460448,1521888,1583328,1657056,1734880,1816800,1902816,1992928,2087136,2185440,2287840,2394336,2504928,2619616,2742496,2865376,2996448,
    3135712,3283168,3438816,3602656,3770592,3946720,4131040,4327648,4532448,4745440], by decide +kernel⟩

def intervalGap2430 : CheckedIntervals :=
  ⟨2430, decodeIntervals 9724 4863 [
    1415392,1476832,1538272,1599712,1673440,1747168,1829088,1906912,1992928,2087136,2185440,2287840,2394336,2504928,2619616,2742496], by decide +kernel⟩

def intervalGap2460 : CheckedIntervals :=
  ⟨2460, decodeIntervals 17227 4923 [
    1439968,1501408,1571040,1644768,1722592,1804512,1890528,1980640,2074848,2173152,2275552,2382048,2492640,2607328,2730208,2853088,2988256,3119328,
    3258592,3406048,3565792,3733728,3909856,4094176,4286688,4487392,4696288,4917472], by decide +kernel⟩

def intervalGap2490 : CheckedIntervals :=
  ⟨2490, decodeIntervals 9964 4983 [
    1452256,1513696,1583328,1657056,1734880,1816800,1902816,1992928,2087136,2185440,2287840,2394336,2504928,2619616,2742496,2865376], by decide +kernel⟩

def intervalGap2520 : CheckedIntervals :=
  ⟨2520, decodeIntervals 27731 5043 [
    936288,956768,985440,1010016,1030496,1059168,1083744,944544,1141088,1169760,1202528,1231200,1268064,1292640,1329504,1366368,1399136,1440096,
    1472864,1513824,1558880,1599840,1644896,1694048,1743200,1784160,1829216,1882464,1931616,1988960,2042208,2103648,2152800,2214240,2275680,2333024,
    2398560,2460000,2533728,2607456,2677088,2750816,2828640,2902368,2988384,3074400,3160416,3242336,3332448,3418464,3516768,3623264,3725664,3836256,
    3946848,4053344,4176224,4299104,4426080,4548960,4684128,4819296,4962656,5101920], by decide +kernel⟩

def intervalGap2730 : CheckedIntervals :=
  ⟨2730, decodeIntervals 10924 5463 [
    1010016,1030496,1059168,1083744,1108320,1141088,1169760,1202528,1231200,1268064,1292640,1329504,1366368,1399136,1440096,1472864,1513824,1558880,
    1599840,1644896,1694048,1743200,1784160,1829216,1882464,1931616,1988960], by decide +kernel⟩

def intervalGap2940 : CheckedIntervals :=
  ⟨2940, decodeIntervals 23528 5883 [
    1091936,1120608,1153376,1182048,1214816,1251680,1288544,1325408,1153440,1182112,1427808,1243552,1501536,1538400,1583456,1624416,1673568,1722720,
    1767776,1816928,1870176,1919328,1968480,2025824,2087264,2148704,2210144,2275680,2333024,2398560,2460000,2533728,2607456,2677088,2750816,2828640,
    2902368,2988384,3074400,3160416,3242336,3332448,3418464,3516768,3623264,3725664,3836256,3946848,4053344,4176224,4299104], by decide +kernel⟩

def intervalGap3150 : CheckedIntervals :=
  ⟨3150, decodeIntervals 12604 6303 [
    1169760,1202528,1231200,1268064,1292640,1329504,1366368,1399136,1440096,1472864,1513824,1558880,1599840,1644896,1694048,1743200,1784160,1829216,
    1882464,1931616,1988960,2042208,2103648,2152800,2214240,2275680,2333024], by decide +kernel⟩

def intervalGap3360 : CheckedIntervals :=
  ⟨3360, decodeIntervals 30249 6723 [
    1251680,1288544,1325408,1153440,1182112,1427808,1243552,1501536,1538400,1583456,1624416,1673568,1722720,1767776,1816928,1870176,1919328,1968480,
    2025824,2087264,2148704,2210144,2275680,2333024,2398560,2460000,2533728,2607456,2677088,2750816,2828640,2902368,2988384,3074400,3160416,3242336,
    3332448,3418464,3516768,3623264,3725664,3836256,3946848,4053344,4176224,4299104,4426080,4548960,4684128,4819296,4962656,5101920,5249376,5392736,
    5552480], by decide +kernel⟩

def intervalGap3570 : CheckedIntervals :=
  ⟨3570, decodeIntervals 14284 7143 [
    1329504,1366368,1399136,1440096,1472864,1513824,1558880,1599840,1644896,1694048,1743200,1784160,1829216,1882464,1931616,1988960,2042208,2103648,
    2152800,2214240,2275680,2333024,2398560,2460000,2533728,2607456], by decide +kernel⟩

def intervalGap3780 : CheckedIntervals :=
  ⟨3780, decodeIntervals 30248 7563 [
    1399136,1440096,1472864,1513824,1558880,1599840,1644896,1694048,1743200,1784160,1829216,1882464,1931616,1988960,2042208,2103648,2152800,2214240,
    2275680,2333024,2398560,2460000,2533728,2607456,2677088,2750816,2828640,2902368,2988384,3074400,3160416,3242336,3332448,3418464,3516768,3623264,
    3725664,3836256,3946848,4053344,4176224,4299104,4426080,4548960,4684128,4819296,4962656,5101920,5249376,5392736,5552480], by decide +kernel⟩

def intervalGap3990 : CheckedIntervals :=
  ⟨3990, decodeIntervals 15964 7983 [
    1255840,1522016,1325472,1599840,1644896,1694048,1743200,1784160,1829216,1882464,1931616,1988960,2042208,2103648,2152800,2214240,2275680,2333024,
    2398560,2460000,2533728,2607456,2677088,2750816,2828640,2902368], by decide +kernel⟩

def intervalGap4200 : CheckedIntervals :=
  ⟨4200, decodeIntervals 37809 8403 [
    1558880,1599840,1644896,1694048,1743200,1784160,1829216,1882464,1931616,1988960,2042208,2103648,2152800,2214240,2275680,2333024,2398560,2460000,
    2533728,2607456,2677088,2750816,2828640,2902368,2988384,3074400,3160416,3242336,3332448,3418464,3516768,3623264,3725664,3836256,3946848,4053344,
    4176224,4299104,4426080,4548960,4684128,4819296,4962656,5101920,5249376,5392736,5552480,5716320,5884256,6060384,6240608,6429024,6621536,6822240,
    7027040], by decide +kernel⟩

def intervalGap4410 : CheckedIntervals :=
  ⟨4410, decodeIntervals 17644 8823 [
    1636704,1685856,1722720,1767776,1816928,1870176,1919328,1968480,2025824,2087264,2148704,2210144,2275680,2333024,2398560,2460000,2533728,2607456,
    2677088,2750816,2828640,2902368,2988384,3074400,3160416,3242336], by decide +kernel⟩

def intervalGap4620 : CheckedIntervals :=
  ⟨4620, decodeIntervals 36968 9243 [
    1452448,1489312,1522080,1558944,1595808,1636768,1673632,1698208,1325600,1759648,1804704,1845664,1890720,1931680,1980832,2029984,2075040,2128288,
    2177440,2226592,2271648,2312608,2369952,2419104,2472352,2533792,2582944,2644384,2705824,2763168,2828704,2890144,2963872,3037600,3107232,3180960,
    3258784,3332512,3414432,3500448,3586464,3664288,3750304,3844512,3934624,4020640,4118944,4217248,4323744,4426144,4532640,4647328,4766112,4880800,
    4999584,5126560,5257632,5380512,5515680,5650848,5773728], by decide +kernel⟩

def intervalGap4830 : CheckedIntervals :=
  ⟨4830, decodeIntervals 19324 9663 [
    1796448,1845600,1890656,1943904,2001248,2054496,2115936,2177376,2238816,2300256,2369888,2435424,2505056,2578784,2656608,2730336,2812256,2890080,
    2976096,3058016,3148128,3242336,3332448,3418464,3516768], by decide +kernel⟩

def intervalGap5040 : CheckedIntervals :=
  ⟨5040, decodeIntervals 55451 10083 [
    1870176,1919328,1968480,2025824,2087264,2148704,2210144,2275680,2333024,2398560,2460000,2533728,2607456,2677088,2750816,2828640,2902368,2988384,
    3074400,3160416,3242336,3332448,3418464,3516768,3623264,3725664,3836256,3946848,4053344,4176224,4299104,4426080,4548960,4684128,4819296,4962656,
    5101920,5249376,5392736,5552480,5716320,5884256,6060384,6240608,6429024,6621536,6822240,7027040,7235936,7448928,7666016,7891296,8124768,8370528,
    8604000,8862048,9128288,9402720,9685344,9976160,10275168], by decide +kernel⟩

def intervalChunk06 : List CheckedIntervals :=
  [intervalGap1950,intervalGap1980,intervalGap2010,intervalGap2040,intervalGap2070,intervalGap2100,intervalGap2130,intervalGap2160,intervalGap2190,intervalGap2220,intervalGap2250,intervalGap2280,intervalGap2310,intervalGap2340,intervalGap2370,intervalGap2400,intervalGap2430,intervalGap2460,intervalGap2490,intervalGap2520,intervalGap2730,intervalGap2940,intervalGap3150,intervalGap3360,intervalGap3570,intervalGap3780,intervalGap3990,intervalGap4200,intervalGap4410,intervalGap4620,intervalGap4830,intervalGap5040]

end EricksonInterior

namespace EricksonInterior

def intervalGap5250 : CheckedIntervals :=
  ⟨5250, decodeIntervals 21004 10503 [
    1952096,2005344,2062688,2124128,2185568,2247008,2312544,2382176,2443616,2517344,2582880,2656608,2730336,2812256,2890080,2976096,3058016,3148128,
    3242336,3332448,3418464,3516768,3623264,3725664,3836256], by decide +kernel⟩

def intervalGap5460 : CheckedIntervals :=
  ⟨5460, decodeIntervals 43688 10923 [
    2029920,2091360,2152800,2214240,2275680,2333024,2398560,2460000,2533728,2607456,2677088,2750816,2828640,2902368,2988384,3074400,3160416,3242336,
    3332448,3418464,3516768,3623264,3725664,3836256,3946848,4053344,4176224,4299104,4426080,4548960,4684128,4819296,4962656,5101920,5249376,5392736,
    5552480,5716320,5884256,6060384,6240608,6429024,6621536,6822240,7027040,7235936,7448928,7666016,7891296,8124768], by decide +kernel⟩

def intervalGap5670 : CheckedIntervals :=
  ⟨5670, decodeIntervals 22684 11343 [
    2111840,2173280,2238816,2300256,2369888,2435424,2505056,2578784,2656608,2730336,2812256,2890080,2976096,3058016,3148128,3242336,3332448,3418464,
    3516768,3623264,3725664,3836256,3946848,4053344,4176224], by decide +kernel⟩

def intervalGap5880 : CheckedIntervals :=
  ⟨5880, decodeIntervals 52929 11763 [
    2189664,2247008,2312544,2382176,2443616,2517344,2582880,2656608,2730336,2812256,2890080,2976096,3058016,3148128,3242336,3332448,3418464,3516768,
    3623264,3725664,3836256,3946848,4053344,4176224,4299104,4426080,4548960,4684128,4819296,4962656,5101920,5249376,5392736,5552480,5716320,5884256,
    6060384,6240608,6429024,6621536,6822240,7027040,7235936,7448928,7666016,7891296,8124768,8370528,8604000,8862048,9128288,9402720,9685344], by decide +kernel⟩

def intervalGap6090 : CheckedIntervals :=
  ⟨6090, decodeIntervals 24364 12183 [
    2259296,2320736,2382176,2443616,2517344,2582880,2656608,2730336,2812256,2890080,2976096,3058016,3148128,3242336,3332448,3418464,3516768,3623264,
    3725664,3836256,3946848,4053344,4176224,4299104,4426080], by decide +kernel⟩

def intervalGap6300 : CheckedIntervals :=
  ⟨6300, decodeIntervals 50408 12603 [
    2333024,2398560,2460000,2533728,2607456,2677088,2750816,2828640,2902368,2988384,3074400,3160416,3242336,3332448,3418464,3516768,3623264,3725664,
    3836256,3946848,4053344,4176224,4299104,4426080,4548960,4684128,4819296,4962656,5101920,5249376,5392736,5552480,5716320,5884256,6060384,6240608,
    6429024,6621536,6822240,7027040,7235936,7448928,7666016,7891296,8124768,8370528,8604000,8862048,9128288], by decide +kernel⟩

def intervalGap6510 : CheckedIntervals :=
  ⟨6510, decodeIntervals 26044 13023 [
    2419040,2484576,2558304,2627936,2705760,2787680,2865504,2951520,3037536,3119456,3209568,3303776,3402080,3504480,3602784,3709280,3811680,3918176,
    4032864,4151648,4274528,4397408,4524384,4655456,4794720], by decide +kernel⟩

def intervalGap6720 : CheckedIntervals :=
  ⟨6720, decodeIntervals 60489 13443 [
    2496864,2558304,2627936,2705760,2787680,2865504,2951520,3037536,3119456,3209568,3303776,3402080,3504480,3602784,3709280,3811680,3918176,4032864,
    4151648,4274528,4397408,4524384,4655456,4794720,4938080,5085536,5237088,5392736,5552480,5716320,5884256,6060384,6240608,6429024,6621536,6822240,
    7027040,7235936,7448928,7666016,7891296,8124768,8370528,8604000,8862048,9128288,9402720,9685344,9976160,10275168,10582368,10901856,11229536], by decide +kernel⟩

def intervalGap6930 : CheckedIntervals :=
  ⟨6930, decodeIntervals 27724 13863 [
    2177440,2226592,2271648,2312608,2369952,2419104,2472352,2533792,2582944,2644384,2705824,2763168,2828704,2890144,2963872,3037600,3107232,3180960,
    3258784,3332512,3414432,3500448,3586464,3664288,3750304,3844512,3934624,4020640,4118944,4217248,4323744], by decide +kernel⟩

def intervalGap7140 : CheckedIntervals :=
  ⟨7140, decodeIntervals 57128 14283 [
    2656608,2730336,2812256,2890080,2976096,3058016,3148128,3242336,3332448,3418464,3516768,3623264,3725664,3836256,3946848,4053344,4176224,4299104,
    4426080,4548960,4684128,4819296,4962656,5101920,5249376,5392736,5552480,5716320,5884256,6060384,6240608,6429024,6621536,6822240,7027040,7235936,
    7448928,7666016,7891296,8124768,8370528,8604000,8862048,9128288,9402720,9685344,9976160,10275168,10582368], by decide +kernel⟩

def intervalGap7350 : CheckedIntervals :=
  ⟨7350, decodeIntervals 29404 14703 [
    2730336,2812256,2890080,2976096,3058016,3148128,3242336,3332448,3418464,3516768,3623264,3725664,3836256,3946848,4053344,4176224,4299104,4426080,
    4548960,4684128,4819296,4962656,5101920,5249376,5392736], by decide +kernel⟩

def intervalGap7560 : CheckedIntervals :=
  ⟨7560, decodeIntervals 83171 15123 [
    2812256,2890080,2976096,3058016,3148128,3242336,3332448,3418464,3516768,3623264,3725664,3836256,3946848,4053344,4176224,4299104,4426080,4548960,
    4684128,4819296,4962656,5101920,5249376,5392736,5552480,5716320,5884256,6060384,6240608,6429024,6621536,6822240,7027040,7235936,7448928,7666016,
    7891296,8124768,8370528,8604000,8862048,9128288,9402720,9685344,9976160,10275168,10582368,10901856,11229536,11565408,11905376,12265824,12634464,13011296,
    13396320,13801824,14219616,14649696,15092064], by decide +kernel⟩

def intervalGap7770 : CheckedIntervals :=
  ⟨7770, decodeIntervals 31084 15543 [
    2890080,2976096,3058016,3148128,3242336,3332448,3418464,3516768,3623264,3725664,3836256,3946848,4053344,4176224,4299104,4426080,4548960,4684128,
    4819296,4962656,5101920,5249376,5392736,5552480,5716320], by decide +kernel⟩

def intervalGap7980 : CheckedIntervals :=
  ⟨7980, decodeIntervals 63848 15963 [
    2972000,3058016,3148128,3242336,3332448,3418464,3516768,3623264,3725664,3836256,3946848,4053344,4176224,4299104,4426080,4548960,4684128,4819296,
    4962656,5101920,5249376,5392736,5552480,5716320,5884256,6060384,6240608,6429024,6621536,6822240,7027040,7235936,7448928,7666016,7891296,8124768,
    8370528,8604000,8862048,9128288,9402720,9685344,9976160,10275168,10582368,10901856,11229536,11565408], by decide +kernel⟩

def intervalGap8190 : CheckedIntervals :=
  ⟨8190, decodeIntervals 32764 16383 [
    3049824,3135840,3230048,3320160,3418464,3516768,3623264,3725664,3836256,3946848,4053344,4176224,4299104,4426080,4548960,4684128,4819296,4962656,
    5101920,5249376,5392736,5552480,5716320,5884256,6060384], by decide +kernel⟩

def intervalGap8400 : CheckedIntervals :=
  ⟨8400, decodeIntervals 75609 16803 [
    3119456,3209568,3303776,3402080,3504480,3602784,3709280,3811680,3918176,4032864,4151648,4274528,4397408,4524384,4655456,4794720,4938080,5085536,
    5237088,5392736,5552480,5716320,5884256,6060384,6240608,6429024,6621536,6822240,7027040,7235936,7448928,7666016,7891296,8124768,8370528,8604000,
    8862048,9128288,9402720,9685344,9976160,10275168,10582368,10901856,11229536,11565408,11905376,12265824,12634464,13011296,13396320,13801824], by decide +kernel⟩

def intervalGap8610 : CheckedIntervals :=
  ⟨8610, decodeIntervals 34444 17223 [
    3193184,3279200,3377504,3479904,3578208,3672416,3783008,3897696,4008288,4118880,4241760,4364640,4483424,4610400,4733280,4876640,5024096,5163360,
    5310816,5470560,5630304,5798240,5962080,6142304,6326624], by decide +kernel⟩

def intervalGap8820 : CheckedIntervals :=
  ⟨8820, decodeIntervals 70568 17643 [
    3279200,3377504,3479904,3578208,3672416,3783008,3897696,4008288,4118880,4241760,4364640,4483424,4610400,4733280,4876640,5024096,5163360,5310816,
    5470560,5630304,5798240,5962080,6142304,6326624,6515040,6711648,6908256,7113056,7313760,7534944,7743840,7973216,8210784,8456544,8710496,8972640,
    9242976,9521504,9808224,10103136,10406240,10717536,11037024,11364704,11708768,12044640,12409184,12781920], by decide +kernel⟩

def intervalGap9030 : CheckedIntervals :=
  ⟨9030, decodeIntervals 36124 18063 [
    3357024,3443040,3537248,3639648,3746144,3848544,3959136,4077920,4192608,4303200,4426080,4548960,4684128,4819296,4962656,5101920,5249376,5392736,
    5552480,5716320,5884256,6060384,6240608,6429024,6621536], by decide +kernel⟩

def intervalGap9240 : CheckedIntervals :=
  ⟨9240, decodeIntervals 83169 18483 [
    2902432,2976160,3049888,3119520,3193248,3271072,3352992,3439008,3525024,3611040,3701152,3795360,3873184,3967392,4053408,4155808,4262304,4364704,
    4471200,4585888,4696480,4815264,4938144,5052832,5163424,5286304,5421472,5556640,5687712,5822880,5962144,6109600,6252960,6412704,6576544,6744480,
    6908320,7080352,7252384,7436704,7621024,7805344,8001952,8206752,8395168,8604064,8821152,9030048,9255328,9488800,9730464,9976224,10226080,10484128,
    10750368,11020704,11303328,11590048,11880864,12179872,12474784,12794272], by decide +kernel⟩

def intervalGap11550 : CheckedIntervals :=
  ⟨11550, decodeIntervals 46204 23103 [
    3639712,3725728,3811744,3905952,3996064,4094368,4192672,4299168,4397472,4508064,4622752,4733344,4852128,4962720,5085600,5208480,5331360,5466528,
    5593504,5736864,5876128,6023584,6171040,6326688,6486432,6650272,6818208,6990240,7166368], by decide +kernel⟩

def intervalGap13860 : CheckedIntervals :=
  ⟨13860, decodeIntervals 110888 27723 [
    4364704,4471200,4585888,4696480,4815264,4938144,5052832,5163424,5286304,5421472,5556640,5687712,5822880,5962144,6109600,6252960,6412704,6576544,
    6744480,6908320,7080352,7252384,7436704,7621024,7805344,8001952,8206752,8395168,8604064,8821152,9030048,9255328,9488800,9730464,9976224,10226080,
    10484128,10750368,11020704,11303328,11590048,11880864,12179872,12474784,12794272,13121952,13457824,13801888,14154144,14514592,14883232,15264160,15653280,16050592,
    16452000,16869792,17299872], by decide +kernel⟩

def intervalGap16170 : CheckedIntervals :=
  ⟨16170, decodeIntervals 64684 32343 [
    5085600,5208480,5331360,5466528,5593504,5736864,5876128,6023584,6171040,6326688,6486432,6650272,6818208,6990240,7166368,7346592,7535008,7719328,
    7911840,8112544,8317344,8526240,8739232,8956320,9181600,9415072,9644448,9869728,10111392], by decide +kernel⟩

def intervalGap30030 : CheckedIntervals :=
  ⟨30030, decodeIntervals 120124 60063 [
    7236128,7371296,7510560,7653920,7789088,7940640,8096288,8247840,8395296,8555040,8710688,8870432,9030176,9202208,9378336,9550368,9730592,9919008,
    10111520,10299936,10492448,10693152,10902048,11098656,11307552,11524640,11749920,11979296,12212768,12450336,12692000,12937760,13187616,13441568,13703712,13969952,
    14240288], by decide +kernel⟩

def intervalChunk07 : List CheckedIntervals :=
  [intervalGap5250,intervalGap5460,intervalGap5670,intervalGap5880,intervalGap6090,intervalGap6300,intervalGap6510,intervalGap6720,intervalGap6930,intervalGap7140,intervalGap7350,intervalGap7560,intervalGap7770,intervalGap7980,intervalGap8190,intervalGap8400,intervalGap8610,intervalGap8820,intervalGap9030,intervalGap9240,intervalGap11550,intervalGap13860,intervalGap16170,intervalGap30030]

end EricksonInterior

namespace EricksonInterior

private def findIntervals (g : Nat) : List CheckedIntervals →
    { xs : List IntervalRow // (xs.all fun z => intervalValid g z.lo z.hi z.a z.b) = true }
  | [] => ⟨[], rfl⟩
  | r :: rest =>
    if eq : g = r.gap then ⟨r.entries, by rw [eq]; exact r.verified⟩ else findIntervals g rest

private def allIntervalChunks : List CheckedIntervals :=
  (intervalChunk00 ++ intervalChunk01 ++ intervalChunk02 ++ intervalChunk03 ++ intervalChunk04 ++ intervalChunk05 ++ intervalChunk06 ++ intervalChunk07)

def intervalsFor (g : Nat) : List IntervalRow := (findIntervals g allIntervalChunks).val

theorem listed_valid {g : Nat} {z : IntervalRow} (hz : z ∈ intervalsFor g) :
    intervalValid g z.lo z.hi z.a z.b = true :=
  List.all_eq_true.mp (findIntervals g allIntervalChunks).property z hz

end EricksonInterior

namespace EricksonInterior.Residual
open OMA.EricksonBoundary

inductive Entry where
  | marked : MarkedCase → Entry
  | hom : HomogeneousCase → Entry
  deriving Inhabited

def colors : Entry → Nat | .marked w => w.c | .hom w => w.c
def avoided : Entry → Nat | .marked w => w.m | .hom w => w.m

def good : Entry → Bool
  | .marked w => markedEntry w
  | .hom w => decide (w.a+w.b≤2*w.c) && homogeneousEntry w

def b0 : Array Entry := #[
  .marked ⟨12,8,3,3,1,1,true,true⟩,
  .hom ⟨13,9,2,3,0,0,2,2,2⟩,
  .marked ⟨14,10,2,4,2,3,false,false⟩,
  .marked ⟨15,11,2,5,0,4,false,false⟩,
  .hom ⟨15,9,1,4,0,0,2,2,2⟩,
  .marked ⟨16,10,3,3,3,3,false,false⟩,
  .marked ⟨17,11,3,4,0,4,false,false⟩,
  .marked ⟨18,12,3,4,1,4,false,false⟩,
  .marked ⟨19,13,3,4,2,4,false,false⟩,
  .marked ⟨20,14,3,5,0,4,false,false⟩,
  .marked ⟨21,15,3,5,0,5,false,false⟩,
  .marked ⟨22,16,3,5,1,5,true,false⟩,
  .marked ⟨23,17,4,5,0,2,false,false⟩,
  .marked ⟨24,18,4,5,0,3,false,false⟩,
  .marked ⟨25,19,4,5,0,4,false,false⟩,
  .marked ⟨28,22,3,7,0,6,false,false⟩]

def b1 : Array Entry := #[
  .hom ⟨19,11,2,4,1,2,2,1,2⟩,
  .hom ⟨20,12,2,4,0,1,2,2,2⟩,
  .marked ⟨21,13,2,6,2,6,false,false⟩,
  .marked ⟨24,16,3,7,1,1,true,false⟩,
  .marked ⟨25,17,4,4,4,4,false,false⟩,
  .marked ⟨24,14,3,7,1,1,true,true⟩,
  .marked ⟨25,15,3,6,0,6,false,false⟩,
  .marked ⟨26,16,3,6,1,6,true,false⟩,
  .marked ⟨27,17,2,8,2,8,false,false⟩,
  .marked ⟨32,22,2,10,2,9,false,false⟩,
  .marked ⟨33,23,2,11,0,10,false,false⟩,
  .marked ⟨27,15,4,5,1,5,false,false⟩,
  .marked ⟨28,16,5,5,1,1,false,false⟩,
  .hom ⟨29,17,0,7,0,0,2,2,0⟩,
  .hom ⟨30,18,0,8,0,0,2,1,0⟩,
  .hom ⟨31,19,1,7,0,1,2,1,2⟩]

def b2 : Array Entry := #[
  .hom ⟨32,20,2,6,1,2,2,1,2⟩,
  .marked ⟨33,21,4,6,3,5,false,false⟩,
  .marked ⟨34,22,4,7,0,5,false,false⟩,
  .marked ⟨35,23,4,7,0,6,false,false⟩,
  .marked ⟨38,26,5,7,1,1,true,true⟩,
  .hom ⟨39,27,1,8,0,1,2,1,2⟩,
  .hom ⟨40,28,2,7,1,2,2,1,2⟩,
  .hom ⟨41,29,3,6,1,0,2,2,2⟩,
  .hom ⟨42,30,3,6,1,1,2,2,2⟩,
  .hom ⟨43,31,2,7,0,0,2,2,2⟩,
  .hom ⟨44,32,2,7,0,1,2,2,2⟩,
  .marked ⟨45,33,4,8,4,8,false,false⟩,
  .marked ⟨46,34,4,9,0,9,false,false⟩,
  .marked ⟨47,35,4,9,1,9,false,false⟩,
  .marked ⟨48,36,4,9,2,9,false,false⟩,
  .marked ⟨49,37,4,10,0,8,false,false⟩]

def b3 : Array Entry := #[
  .marked ⟨52,40,4,10,1,10,false,false⟩,
  .marked ⟨53,41,4,10,2,10,false,false⟩,
  .marked ⟨54,42,4,11,0,9,false,false⟩,
  .marked ⟨55,43,4,11,0,10,false,false⟩,
  .marked ⟨60,48,6,8,3,8,false,false⟩,
  .marked ⟨61,49,6,8,4,8,false,false⟩,
  .marked ⟨62,50,6,8,5,8,false,false⟩,
  .marked ⟨63,51,4,12,4,10,false,false⟩,
  .marked ⟨64,52,4,13,0,11,false,false⟩,
  .marked ⟨65,53,4,13,0,12,false,false⟩,
  .hom ⟨32,18,3,5,0,1,2,2,2⟩,
  .marked ⟨33,19,2,10,2,10,false,false⟩,
  .marked ⟨38,24,3,9,1,9,false,false⟩,
  .marked ⟨39,25,2,12,2,12,false,false⟩,
  .marked ⟨44,30,4,8,3,8,false,false⟩,
  .marked ⟨45,31,2,14,2,14,false,false⟩]

def b4 : Array Entry := #[
  .marked ⟨38,22,5,7,1,1,true,true⟩,
  .marked ⟨39,23,2,12,2,12,false,false⟩,
  .marked ⟨44,28,5,7,1,7,false,false⟩,
  .marked ⟨45,29,2,14,2,14,false,false⟩,
  .hom ⟨39,21,1,8,0,1,2,1,2⟩,
  .marked ⟨40,22,3,9,3,9,false,false⟩,
  .marked ⟨41,23,3,10,0,10,false,false⟩,
  .marked ⟨42,24,3,10,1,10,false,false⟩,
  .marked ⟨43,25,3,10,2,10,false,false⟩,
  .marked ⟨44,26,3,11,0,10,false,false⟩,
  .marked ⟨45,27,3,11,0,11,false,false⟩,
  .marked ⟨46,28,3,11,1,11,true,false⟩,
  .marked ⟨47,29,4,11,1,1,true,true⟩,
  .hom ⟨48,30,1,9,0,1,2,2,1⟩,
  .marked ⟨49,31,6,6,6,6,false,false⟩,
  .marked ⟨50,32,6,7,0,7,false,false⟩]

def b5 : Array Entry := #[
  .marked ⟨51,33,6,7,1,7,false,false⟩,
  .marked ⟨52,34,3,12,3,12,false,false⟩,
  .marked ⟨53,35,3,13,0,13,false,false⟩,
  .marked ⟨54,36,3,13,1,13,false,false⟩,
  .marked ⟨55,37,3,13,2,13,false,false⟩,
  .marked ⟨60,42,4,12,0,11,false,false⟩,
  .marked ⟨61,43,4,12,0,12,false,false⟩,
  .marked ⟨62,44,4,12,1,12,false,false⟩,
  .marked ⟨63,45,4,12,2,12,false,false⟩,
  .marked ⟨64,46,3,15,3,15,false,false⟩,
  .marked ⟨65,47,3,16,0,16,false,false⟩,
  .marked ⟨70,52,3,17,1,17,true,false⟩,
  .marked ⟨71,53,4,17,1,1,true,false⟩,
  .marked ⟨72,54,6,10,1,10,false,false⟩,
  .marked ⟨73,55,6,10,2,10,false,false⟩,
  .marked ⟨74,56,6,10,3,10,false,false⟩]

def b6 : Array Entry := #[
  .marked ⟨75,57,3,18,3,17,false,false⟩,
  .marked ⟨76,58,3,19,0,18,false,false⟩,
  .marked ⟨43,23,5,7,0,7,false,false⟩,
  .marked ⟨44,24,5,7,1,7,false,false⟩,
  .marked ⟨45,25,2,14,2,14,false,false⟩,
  .marked ⟨51,27,4,10,0,10,false,false⟩,
  .marked ⟨52,28,4,10,1,10,true,false⟩,
  .marked ⟨53,29,5,10,1,1,true,true⟩,
  .hom ⟨54,30,2,8,0,1,2,2,2⟩,
  .marked ⟨55,31,4,10,4,10,false,false⟩,
  .marked ⟨60,36,6,8,4,7,false,false⟩,
  .marked ⟨61,37,6,8,4,8,false,false⟩,
  .marked ⟨62,38,6,9,0,7,false,false⟩,
  .marked ⟨63,39,6,9,0,8,false,false⟩,
  .marked ⟨64,40,6,9,0,9,false,false⟩,
  .marked ⟨65,41,4,12,4,12,false,false⟩]

def b7 : Array Entry := #[
  .marked ⟨70,46,4,13,4,13,false,false⟩,
  .marked ⟨71,47,4,14,0,14,false,false⟩,
  .marked ⟨72,48,4,14,1,14,false,false⟩,
  .marked ⟨73,49,4,14,2,14,false,false⟩,
  .marked ⟨74,50,4,14,3,14,false,false⟩,
  .marked ⟨75,51,4,14,4,14,false,false⟩,
  .marked ⟨76,52,4,15,0,15,false,false⟩,
  .marked ⟨77,53,4,15,1,15,true,false⟩,
  .marked ⟨82,58,8,9,0,9,false,false⟩,
  .marked ⟨83,59,8,9,1,9,false,false⟩,
  .marked ⟨84,60,8,9,2,9,false,false⟩,
  .marked ⟨85,61,4,16,4,16,false,false⟩,
  .marked ⟨102,78,6,14,3,14,false,false⟩,
  .marked ⟨103,79,6,15,0,12,false,false⟩,
  .marked ⟨104,80,6,15,0,13,false,false⟩,
  .marked ⟨105,81,4,20,4,20,false,false⟩]

def b8 : Array Entry := #[
  .marked ⟨106,82,4,21,0,21,false,false⟩,
  .marked ⟨107,83,4,21,1,21,false,false⟩,
  .marked ⟨108,84,4,21,2,21,false,false⟩,
  .marked ⟨109,85,4,21,3,21,false,false⟩,
  .marked ⟨110,86,4,21,4,21,false,false⟩,
  .marked ⟨111,87,4,22,0,22,false,false⟩,
  .marked ⟨112,88,4,22,1,22,false,false⟩,
  .marked ⟨113,89,4,22,2,22,false,false⟩,
  .marked ⟨114,90,4,22,3,22,false,false⟩,
  .marked ⟨115,91,4,22,4,22,false,false⟩,
  .marked ⟨63,33,6,8,6,8,false,false⟩,
  .marked ⟨64,34,3,15,3,15,false,false⟩,
  .marked ⟨65,35,3,16,0,16,false,false⟩,
  .marked ⟨66,36,3,16,1,16,false,false⟩,
  .marked ⟨67,37,3,16,2,16,false,false⟩,
  .marked ⟨68,38,3,17,0,16,false,false⟩]

def b9 : Array Entry := #[
  .marked ⟨69,39,3,17,0,17,false,false⟩,
  .marked ⟨70,40,3,17,1,17,true,false⟩,
  .marked ⟨71,41,4,17,1,1,true,true⟩,
  .hom ⟨72,42,5,8,1,1,2,1,2⟩,
  .hom ⟨73,43,5,11,2,2,2,1,1⟩,
  .hom ⟨74,44,6,11,2,1,2,1,1⟩,
  .hom ⟨75,45,3,17,2,2,0,2,2⟩,
  .marked ⟨76,46,3,18,3,18,false,false⟩,
  .marked ⟨77,47,3,19,0,19,false,false⟩,
  .marked ⟨82,52,3,20,1,20,true,false⟩,
  .marked ⟨83,53,4,20,1,1,true,true⟩,
  .marked ⟨84,54,8,9,2,9,false,false⟩,
  .marked ⟨85,55,9,9,1,2,false,false⟩,
  .marked ⟨86,56,7,10,5,10,false,false⟩,
  .marked ⟨87,57,7,10,6,10,false,false⟩,
  .marked ⟨88,58,3,21,3,21,false,false⟩]

def b10 : Array Entry := #[
  .marked ⟨89,59,3,22,0,22,false,false⟩,
  .marked ⟨90,60,3,22,1,22,false,false⟩,
  .marked ⟨91,61,3,22,2,22,false,false⟩,
  .marked ⟨96,66,6,13,4,13,false,false⟩,
  .marked ⟨97,67,6,13,5,13,false,false⟩,
  .marked ⟨98,68,6,14,0,13,false,false⟩,
  .marked ⟨99,69,6,14,0,14,false,false⟩,
  .marked ⟨100,70,3,24,3,24,false,false⟩,
  .marked ⟨101,71,3,25,0,25,false,false⟩,
  .marked ⟨102,72,3,25,1,25,false,false⟩,
  .marked ⟨103,73,3,25,2,25,false,false⟩,
  .marked ⟨104,74,3,26,0,25,false,false⟩,
  .marked ⟨105,75,3,26,0,26,false,false⟩,
  .marked ⟨106,76,3,26,1,26,true,false⟩,
  .marked ⟨107,77,4,26,1,1,true,true⟩,
  .marked ⟨108,78,6,15,6,11,false,false⟩]

def b11 : Array Entry := #[
  .marked ⟨109,79,6,16,0,12,false,false⟩,
  .marked ⟨110,80,6,16,0,13,false,false⟩,
  .marked ⟨111,81,6,16,0,14,false,false⟩,
  .marked ⟨112,82,3,27,3,27,false,false⟩,
  .marked ⟨113,83,3,28,0,28,false,false⟩,
  .marked ⟨114,84,3,28,1,28,false,false⟩,
  .marked ⟨115,85,3,28,2,28,false,false⟩,
  .marked ⟨116,86,3,29,0,28,false,false⟩,
  .marked ⟨117,87,3,29,0,29,false,false⟩,
  .marked ⟨118,88,3,29,1,29,true,false⟩,
  .marked ⟨119,89,4,29,1,1,true,false⟩,
  .hom ⟨75,39,3,9,1,1,2,2,2⟩,
  .hom ⟨76,40,2,10,0,0,2,2,2⟩,
  .marked ⟨77,41,6,10,6,10,false,false⟩,
  .marked ⟨82,46,7,10,1,10,true,false⟩,
  .marked ⟨83,47,8,10,1,1,true,true⟩]

def b12 : Array Entry := #[
  .hom ⟨84,48,2,13,1,2,2,1,1⟩,
  .marked ⟨85,49,4,16,4,16,false,false⟩,
  .hom ⟨92,56,5,9,1,0,2,2,2⟩,
  .marked ⟨93,57,4,18,3,17,false,false⟩,
  .marked ⟨94,58,4,19,0,17,false,false⟩,
  .marked ⟨95,59,4,19,0,18,false,false⟩,
  .marked ⟨102,66,6,14,3,14,false,false⟩,
  .marked ⟨103,67,6,14,4,14,false,false⟩,
  .marked ⟨104,68,6,15,0,13,false,false⟩,
  .marked ⟨105,69,4,20,4,20,false,false⟩,
  .marked ⟨106,70,4,21,0,21,false,false⟩,
  .marked ⟨107,71,4,21,1,21,false,false⟩,
  .marked ⟨108,72,4,21,2,21,false,false⟩,
  .marked ⟨109,73,4,21,3,21,false,false⟩,
  .marked ⟨110,74,4,22,0,21,false,false⟩,
  .marked ⟨111,75,4,22,0,22,false,false⟩]

def b13 : Array Entry := #[
  .marked ⟨112,76,4,22,1,22,false,false⟩,
  .marked ⟨113,77,4,22,2,22,false,false⟩,
  .marked ⟨114,78,4,23,0,21,false,false⟩,
  .marked ⟨115,79,4,23,0,22,false,false⟩,
  .marked ⟨140,104,6,20,0,19,false,false⟩,
  .marked ⟨141,105,6,20,0,20,false,false⟩,
  .marked ⟨142,106,6,20,1,20,false,false⟩,
  .marked ⟨143,107,6,20,2,20,false,false⟩,
  .marked ⟨166,130,4,33,0,33,false,false⟩,
  .marked ⟨167,131,4,33,1,33,false,false⟩,
  .marked ⟨168,132,4,34,0,31,false,false⟩,
  .marked ⟨169,133,4,34,0,32,false,false⟩,
  .marked ⟨170,134,4,34,0,33,false,false⟩,
  .marked ⟨171,135,4,34,0,34,false,false⟩,
  .marked ⟨172,136,4,34,1,34,false,false⟩,
  .marked ⟨173,137,4,35,0,32,false,false⟩]

def b14 : Array Entry := #[
  .marked ⟨174,138,4,35,0,33,false,false⟩,
  .marked ⟨175,139,4,35,0,34,false,false⟩,
  .marked ⟨92,50,3,23,0,22,false,false⟩,
  .marked ⟨93,51,3,23,0,23,false,false⟩,
  .marked ⟨94,52,3,23,1,23,true,false⟩,
  .marked ⟨95,53,4,23,1,1,true,true⟩,
  .marked ⟨102,60,3,25,1,25,false,false⟩,
  .marked ⟨103,61,3,25,2,25,false,false⟩,
  .marked ⟨104,62,3,26,0,25,false,false⟩,
  .marked ⟨105,63,3,26,0,26,false,false⟩,
  .marked ⟨106,64,3,26,1,26,true,false⟩,
  .marked ⟨107,65,4,26,1,1,true,true⟩,
  .marked ⟨108,66,9,11,0,8,false,false⟩,
  .marked ⟨109,67,9,11,0,9,false,false⟩,
  .marked ⟨110,68,9,11,0,10,false,false⟩,
  .marked ⟨111,69,9,11,0,11,false,false⟩]

def b15 : Array Entry := #[
  .marked ⟨112,70,3,27,3,27,false,false⟩,
  .marked ⟨113,71,3,28,0,28,false,false⟩,
  .marked ⟨114,72,3,28,1,28,false,false⟩,
  .marked ⟨115,73,3,28,2,28,false,false⟩,
  .marked ⟨134,92,7,16,5,16,false,false⟩,
  .marked ⟨135,93,4,26,4,26,false,false⟩,
  .marked ⟨136,94,3,33,3,33,false,false⟩,
  .marked ⟨137,95,3,34,0,34,false,false⟩,
  .marked ⟨138,96,3,34,1,34,false,false⟩,
  .marked ⟨139,97,3,34,2,34,false,false⟩,
  .marked ⟨140,98,3,35,0,34,false,false⟩,
  .marked ⟨141,99,3,35,0,35,false,false⟩,
  .marked ⟨142,100,3,35,1,35,true,false⟩,
  .marked ⟨143,101,4,35,1,1,true,true⟩,
  .marked ⟨166,124,3,41,1,41,true,false⟩,
  .marked ⟨167,125,4,41,1,1,true,false⟩]

def b16 : Array Entry := #[
  .marked ⟨168,126,5,33,1,1,true,true⟩,
  .marked ⟨169,127,10,15,3,15,false,false⟩,
  .marked ⟨102,54,8,11,2,11,false,false⟩,
  .marked ⟨103,55,9,11,1,2,true,false⟩,
  .hom ⟨104,56,4,14,2,2,2,1,1⟩,
  .marked ⟨105,57,6,14,6,14,false,false⟩,
  .marked ⟨106,58,6,15,0,15,false,false⟩,
  .marked ⟨107,59,6,15,1,15,false,false⟩,
  .marked ⟨108,60,6,15,2,15,false,false⟩,
  .marked ⟨109,61,4,21,3,21,false,false⟩,
  .marked ⟨110,62,4,22,0,21,false,false⟩,
  .marked ⟨111,63,4,22,0,22,false,false⟩,
  .marked ⟨112,64,4,22,1,22,true,false⟩,
  .marked ⟨113,65,5,22,1,1,true,true⟩,
  .marked ⟨114,66,8,13,0,9,false,false⟩,
  .marked ⟨115,67,4,22,4,22,false,false⟩]

def b17 : Array Entry := #[
  .marked ⟨134,86,4,26,3,26,false,false⟩,
  .marked ⟨135,87,4,27,0,26,false,false⟩,
  .marked ⟨136,88,4,27,0,27,false,false⟩,
  .marked ⟨137,89,4,27,1,27,true,false⟩,
  .marked ⟨138,90,5,27,1,1,true,true⟩,
  .marked ⟨139,91,6,19,5,19,false,false⟩,
  .marked ⟨140,92,6,19,6,19,false,false⟩,
  .marked ⟨141,93,6,20,0,20,false,false⟩,
  .marked ⟨142,94,6,20,1,20,false,false⟩,
  .marked ⟨143,95,6,20,2,20,false,false⟩,
  .marked ⟨144,96,6,20,3,20,false,false⟩,
  .marked ⟨145,97,4,28,4,28,false,false⟩,
  .marked ⟨170,122,4,34,0,33,false,false⟩,
  .marked ⟨171,123,4,34,0,34,false,false⟩,
  .marked ⟨172,124,4,34,1,34,false,false⟩,
  .marked ⟨173,125,4,34,2,34,false,false⟩]

def b18 : Array Entry := #[
  .marked ⟨174,126,4,34,3,34,false,false⟩,
  .marked ⟨175,127,4,35,0,34,false,false⟩,
  .marked ⟨198,150,5,39,1,1,true,true⟩,
  .marked ⟨199,151,6,28,2,28,false,false⟩,
  .marked ⟨200,152,6,28,3,28,false,false⟩,
  .marked ⟨201,153,6,28,4,28,false,false⟩,
  .marked ⟨202,154,6,28,5,28,false,false⟩,
  .marked ⟨203,155,6,28,6,28,false,false⟩,
  .marked ⟨204,156,6,29,0,29,false,false⟩,
  .marked ⟨205,157,4,40,4,40,false,false⟩,
  .marked ⟨230,182,4,46,0,45,false,false⟩,
  .marked ⟨231,183,4,46,0,46,false,false⟩,
  .marked ⟨232,184,4,46,1,46,false,false⟩,
  .marked ⟨233,185,4,46,2,46,false,false⟩,
  .marked ⟨234,186,4,46,3,46,false,false⟩,
  .marked ⟨235,187,4,47,0,46,false,false⟩]

def b19 : Array Entry := #[
  .marked ⟨111,57,6,15,5,15,false,false⟩,
  .marked ⟨112,58,3,27,3,27,false,false⟩,
  .marked ⟨113,59,3,28,0,28,false,false⟩,
  .marked ⟨114,60,3,28,1,28,false,false⟩,
  .marked ⟨115,61,3,28,2,28,false,false⟩,
  .marked ⟨140,86,3,35,0,34,false,false⟩,
  .marked ⟨141,87,3,35,0,35,false,false⟩,
  .marked ⟨142,88,3,35,1,35,true,false⟩,
  .marked ⟨143,89,4,35,1,1,true,true⟩,
  .marked ⟨170,116,9,17,0,16,false,false⟩,
  .marked ⟨171,117,9,17,0,17,false,false⟩,
  .marked ⟨172,118,3,42,3,42,false,false⟩,
  .marked ⟨173,119,3,43,0,43,false,false⟩,
  .marked ⟨174,120,3,43,1,43,false,false⟩,
  .marked ⟨175,121,3,43,2,43,false,false⟩,
  .marked ⟨198,144,3,49,1,49,false,false⟩]

def b20 : Array Entry := #[
  .marked ⟨199,145,3,49,2,49,false,false⟩,
  .marked ⟨200,146,3,50,0,49,false,false⟩,
  .marked ⟨201,147,3,50,0,50,false,false⟩,
  .marked ⟨202,148,3,50,1,50,true,false⟩,
  .marked ⟨203,149,4,50,1,1,true,true⟩,
  .hom ⟨126,66,4,12,2,2,2,1,2⟩,
  .marked ⟨127,67,7,15,6,15,false,false⟩,
  .marked ⟨128,68,7,16,0,15,false,false⟩,
  .marked ⟨129,69,7,16,0,16,false,false⟩,
  .marked ⟨130,70,7,16,1,16,false,false⟩,
  .marked ⟨131,71,8,16,1,1,false,true⟩,
  .hom ⟨132,72,3,13,0,1,2,2,2⟩,
  .marked ⟨133,73,6,18,6,18,false,false⟩,
  .hom ⟨140,80,5,12,0,1,2,2,2⟩,
  .hom ⟨141,81,5,12,1,1,2,2,2⟩,
  .marked ⟨142,82,10,12,9,12,false,false⟩]

def b21 : Array Entry := #[
  .marked ⟨143,83,10,13,0,12,false,false⟩,
  .marked ⟨148,88,6,21,0,21,false,false⟩,
  .marked ⟨149,89,6,21,1,21,false,false⟩,
  .marked ⟨150,90,6,21,2,21,false,false⟩,
  .marked ⟨151,91,6,21,3,21,false,false⟩,
  .marked ⟨152,92,6,21,4,21,false,false⟩,
  .marked ⟨153,93,6,22,0,20,false,false⟩,
  .marked ⟨154,94,6,22,0,21,false,false⟩,
  .marked ⟨155,95,6,22,0,22,false,false⟩,
  .marked ⟨156,96,6,22,1,22,true,false⟩,
  .marked ⟨157,97,7,22,1,1,true,true⟩,
  .hom ⟨158,98,3,15,2,2,2,1,2⟩,
  .hom ⟨159,99,4,14,2,2,2,1,2⟩,
  .hom ⟨160,100,5,13,2,2,2,1,2⟩,
  .marked ⟨161,101,6,22,6,22,false,false⟩,
  .marked ⟨174,114,9,19,1,1,true,true⟩]

def b22 : Array Entry := #[
  .marked ⟨175,115,7,21,6,21,false,false⟩,
  .marked ⟨176,116,7,22,0,21,false,false⟩,
  .marked ⟨177,117,7,22,0,22,false,false⟩,
  .marked ⟨178,118,7,22,1,22,false,false⟩,
  .marked ⟨179,119,7,22,2,22,false,false⟩,
  .marked ⟨180,120,7,22,3,22,false,false⟩,
  .marked ⟨181,121,6,25,5,25,false,false⟩,
  .marked ⟨182,122,6,26,0,25,false,false⟩,
  .marked ⟨183,123,6,26,0,26,false,false⟩,
  .marked ⟨184,124,6,26,1,26,false,false⟩,
  .marked ⟨185,125,6,26,2,26,false,false⟩,
  .marked ⟨186,126,6,26,3,26,false,false⟩,
  .marked ⟨187,127,6,26,4,26,false,false⟩,
  .marked ⟨194,134,8,21,4,21,false,false⟩,
  .marked ⟨195,135,8,21,5,21,false,false⟩,
  .marked ⟨196,136,6,27,6,27,false,false⟩]

def b23 : Array Entry := #[
  .marked ⟨197,137,6,28,0,28,false,false⟩,
  .marked ⟨198,138,6,28,1,28,false,false⟩,
  .marked ⟨199,139,6,28,2,28,false,false⟩,
  .marked ⟨200,140,6,28,3,28,false,false⟩,
  .marked ⟨201,141,6,28,4,28,false,false⟩,
  .marked ⟨202,142,6,29,0,27,false,false⟩,
  .marked ⟨203,143,6,29,0,28,false,false⟩,
  .marked ⟨216,156,8,24,0,23,false,false⟩,
  .marked ⟨217,157,6,30,6,30,false,false⟩,
  .marked ⟨228,168,6,32,3,32,false,false⟩,
  .marked ⟨229,169,6,32,4,32,false,false⟩,
  .marked ⟨230,170,6,33,0,31,false,false⟩,
  .marked ⟨231,171,6,33,0,32,false,false⟩,
  .marked ⟨232,172,6,33,0,33,false,false⟩,
  .marked ⟨233,173,6,33,1,33,false,false⟩,
  .marked ⟨234,174,6,33,2,33,false,false⟩]

def b24 : Array Entry := #[
  .marked ⟨235,175,6,33,3,33,false,false⟩,
  .marked ⟨236,176,6,33,4,33,false,false⟩,
  .marked ⟨237,177,6,34,0,32,false,false⟩,
  .marked ⟨238,178,6,34,0,33,false,false⟩,
  .marked ⟨239,179,6,34,0,34,false,false⟩,
  .marked ⟨240,180,6,34,1,34,false,false⟩,
  .marked ⟨241,181,6,34,2,34,false,false⟩,
  .marked ⟨242,182,6,34,3,34,false,false⟩,
  .marked ⟨243,183,6,34,4,34,false,false⟩,
  .marked ⟨244,184,6,35,0,33,false,false⟩,
  .marked ⟨245,185,6,35,0,34,false,false⟩,
  .marked ⟨246,186,6,35,0,35,false,false⟩,
  .marked ⟨247,187,6,35,1,35,true,false⟩,
  .marked ⟨248,188,7,35,1,1,true,true⟩,
  .marked ⟨249,189,7,31,0,31,false,false⟩,
  .marked ⟨250,190,7,31,1,31,true,false⟩]

def b25 : Array Entry := #[
  .marked ⟨251,191,8,31,1,1,true,true⟩,
  .marked ⟨252,192,10,23,0,21,false,false⟩,
  .marked ⟨253,193,10,23,0,22,false,false⟩,
  .marked ⟨272,212,6,39,0,37,false,false⟩,
  .marked ⟨273,213,6,39,0,38,false,false⟩,
  .marked ⟨274,214,6,39,0,39,false,false⟩,
  .marked ⟨275,215,6,39,1,39,false,false⟩,
  .marked ⟨276,216,6,39,2,39,false,false⟩,
  .marked ⟨277,217,6,39,3,39,false,false⟩,
  .marked ⟨278,218,6,39,4,39,false,false⟩,
  .marked ⟨279,219,6,40,0,38,false,false⟩,
  .marked ⟨280,220,6,40,0,39,false,false⟩,
  .marked ⟨281,221,6,40,0,40,false,false⟩,
  .marked ⟨282,222,6,40,1,40,false,false⟩,
  .marked ⟨283,223,6,40,2,40,false,false⟩,
  .marked ⟨284,224,6,40,3,40,false,false⟩]

def b26 : Array Entry := #[
  .marked ⟨285,225,6,40,4,40,false,false⟩,
  .marked ⟨286,226,6,41,0,39,false,false⟩,
  .marked ⟨287,227,6,41,0,40,false,false⟩,
  .marked ⟨316,256,6,45,0,45,false,false⟩,
  .marked ⟨317,257,6,45,1,45,false,false⟩,
  .marked ⟨318,258,6,45,2,45,false,false⟩,
  .marked ⟨319,259,6,45,3,45,false,false⟩,
  .marked ⟨320,260,6,45,4,45,false,false⟩,
  .marked ⟨321,261,6,46,0,44,false,false⟩,
  .marked ⟨322,262,6,46,0,45,false,false⟩,
  .marked ⟨323,263,6,46,0,46,false,false⟩,
  .marked ⟨360,300,6,51,2,51,false,false⟩,
  .marked ⟨361,301,6,51,3,51,false,false⟩,
  .marked ⟨362,302,6,51,4,51,false,false⟩,
  .marked ⟨363,303,6,52,0,50,false,false⟩,
  .marked ⟨364,304,6,52,0,51,false,false⟩]

def b27 : Array Entry := #[
  .marked ⟨365,305,6,52,0,52,false,false⟩,
  .marked ⟨366,306,6,52,1,52,false,false⟩,
  .marked ⟨367,307,6,52,2,52,false,false⟩,
  .marked ⟨368,308,6,52,3,52,false,false⟩,
  .marked ⟨369,309,6,52,4,52,false,false⟩,
  .marked ⟨370,310,6,53,0,51,false,false⟩,
  .marked ⟨371,311,6,53,0,52,false,false⟩,
  .marked ⟨390,330,6,55,4,55,false,false⟩,
  .marked ⟨391,331,6,56,0,54,false,false⟩,
  .marked ⟨400,340,6,57,0,57,false,false⟩,
  .marked ⟨401,341,6,57,1,57,false,false⟩,
  .marked ⟨402,342,6,57,2,57,false,false⟩,
  .marked ⟨403,343,6,57,3,57,false,false⟩,
  .marked ⟨404,344,6,57,4,57,false,false⟩,
  .marked ⟨405,345,6,58,0,56,false,false⟩,
  .marked ⟨406,346,6,58,0,57,false,false⟩]

def b28 : Array Entry := #[
  .marked ⟨407,347,6,58,0,58,false,false⟩,
  .marked ⟨140,74,3,35,0,34,false,false⟩,
  .marked ⟨141,75,3,35,0,35,false,false⟩,
  .marked ⟨142,76,3,35,1,35,true,false⟩,
  .marked ⟨143,77,4,35,1,1,true,true⟩,
  .marked ⟨144,78,10,14,1,2,true,false⟩,
  .marked ⟨145,79,4,28,4,28,false,false⟩,
  .marked ⟨166,100,3,41,1,41,true,false⟩,
  .marked ⟨167,101,4,41,1,1,true,true⟩,
  .marked ⟨168,102,11,14,0,13,false,false⟩,
  .marked ⟨169,103,11,14,0,14,false,false⟩,
  .marked ⟨174,108,3,43,1,43,false,false⟩,
  .marked ⟨175,109,3,43,2,43,false,false⟩,
  .marked ⟨198,132,3,49,1,49,false,false⟩,
  .marked ⟨199,133,3,49,2,49,false,false⟩,
  .marked ⟨200,134,3,50,0,49,false,false⟩]

def b29 : Array Entry := #[
  .marked ⟨201,135,3,50,0,50,false,false⟩,
  .marked ⟨202,136,3,50,1,50,true,false⟩,
  .marked ⟨203,137,4,50,1,1,true,true⟩,
  .marked ⟨230,164,7,29,0,26,false,false⟩,
  .marked ⟨231,165,7,29,0,27,false,false⟩,
  .marked ⟨232,166,3,57,3,57,false,false⟩,
  .marked ⟨233,167,3,58,0,58,false,false⟩,
  .marked ⟨234,168,3,58,1,58,false,false⟩,
  .marked ⟨235,169,3,58,2,58,false,false⟩,
  .hom ⟨174,102,1,18,0,1,2,1,2⟩,
  .marked ⟨175,103,4,34,4,34,false,false⟩,
  .marked ⟨198,126,5,39,1,1,true,true⟩,
  .marked ⟨199,127,7,28,1,1,true,true⟩,
  .marked ⟨200,128,13,15,0,4,false,false⟩,
  .marked ⟨201,129,13,15,0,5,false,false⟩,
  .marked ⟨202,130,13,15,0,6,false,false⟩]

def b30 : Array Entry := #[
  .marked ⟨203,131,6,28,6,28,false,false⟩,
  .marked ⟨230,158,4,46,0,45,false,false⟩,
  .marked ⟨231,159,4,46,0,46,false,false⟩,
  .marked ⟨232,160,4,46,1,46,false,false⟩,
  .marked ⟨233,161,4,46,2,46,false,false⟩,
  .marked ⟨234,162,4,47,0,45,false,false⟩,
  .marked ⟨235,163,4,47,0,46,false,false⟩,
  .marked ⟨294,222,4,59,0,57,false,false⟩,
  .marked ⟨295,223,4,59,0,58,false,false⟩,
  .marked ⟨170,92,8,18,7,18,false,false⟩,
  .marked ⟨171,93,8,19,0,18,false,false⟩,
  .marked ⟨172,94,3,42,3,42,false,false⟩,
  .marked ⟨173,95,3,43,0,43,false,false⟩,
  .marked ⟨174,96,3,43,1,43,false,false⟩,
  .marked ⟨175,97,3,43,2,43,false,false⟩,
  .marked ⟨198,120,3,49,1,49,false,false⟩]

def b31 : Array Entry := #[
  .marked ⟨199,121,3,49,2,49,false,false⟩,
  .marked ⟨200,122,3,50,0,49,false,false⟩,
  .marked ⟨201,123,3,50,0,50,false,false⟩,
  .marked ⟨202,124,3,50,1,50,true,false⟩,
  .marked ⟨203,125,4,50,1,1,true,true⟩,
  .marked ⟨204,126,4,40,3,40,false,false⟩,
  .marked ⟨205,127,4,41,0,40,false,false⟩,
  .marked ⟨230,152,6,33,0,31,false,false⟩,
  .marked ⟨231,153,6,33,0,32,false,false⟩,
  .marked ⟨232,154,3,57,3,57,false,false⟩,
  .marked ⟨233,155,3,58,0,58,false,false⟩,
  .marked ⟨234,156,3,58,1,58,false,false⟩,
  .marked ⟨235,157,3,58,2,58,false,false⟩,
  .marked ⟨171,87,4,34,0,34,false,false⟩,
  .marked ⟨172,88,4,34,1,34,true,false⟩,
  .marked ⟨173,89,5,34,1,1,true,true⟩]

def b32 : Array Entry := #[
  .marked ⟨174,90,9,19,1,1,true,true⟩,
  .marked ⟨175,91,4,34,4,34,false,false⟩,
  .marked ⟨198,114,9,20,0,17,false,false⟩,
  .marked ⟨199,115,9,20,0,18,false,false⟩,
  .marked ⟨200,116,7,24,7,24,false,false⟩,
  .marked ⟨201,117,7,25,0,25,false,false⟩,
  .marked ⟨202,118,7,25,1,25,false,false⟩,
  .marked ⟨203,119,7,25,2,25,false,false⟩,
  .marked ⟨204,120,7,25,3,25,false,false⟩,
  .marked ⟨205,121,4,40,4,40,false,false⟩,
  .marked ⟨230,146,4,45,4,45,false,false⟩,
  .marked ⟨231,147,4,46,0,46,false,false⟩,
  .marked ⟨232,148,4,46,1,46,false,false⟩,
  .marked ⟨233,149,4,46,2,46,false,false⟩,
  .marked ⟨234,150,4,46,3,46,false,false⟩,
  .marked ⟨235,151,4,46,4,46,false,false⟩]

def b33 : Array Entry := #[
  .marked ⟨262,178,8,29,0,29,false,false⟩,
  .marked ⟨263,179,8,29,1,29,false,false⟩,
  .marked ⟨264,180,8,29,2,29,false,false⟩,
  .marked ⟨265,181,4,52,4,52,false,false⟩,
  .marked ⟨294,210,4,58,3,58,false,false⟩,
  .marked ⟨295,211,4,58,4,58,false,false⟩,
  .marked ⟨183,93,7,23,0,21,false,false⟩,
  .marked ⟨184,94,3,45,3,45,false,false⟩,
  .marked ⟨185,95,3,46,0,46,false,false⟩,
  .marked ⟨186,96,3,46,1,46,false,false⟩,
  .marked ⟨187,97,3,46,2,46,false,false⟩,
  .marked ⟨194,104,11,16,1,16,false,false⟩,
  .marked ⟨195,105,12,16,1,1,false,true⟩,
  .marked ⟨196,106,3,48,3,48,false,false⟩,
  .marked ⟨197,107,3,49,0,49,false,false⟩,
  .marked ⟨198,108,3,49,1,49,false,false⟩]

def b34 : Array Entry := #[
  .marked ⟨199,109,3,49,2,49,false,false⟩,
  .marked ⟨200,110,3,50,0,49,false,false⟩,
  .marked ⟨201,111,3,50,0,50,false,false⟩,
  .marked ⟨202,112,3,50,1,50,true,false⟩,
  .marked ⟨203,113,4,50,1,1,true,true⟩,
  .marked ⟨214,124,3,53,1,53,true,false⟩,
  .marked ⟨215,125,4,53,1,1,true,true⟩,
  .hom ⟨216,126,12,16,2,2,2,2,1⟩,
  .marked ⟨217,127,6,30,6,30,false,false⟩,
  .marked ⟨228,138,11,19,0,18,false,false⟩,
  .marked ⟨229,139,11,19,0,19,false,false⟩,
  .marked ⟨230,140,11,19,1,19,false,false⟩,
  .marked ⟨231,141,6,32,6,32,false,false⟩,
  .marked ⟨232,142,3,57,3,57,false,false⟩,
  .marked ⟨233,143,3,58,0,58,false,false⟩,
  .marked ⟨234,144,3,58,1,58,false,false⟩]

def b35 : Array Entry := #[
  .marked ⟨235,145,3,58,2,58,false,false⟩,
  .marked ⟨236,146,3,59,0,58,false,false⟩,
  .marked ⟨237,147,3,59,0,59,false,false⟩,
  .marked ⟨238,148,3,59,1,59,true,false⟩,
  .marked ⟨239,149,4,59,1,1,true,true⟩,
  .marked ⟨240,150,6,34,1,34,false,false⟩,
  .marked ⟨241,151,7,34,1,1,false,true⟩,
  .hom ⟨242,152,9,13,2,2,2,1,2⟩,
  .hom ⟨243,153,10,12,2,2,2,1,2⟩,
  .marked ⟨244,154,3,60,3,60,false,false⟩,
  .marked ⟨245,155,3,61,0,61,false,false⟩,
  .marked ⟨246,156,3,61,1,61,false,false⟩,
  .marked ⟨247,157,3,61,2,61,false,false⟩,
  .marked ⟨272,182,3,68,0,67,false,false⟩,
  .marked ⟨273,183,3,68,0,68,false,false⟩,
  .marked ⟨274,184,3,68,1,68,true,false⟩]

def b36 : Array Entry := #[
  .marked ⟨275,185,4,68,1,1,true,true⟩,
  .marked ⟨276,186,7,39,1,1,false,true⟩,
  .marked ⟨277,187,10,25,1,25,false,false⟩,
  .marked ⟨278,188,10,25,2,25,false,false⟩,
  .marked ⟨279,189,10,25,3,25,false,false⟩,
  .marked ⟨280,190,3,69,3,69,false,false⟩,
  .marked ⟨281,191,3,70,0,70,false,false⟩,
  .marked ⟨282,192,3,70,1,70,false,false⟩,
  .marked ⟨283,193,3,70,2,70,false,false⟩,
  .marked ⟨284,194,3,71,0,70,false,false⟩,
  .marked ⟨285,195,3,71,0,71,false,false⟩,
  .marked ⟨286,196,3,71,1,71,true,false⟩,
  .marked ⟨287,197,4,71,1,1,true,true⟩,
  .marked ⟨316,226,3,78,3,78,false,false⟩,
  .marked ⟨317,227,3,79,0,79,false,false⟩,
  .marked ⟨318,228,3,79,1,79,false,false⟩]

def b37 : Array Entry := #[
  .marked ⟨319,229,3,79,2,79,false,false⟩,
  .marked ⟨360,270,6,51,2,51,false,false⟩,
  .marked ⟨361,271,6,51,3,51,false,false⟩,
  .hom ⟨198,102,6,14,2,2,2,1,2⟩,
  .hom ⟨199,103,7,13,2,2,2,1,2⟩,
  .hom ⟨200,104,8,12,2,2,2,1,2⟩,
  .hom ⟨201,105,9,11,2,2,2,1,2⟩,
  .marked ⟨202,106,6,28,5,28,false,false⟩,
  .marked ⟨203,107,6,29,0,28,false,false⟩,
  .marked ⟨230,134,4,46,0,45,false,false⟩,
  .marked ⟨231,135,4,46,0,46,false,false⟩,
  .marked ⟨232,136,4,46,1,46,true,false⟩,
  .marked ⟨233,137,5,46,1,1,true,true⟩,
  .marked ⟨234,138,12,18,0,17,false,false⟩,
  .marked ⟨235,139,4,46,4,46,false,false⟩,
  .hom ⟨230,128,2,19,0,1,2,2,2⟩]

def b38 : Array Entry := #[
  .marked ⟨231,129,6,32,6,32,false,false⟩,
  .marked ⟨232,130,3,57,3,57,false,false⟩,
  .marked ⟨233,131,3,58,0,58,false,false⟩,
  .marked ⟨234,132,3,58,1,58,false,false⟩,
  .marked ⟨235,133,3,58,2,58,false,false⟩,
  .marked ⟨294,192,3,73,1,73,false,false⟩,
  .marked ⟨295,193,3,73,2,73,false,false⟩,
  .marked ⟨230,122,4,46,0,45,false,false⟩,
  .marked ⟨231,123,4,46,0,46,false,false⟩,
  .marked ⟨232,124,4,46,1,46,true,false⟩,
  .marked ⟨233,125,5,46,1,1,true,true⟩,
  .marked ⟨234,126,7,33,1,1,true,true⟩,
  .marked ⟨235,127,4,46,4,46,false,false⟩,
  .marked ⟨231,117,6,32,6,32,false,false⟩,
  .marked ⟨232,118,3,57,3,57,false,false⟩,
  .marked ⟨233,119,3,58,0,58,false,false⟩]

def b39 : Array Entry := #[
  .marked ⟨234,120,3,58,1,58,false,false⟩,
  .marked ⟨235,121,3,58,2,58,false,false⟩,
  .marked ⟨262,148,3,65,1,65,true,false⟩,
  .marked ⟨263,149,4,65,1,1,true,true⟩,
  .marked ⟨264,150,12,20,3,20,false,false⟩,
  .marked ⟨265,151,4,52,4,52,false,false⟩,
  .marked ⟨243,123,8,27,0,26,false,false⟩,
  .marked ⟨244,124,8,27,0,27,false,false⟩,
  .marked ⟨245,125,8,27,1,27,false,false⟩,
  .marked ⟨246,126,9,27,1,1,false,true⟩,
  .marked ⟨247,127,11,22,1,3,true,false⟩,
  .hom ⟨254,134,0,22,0,0,2,2,0⟩,
  .hom ⟨255,135,0,23,0,0,2,1,0⟩,
  .marked ⟨256,136,15,15,15,15,false,false⟩,
  .marked ⟨257,137,15,16,0,16,false,false⟩,
  .marked ⟨258,138,15,16,1,16,false,false⟩]

def b40 : Array Entry := #[
  .marked ⟨259,139,6,36,6,36,false,false⟩,
  .marked ⟨272,152,15,17,0,16,false,false⟩,
  .marked ⟨273,153,6,38,6,38,false,false⟩,
  .marked ⟨274,154,6,39,0,39,false,false⟩,
  .marked ⟨275,155,6,39,1,39,false,false⟩,
  .marked ⟨276,156,7,39,1,1,false,true⟩,
  .marked ⟨277,157,8,30,6,30,false,false⟩,
  .marked ⟨278,158,8,31,0,29,false,false⟩,
  .marked ⟨279,159,8,31,0,30,false,false⟩,
  .marked ⟨280,160,8,31,0,31,false,false⟩,
  .marked ⟨281,161,8,31,1,31,true,false⟩,
  .marked ⟨282,162,9,31,1,1,true,true⟩,
  .marked ⟨283,163,10,25,7,25,false,false⟩,
  .marked ⟨284,164,10,25,8,25,false,false⟩,
  .marked ⟨285,165,10,25,9,25,false,false⟩,
  .marked ⟨286,166,6,40,5,40,false,false⟩]

def b41 : Array Entry := #[
  .marked ⟨287,167,6,41,0,40,false,false⟩,
  .marked ⟨316,196,8,35,0,35,false,false⟩,
  .marked ⟨317,197,8,35,1,35,true,false⟩,
  .marked ⟨318,198,9,35,1,1,true,true⟩,
  .marked ⟨319,199,10,28,10,28,false,false⟩,
  .marked ⟨360,240,6,51,2,51,false,false⟩,
  .marked ⟨361,241,6,51,3,51,false,false⟩,
  .marked ⟨368,248,12,28,3,28,false,false⟩,
  .marked ⟨369,249,8,40,8,40,false,false⟩,
  .marked ⟨370,250,8,41,0,41,false,false⟩,
  .marked ⟨371,251,6,52,6,52,false,false⟩,
  .marked ⟨390,270,8,43,2,43,false,false⟩,
  .marked ⟨391,271,6,55,5,55,false,false⟩,
  .marked ⟨400,280,6,57,0,57,false,false⟩,
  .marked ⟨401,281,6,57,1,57,true,false⟩,
  .marked ⟨402,282,7,57,1,1,true,true⟩]

def b42 : Array Entry := #[
  .marked ⟨403,283,8,45,0,42,false,false⟩,
  .marked ⟨448,328,6,64,0,63,false,false⟩,
  .marked ⟨449,329,6,64,0,64,false,false⟩,
  .marked ⟨450,330,6,64,1,64,false,false⟩,
  .marked ⟨451,331,6,64,2,64,false,false⟩,
  .marked ⟨466,346,8,52,0,49,false,false⟩,
  .marked ⟨467,347,8,52,0,50,false,false⟩,
  .marked ⟨468,348,8,52,0,51,false,false⟩,
  .marked ⟨469,349,6,66,6,66,false,false⟩,
  .marked ⟨538,418,6,77,0,75,false,false⟩,
  .marked ⟨539,419,6,77,0,76,false,false⟩,
  .marked ⟨580,460,6,83,0,81,false,false⟩,
  .marked ⟨581,461,6,83,0,82,false,false⟩,
  .marked ⟨610,490,6,87,0,87,false,false⟩,
  .marked ⟨611,491,6,87,1,87,false,false⟩,
  .marked ⟨830,710,6,119,0,115,false,false⟩]

def b43 : Array Entry := #[
  .marked ⟨831,711,6,119,0,116,false,false⟩,
  .marked ⟨832,712,6,119,0,117,false,false⟩,
  .marked ⟨833,713,6,119,0,118,false,false⟩,
  .marked ⟨262,136,3,65,1,65,true,false⟩,
  .marked ⟨263,137,4,65,1,1,true,true⟩,
  .marked ⟨264,138,11,22,0,21,false,false⟩,
  .marked ⟨265,139,4,52,4,52,false,false⟩,
  .marked ⟨316,166,3,78,3,78,false,false⟩,
  .marked ⟨317,167,3,79,0,79,false,false⟩,
  .marked ⟨318,168,3,79,1,79,false,false⟩,
  .marked ⟨319,169,3,79,2,79,false,false⟩,
  .marked ⟨360,210,6,51,2,51,false,false⟩,
  .marked ⟨361,211,6,51,3,51,false,false⟩,
  .marked ⟨368,218,3,92,0,91,false,false⟩,
  .marked ⟨369,219,3,92,0,92,false,false⟩,
  .marked ⟨370,220,3,92,1,92,true,false⟩]

def b44 : Array Entry := #[
  .marked ⟨371,221,4,92,1,1,true,true⟩,
  .marked ⟨390,240,3,97,1,97,false,false⟩,
  .marked ⟨391,241,3,97,2,97,false,false⟩,
  .marked ⟨400,250,3,99,3,99,false,false⟩,
  .marked ⟨401,251,3,100,0,100,false,false⟩,
  .marked ⟨402,252,3,100,1,100,false,false⟩,
  .marked ⟨403,253,3,100,2,100,false,false⟩,
  .marked ⟨404,254,3,101,0,100,false,false⟩,
  .marked ⟨405,255,3,101,0,101,false,false⟩,
  .marked ⟨406,256,3,101,1,101,true,false⟩,
  .marked ⟨407,257,4,101,1,1,true,true⟩,
  .marked ⟨448,298,3,111,3,111,false,false⟩,
  .marked ⟨449,299,3,112,0,112,false,false⟩,
  .marked ⟨450,300,3,112,1,112,false,false⟩,
  .marked ⟨451,301,3,112,2,112,false,false⟩,
  .marked ⟨452,302,3,113,0,112,false,false⟩]

def b45 : Array Entry := #[
  .marked ⟨453,303,3,113,0,113,false,false⟩,
  .marked ⟨454,304,3,113,1,113,true,false⟩,
  .marked ⟨455,305,4,113,1,1,true,true⟩,
  .marked ⟨456,306,12,35,0,35,false,false⟩,
  .marked ⟨457,307,12,35,1,35,true,false⟩,
  .marked ⟨458,308,13,35,1,1,true,true⟩,
  .marked ⟨459,309,8,50,8,50,false,false⟩,
  .marked ⟨460,310,3,114,3,114,false,false⟩,
  .marked ⟨461,311,3,115,0,115,false,false⟩,
  .marked ⟨462,312,3,115,1,115,false,false⟩,
  .marked ⟨463,313,3,115,2,115,false,false⟩,
  .marked ⟨464,314,3,116,0,115,false,false⟩,
  .marked ⟨465,315,3,116,0,116,false,false⟩,
  .marked ⟨466,316,3,116,1,116,true,false⟩,
  .marked ⟨467,317,4,116,1,1,true,true⟩,
  .marked ⟨468,318,8,52,0,51,false,false⟩]

def b46 : Array Entry := #[
  .marked ⟨469,319,6,66,6,66,false,false⟩,
  .marked ⟨494,344,7,61,5,61,false,false⟩,
  .marked ⟨495,345,7,61,6,61,false,false⟩,
  .marked ⟨496,346,3,123,3,123,false,false⟩,
  .marked ⟨497,347,3,124,0,124,false,false⟩,
  .marked ⟨580,430,3,144,3,144,false,false⟩,
  .marked ⟨581,431,3,145,0,145,false,false⟩,
  .marked ⟨368,188,7,46,0,45,false,false⟩,
  .marked ⟨369,189,7,46,0,46,false,false⟩,
  .marked ⟨370,190,7,46,1,46,true,false⟩,
  .marked ⟨371,191,6,52,6,52,false,false⟩,
  .hom ⟨390,210,10,18,2,2,2,1,2⟩,
  .marked ⟨391,211,7,48,6,48,false,false⟩,
  .marked ⟨400,220,6,57,0,57,false,false⟩,
  .marked ⟨401,221,6,57,1,57,true,false⟩,
  .marked ⟨402,222,7,57,1,1,true,true⟩]

def b47 : Array Entry := #[
  .marked ⟨403,223,12,31,0,30,false,false⟩,
  .marked ⟨448,268,6,64,0,63,false,false⟩,
  .marked ⟨449,269,6,64,0,64,false,false⟩,
  .marked ⟨450,270,6,64,1,64,false,false⟩,
  .marked ⟨451,271,7,64,1,1,false,true⟩,
  .marked ⟨466,286,7,58,1,58,true,false⟩,
  .marked ⟨467,287,8,58,1,1,true,true⟩,
  .marked ⟨468,288,10,42,5,42,false,false⟩,
  .marked ⟨469,289,6,66,6,66,false,false⟩,
  .marked ⟨492,312,12,37,10,37,false,false⟩,
  .marked ⟨493,313,12,37,11,37,false,false⟩,
  .marked ⟨580,400,16,34,1,34,false,false⟩,
  .marked ⟨581,401,6,82,6,82,false,false⟩,
  .marked ⟨610,430,6,87,0,87,false,false⟩,
  .marked ⟨611,431,6,87,1,87,true,false⟩,
  .marked ⟨830,650,6,118,3,118,false,false⟩]

def b48 : Array Entry := #[
  .marked ⟨831,651,6,118,4,118,false,false⟩,
  .marked ⟨832,652,6,118,5,118,false,false⟩,
  .marked ⟨833,653,6,119,0,118,false,false⟩,
  .marked ⟨423,213,7,53,0,51,false,false⟩,
  .marked ⟨424,214,3,105,3,105,false,false⟩,
  .marked ⟨425,215,3,106,0,106,false,false⟩,
  .marked ⟨426,216,3,106,1,106,false,false⟩,
  .marked ⟨427,217,3,106,2,106,false,false⟩,
  .marked ⟨428,218,3,107,0,106,false,false⟩,
  .marked ⟨429,219,3,107,0,107,false,false⟩,
  .marked ⟨430,220,3,107,1,107,true,false⟩,
  .marked ⟨431,221,4,107,1,1,true,true⟩,
  .marked ⟨432,222,11,39,1,1,true,true⟩,
  .marked ⟨433,223,11,36,0,36,false,false⟩,
  .marked ⟨434,224,11,36,1,36,false,false⟩,
  .marked ⟨435,225,12,36,1,1,false,true⟩]

def b49 : Array Entry := #[
  .marked ⟨436,226,3,108,3,108,false,false⟩,
  .marked ⟨437,227,3,109,0,109,false,false⟩,
  .hom ⟨446,236,6,24,0,1,2,2,2⟩,
  .hom ⟨447,237,6,24,1,1,2,2,2⟩,
  .marked ⟨448,238,3,111,3,111,false,false⟩,
  .marked ⟨449,239,3,112,0,112,false,false⟩,
  .marked ⟨450,240,3,112,1,112,false,false⟩,
  .marked ⟨451,241,3,112,2,112,false,false⟩,
  .marked ⟨466,256,3,116,1,116,true,false⟩,
  .marked ⟨467,257,4,116,1,1,true,true⟩,
  .marked ⟨468,258,11,39,0,38,false,false⟩,
  .marked ⟨469,259,11,39,0,39,false,false⟩,
  .marked ⟨470,260,11,39,1,39,true,false⟩,
  .marked ⟨471,261,7,58,6,58,false,false⟩,
  .marked ⟨472,262,3,117,3,117,false,false⟩,
  .marked ⟨473,263,3,118,0,118,false,false⟩]

def b50 : Array Entry := #[
  .marked ⟨504,294,19,25,3,25,false,false⟩,
  .marked ⟨505,295,20,25,1,3,true,false⟩,
  .marked ⟨506,296,21,23,0,22,false,false⟩,
  .marked ⟨507,297,21,23,0,23,false,false⟩,
  .marked ⟨508,298,3,126,3,126,false,false⟩,
  .marked ⟨509,299,3,127,0,127,false,false⟩,
  .marked ⟨510,300,3,127,1,127,false,false⟩,
  .marked ⟨511,301,3,127,2,127,false,false⟩,
  .marked ⟨512,302,3,128,0,127,false,false⟩,
  .marked ⟨513,303,3,128,0,128,false,false⟩,
  .marked ⟨514,304,3,128,1,128,true,false⟩,
  .marked ⟨515,305,4,128,1,1,true,true⟩,
  .marked ⟨516,306,8,64,2,1,false,true⟩,
  .marked ⟨517,307,10,46,10,46,false,false⟩,
  .marked ⟨548,338,3,137,0,136,false,false⟩,
  .marked ⟨549,339,3,137,0,137,false,false⟩]

def b51 : Array Entry := #[
  .marked ⟨550,340,3,137,1,137,true,false⟩,
  .marked ⟨551,341,4,137,1,1,true,true⟩,
  .marked ⟨552,342,8,61,2,61,false,false⟩,
  .marked ⟨553,343,9,61,1,2,true,false⟩,
  .marked ⟨554,344,19,29,1,1,true,true⟩,
  .hom ⟨555,345,18,21,2,1,1,2,2⟩,
  .marked ⟨556,346,3,138,3,138,false,false⟩,
  .marked ⟨557,347,3,139,0,139,false,false⟩,
  .marked ⟨558,348,3,139,1,139,false,false⟩,
  .marked ⟨559,349,3,139,2,139,false,false⟩,
  .marked ⟨574,364,3,143,1,143,true,false⟩,
  .marked ⟨575,365,4,143,1,1,true,true⟩,
  .marked ⟨576,366,11,48,0,47,false,false⟩,
  .marked ⟨577,367,11,48,0,48,false,false⟩,
  .marked ⟨578,368,11,48,1,48,false,false⟩,
  .marked ⟨579,369,12,48,1,1,false,true⟩]

def b52 : Array Entry := #[
  .marked ⟨580,370,3,144,3,144,false,false⟩,
  .marked ⟨581,371,3,145,0,145,false,false⟩,
  .marked ⟨582,372,3,145,1,145,false,false⟩,
  .marked ⟨583,373,3,145,2,145,false,false⟩,
  .marked ⟨602,392,18,31,12,31,false,false⟩,
  .marked ⟨603,393,8,66,8,66,false,false⟩,
  .marked ⟨604,394,3,150,3,150,false,false⟩,
  .marked ⟨605,395,3,151,0,151,false,false⟩,
  .marked ⟨606,396,3,151,1,151,false,false⟩,
  .marked ⟨607,397,3,151,2,151,false,false⟩,
  .marked ⟨608,398,3,152,0,151,false,false⟩,
  .marked ⟨609,399,3,152,0,152,false,false⟩,
  .marked ⟨610,400,3,152,1,152,true,false⟩,
  .marked ⟨611,401,4,152,1,1,true,true⟩,
  .marked ⟨628,418,3,156,3,156,false,false⟩,
  .marked ⟨629,419,3,157,0,157,false,false⟩]

def b53 : Array Entry := #[
  .marked ⟨642,432,3,160,1,160,false,false⟩,
  .marked ⟨643,433,3,160,2,160,false,false⟩,
  .marked ⟨644,434,3,161,0,160,false,false⟩,
  .marked ⟨645,435,3,161,0,161,false,false⟩,
  .marked ⟨646,436,3,161,1,161,true,false⟩,
  .marked ⟨647,437,4,161,1,1,true,true⟩,
  .marked ⟨648,438,8,72,0,71,false,false⟩,
  .marked ⟨649,439,8,72,0,72,false,false⟩,
  .marked ⟨712,502,3,177,3,177,false,false⟩,
  .marked ⟨713,503,3,178,0,178,false,false⟩,
  .marked ⟨724,514,3,180,3,180,false,false⟩,
  .marked ⟨725,515,3,181,0,181,false,false⟩,
  .marked ⟨726,516,3,181,1,181,false,false⟩,
  .marked ⟨727,517,3,181,2,181,false,false⟩,
  .marked ⟨728,518,3,182,0,181,false,false⟩,
  .marked ⟨729,519,3,182,0,182,false,false⟩]

def b54 : Array Entry := #[
  .marked ⟨730,520,3,182,1,182,true,false⟩,
  .marked ⟨731,521,4,182,1,1,true,true⟩,
  .marked ⟨760,550,3,189,3,189,false,false⟩,
  .marked ⟨761,551,3,190,0,190,false,false⟩,
  .marked ⟨762,552,3,190,1,190,false,false⟩,
  .marked ⟨763,553,3,190,2,190,false,false⟩,
  .marked ⟨764,554,3,191,0,190,false,false⟩,
  .marked ⟨765,555,3,191,0,191,false,false⟩,
  .marked ⟨766,556,3,191,1,191,true,false⟩,
  .marked ⟨767,557,4,191,1,1,true,true⟩,
  .marked ⟨832,622,3,207,3,207,false,false⟩,
  .marked ⟨833,623,3,208,0,208,false,false⟩,
  .marked ⟨834,624,3,208,1,208,false,false⟩,
  .marked ⟨835,625,3,208,2,208,false,false⟩,
  .marked ⟨836,626,3,209,0,208,false,false⟩,
  .marked ⟨837,627,3,209,0,209,false,false⟩]

def b55 : Array Entry := #[
  .marked ⟨838,628,3,209,1,209,true,false⟩,
  .marked ⟨839,629,4,209,1,1,true,false⟩,
  .marked ⟨840,630,8,93,2,93,false,false⟩,
  .marked ⟨841,631,8,93,3,93,false,false⟩,
  .marked ⟨494,254,10,44,9,44,false,false⟩,
  .marked ⟨495,255,10,45,0,44,false,false⟩,
  .marked ⟨496,256,10,45,0,45,false,false⟩,
  .marked ⟨497,257,6,70,6,70,false,false⟩,
  .hom ⟨580,340,6,34,2,1,2,1,1⟩,
  .marked ⟨581,341,6,82,6,82,false,false⟩,
  .marked ⟨610,370,6,87,0,87,false,false⟩,
  .marked ⟨611,371,6,87,1,87,true,false⟩,
  .marked ⟨612,372,7,87,1,1,true,true⟩,
  .marked ⟨613,373,12,47,1,47,true,false⟩,
  .marked ⟨614,374,13,47,1,1,true,true⟩,
  .marked ⟨615,375,13,43,12,43,false,false⟩]

def b56 : Array Entry := #[
  .marked ⟨616,376,6,87,6,87,false,false⟩,
  .marked ⟨617,377,6,88,0,88,false,false⟩,
  .marked ⟨618,378,6,88,1,88,false,false⟩,
  .marked ⟨619,379,6,88,2,88,false,false⟩,
  .marked ⟨620,380,6,88,3,88,false,false⟩,
  .marked ⟨621,381,6,88,4,88,false,false⟩,
  .marked ⟨622,382,6,89,0,87,false,false⟩,
  .marked ⟨623,383,6,89,0,88,false,false⟩,
  .marked ⟨670,430,17,39,5,1,false,false⟩,
  .marked ⟨671,431,10,60,10,60,false,false⟩,
  .marked ⟨832,592,6,119,0,117,false,false⟩,
  .marked ⟨833,593,6,119,0,118,false,false⟩,
  .marked ⟨580,310,3,144,3,144,false,false⟩,
  .marked ⟨581,311,3,145,0,145,false,false⟩,
  .marked ⟨610,340,3,152,1,152,true,false⟩,
  .marked ⟨611,341,4,152,1,1,true,true⟩]

def b57 : Array Entry := #[
  .marked ⟨612,342,7,87,1,1,true,true⟩,
  .marked ⟨613,343,13,43,13,40,false,false⟩,
  .marked ⟨614,344,13,44,0,41,false,false⟩,
  .marked ⟨615,345,10,55,9,55,false,false⟩,
  .marked ⟨616,346,3,153,3,153,false,false⟩,
  .marked ⟨617,347,3,154,0,154,false,false⟩,
  .marked ⟨618,348,3,154,1,154,false,false⟩,
  .marked ⟨619,349,3,154,2,154,false,false⟩,
  .marked ⟨620,350,3,155,0,154,false,false⟩,
  .marked ⟨621,351,3,155,0,155,false,false⟩,
  .marked ⟨622,352,3,155,1,155,true,false⟩,
  .marked ⟨623,353,4,155,1,1,true,true⟩,
  .marked ⟨832,562,3,207,3,207,false,false⟩,
  .marked ⟨833,563,3,208,0,208,false,false⟩,
  .marked ⟨610,310,6,87,0,87,false,false⟩,
  .marked ⟨611,311,6,87,1,87,true,false⟩]

def b58 : Array Entry := #[
  .marked ⟨678,378,25,26,1,26,false,false⟩,
  .marked ⟨679,379,6,96,6,96,false,false⟩,
  .marked ⟨830,530,6,118,3,118,false,false⟩,
  .marked ⟨831,531,6,118,4,118,false,false⟩,
  .marked ⟨832,532,6,118,5,118,false,false⟩,
  .marked ⟨833,533,6,118,6,118,false,false⟩,
  .marked ⟨678,348,3,169,1,169,false,false⟩,
  .marked ⟨679,349,3,169,2,169,false,false⟩,
  .marked ⟨832,502,3,207,3,207,false,false⟩,
  .marked ⟨833,503,3,208,0,208,false,false⟩,
  .marked ⟨832,472,15,52,0,51,false,false⟩,
  .marked ⟨833,473,6,118,6,118,false,false⟩,
  .marked ⟨830,440,11,75,0,4,false,false⟩,
  .marked ⟨831,441,6,118,4,118,false,false⟩,
  .marked ⟨832,442,3,207,3,207,false,false⟩,
  .marked ⟨833,443,3,208,0,208,false,false⟩]

def b59 : Array Entry := #[
  .marked ⟨864,444,23,36,0,35,false,false⟩,
  .marked ⟨865,445,16,50,14,50,false,false⟩,
  .marked ⟨866,446,16,51,0,49,false,false⟩,
  .marked ⟨867,447,16,51,0,50,false,false⟩,
  .marked ⟨868,448,16,51,0,51,false,false⟩,
  .marked ⟨869,449,10,78,10,78,false,false⟩,
  .marked ⟨896,476,27,33,1,3,true,false⟩,
  .marked ⟨897,477,22,38,22,38,false,false⟩,
  .marked ⟨898,478,22,39,0,39,false,false⟩,
  .marked ⟨899,479,22,39,1,39,false,false⟩,
  .marked ⟨910,490,8,101,0,101,false,false⟩,
  .marked ⟨911,491,8,101,1,101,true,false⟩,
  .marked ⟨912,492,9,101,1,1,true,true⟩,
  .marked ⟨913,493,10,82,10,82,false,false⟩,
  .marked ⟨974,554,12,75,0,73,false,false⟩,
  .marked ⟨975,555,12,75,0,74,false,false⟩]

def b60 : Array Entry := #[
  .marked ⟨976,556,7,121,7,121,false,false⟩,
  .marked ⟨977,557,7,122,0,122,false,false⟩,
  .marked ⟨978,558,7,122,1,122,false,false⟩,
  .marked ⟨979,559,8,122,1,1,false,true⟩,
  .marked ⟨1026,606,7,128,1,128,true,false⟩,
  .marked ⟨1027,607,8,128,1,1,true,true⟩,
  .marked ⟨1058,638,10,96,1,96,true,false⟩,
  .marked ⟨1059,639,11,96,1,1,true,true⟩,
  .marked ⟨1060,640,12,81,6,81,false,false⟩,
  .marked ⟨1061,641,12,81,7,81,false,false⟩,
  .marked ⟨1062,642,12,82,0,77,false,false⟩,
  .marked ⟨1063,643,12,82,0,78,false,false⟩,
  .marked ⟨1064,644,12,82,0,79,false,false⟩,
  .marked ⟨1065,645,10,96,8,96,false,false⟩,
  .marked ⟨1066,646,10,97,0,95,false,false⟩,
  .marked ⟨1067,647,10,97,0,96,false,false⟩]

def b61 : Array Entry := #[
  .marked ⟨1108,688,8,123,0,123,false,false⟩,
  .marked ⟨1109,689,8,123,1,123,true,false⟩,
  .marked ⟨1110,690,9,123,1,1,true,true⟩,
  .marked ⟨1111,691,7,138,6,138,false,false⟩,
  .marked ⟨1236,816,8,137,2,137,false,false⟩,
  .marked ⟨1237,817,9,137,1,2,true,false⟩,
  .marked ⟨1238,818,10,112,5,112,false,false⟩,
  .marked ⟨1239,819,10,112,6,112,false,false⟩,
  .marked ⟨1240,820,7,154,7,154,false,false⟩,
  .marked ⟨1241,821,7,155,0,155,false,false⟩,
  .marked ⟨1296,876,8,143,8,143,false,false⟩,
  .marked ⟨1297,877,8,144,0,144,false,false⟩,
  .marked ⟨1298,878,8,144,1,144,false,false⟩,
  .marked ⟨1299,879,8,144,2,144,false,false⟩,
  .marked ⟨1300,880,8,144,3,144,false,false⟩,
  .marked ⟨1301,881,8,144,4,144,false,false⟩]

def b62 : Array Entry := #[
  .marked ⟨1302,882,8,144,5,144,false,false⟩,
  .marked ⟨1303,883,7,162,6,162,false,false⟩,
  .marked ⟨1304,884,7,163,0,162,false,false⟩,
  .marked ⟨1305,885,7,163,0,163,false,false⟩,
  .marked ⟨1306,886,7,163,1,163,false,false⟩,
  .marked ⟨1307,887,7,163,2,163,false,false⟩,
  .marked ⟨1308,888,7,163,3,163,false,false⟩,
  .marked ⟨1309,889,7,163,4,163,false,false⟩,
  .marked ⟨1310,890,7,163,5,163,false,false⟩,
  .marked ⟨1311,891,7,164,0,162,false,false⟩,
  .marked ⟨1312,892,7,164,0,163,false,false⟩,
  .marked ⟨1313,893,7,164,0,164,false,false⟩,
  .marked ⟨1378,958,7,172,1,172,false,false⟩,
  .marked ⟨1379,959,7,172,2,172,false,false⟩,
  .marked ⟨1380,960,7,172,3,172,false,false⟩,
  .marked ⟨1381,961,7,172,4,172,false,false⟩]

def b63 : Array Entry := #[
  .marked ⟨1382,962,7,173,0,170,false,false⟩,
  .marked ⟨1383,963,7,173,0,171,false,false⟩,
  .marked ⟨1384,964,7,173,0,172,false,false⟩,
  .marked ⟨1385,965,7,173,0,173,false,false⟩,
  .marked ⟨1386,966,7,173,1,173,false,false⟩,
  .marked ⟨1387,967,8,173,1,1,false,true⟩,
  .marked ⟨1622,1202,12,125,0,121,false,false⟩,
  .marked ⟨1623,1203,12,125,0,122,false,false⟩,
  .marked ⟨1624,1204,12,125,0,123,false,false⟩,
  .marked ⟨1625,1205,12,125,0,124,false,false⟩,
  .marked ⟨1626,1206,12,125,0,125,false,false⟩,
  .marked ⟨1627,1207,10,147,9,147,false,false⟩,
  .marked ⟨1628,1208,10,148,0,147,false,false⟩,
  .marked ⟨1629,1209,8,180,8,180,false,false⟩,
  .marked ⟨1630,1210,8,181,0,181,false,false⟩,
  .marked ⟨1631,1211,8,181,1,181,false,false⟩]

def b64 : Array Entry := #[
  .marked ⟨1632,1212,9,181,1,1,false,true⟩,
  .marked ⟨1633,1213,10,148,4,148,false,false⟩,
  .marked ⟨1780,1360,7,222,3,222,false,false⟩,
  .marked ⟨1781,1361,7,222,4,222,false,false⟩,
  .marked ⟨1296,666,19,64,15,64,false,false⟩,
  .marked ⟨1297,667,10,117,9,117,false,false⟩,
  .marked ⟨1298,668,10,118,0,117,false,false⟩,
  .marked ⟨1299,669,10,118,0,118,false,false⟩,
  .marked ⟨1300,670,3,324,3,324,false,false⟩,
  .marked ⟨1301,671,3,325,0,325,false,false⟩,
  .marked ⟨1302,672,3,325,1,325,false,false⟩,
  .marked ⟨1303,673,3,325,2,325,false,false⟩,
  .marked ⟨1304,674,3,326,0,325,false,false⟩,
  .marked ⟨1305,675,3,326,0,326,false,false⟩,
  .marked ⟨1306,676,3,326,1,326,true,false⟩,
  .marked ⟨1307,677,4,326,1,1,true,true⟩]

def b65 : Array Entry := #[
  .marked ⟨1308,678,11,109,0,108,false,false⟩,
  .marked ⟨1309,679,11,109,0,109,false,false⟩,
  .marked ⟨1310,680,11,109,1,109,true,false⟩,
  .marked ⟨1311,681,7,163,6,163,false,false⟩,
  .marked ⟨1312,682,3,327,3,327,false,false⟩,
  .marked ⟨1313,683,3,328,0,328,false,false⟩,
  .marked ⟨1382,752,7,172,5,172,false,false⟩,
  .marked ⟨1383,753,7,172,6,172,false,false⟩,
  .marked ⟨1384,754,3,345,3,345,false,false⟩,
  .marked ⟨1385,755,3,346,0,346,false,false⟩,
  .marked ⟨1386,756,3,346,1,346,false,false⟩,
  .marked ⟨1387,757,3,346,2,346,false,false⟩,
  .marked ⟨1622,992,12,125,0,121,false,false⟩,
  .marked ⟨1623,993,12,125,0,122,false,false⟩,
  .marked ⟨1624,994,3,405,3,405,false,false⟩,
  .marked ⟨1625,995,3,406,0,406,false,false⟩]

def b66 : Array Entry := #[
  .marked ⟨1626,996,3,406,1,406,false,false⟩,
  .marked ⟨1627,997,3,406,2,406,false,false⟩,
  .marked ⟨1628,998,3,407,0,406,false,false⟩,
  .marked ⟨1629,999,3,407,0,407,false,false⟩,
  .marked ⟨1630,1000,3,407,1,407,true,false⟩,
  .marked ⟨1631,1001,4,407,1,1,true,true⟩,
  .marked ⟨1632,1002,11,135,11,135,false,false⟩,
  .marked ⟨1633,1003,11,136,0,136,false,false⟩,
  .marked ⟨1634,1004,11,136,1,136,false,false⟩,
  .marked ⟨1635,1005,11,136,2,136,false,false⟩,
  .marked ⟨1636,1006,3,408,3,408,false,false⟩,
  .marked ⟨1637,1007,3,409,0,409,false,false⟩,
  .marked ⟨1638,1008,3,409,1,409,false,false⟩,
  .marked ⟨1639,1009,3,409,2,409,false,false⟩,
  .marked ⟨2298,1248,3,574,1,574,false,false⟩,
  .marked ⟨2299,1249,3,574,2,574,false,false⟩]

def block : Nat → Array Entry
  | 0 => b0
  | 1 => b1
  | 2 => b2
  | 3 => b3
  | 4 => b4
  | 5 => b5
  | 6 => b6
  | 7 => b7
  | 8 => b8
  | 9 => b9
  | 10 => b10
  | 11 => b11
  | 12 => b12
  | 13 => b13
  | 14 => b14
  | 15 => b15
  | 16 => b16
  | 17 => b17
  | 18 => b18
  | 19 => b19
  | 20 => b20
  | 21 => b21
  | 22 => b22
  | 23 => b23
  | 24 => b24
  | 25 => b25
  | 26 => b26
  | 27 => b27
  | 28 => b28
  | 29 => b29
  | 30 => b30
  | 31 => b31
  | 32 => b32
  | 33 => b33
  | 34 => b34
  | 35 => b35
  | 36 => b36
  | 37 => b37
  | 38 => b38
  | 39 => b39
  | 40 => b40
  | 41 => b41
  | 42 => b42
  | 43 => b43
  | 44 => b44
  | 45 => b45
  | 46 => b46
  | 47 => b47
  | 48 => b48
  | 49 => b49
  | 50 => b50
  | 51 => b51
  | 52 => b52
  | 53 => b53
  | 54 => b54
  | 55 => b55
  | 56 => b56
  | 57 => b57
  | 58 => b58
  | 59 => b59
  | 60 => b60
  | 61 => b61
  | 62 => b62
  | 63 => b63
  | 64 => b64
  | 65 => b65
  | 66 => b66
  | _ => #[]

def entryAt (i : Nat) : Entry := (block (i/16))[i%16]!

def find (key : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | n+1, lo, hi =>
    if lo < hi then
      let mid := (lo+hi)/2
      let w := entryAt mid
      if (colors w-avoided w)*4096+colors w < key then find key n (mid+1) hi
      else find key n lo mid
    else lo

def lookup (g c : Nat) := find (g*4096+c) 12 0 1072

def validAt (g c : Nat) : Bool :=
  let i := lookup g c
  decide (i<1072 ∧ colors (entryAt i)=c ∧ avoided (entryAt i)+g=c)

end EricksonInterior.Residual

namespace EricksonInterior

def IndexedWitness (g c : Nat) : Prop :=
  ∃ i : Nat, i < 1072 ∧ Residual.colors (Residual.entryAt i) = c ∧
    Residual.avoided (Residual.entryAt i) + g = c

structure IndexedPoint (g : Nat) where
  color : Nat
  verified : IndexedWitness g color

structure PointGroup where
  gap : Nat
  entries : List (IndexedPoint gap)

private def pointGroup4 : PointGroup :=
  ⟨4,[
    ⟨12,0,by decide,rfl,rfl⟩,
    ⟨13,1,by decide,rfl,rfl⟩,
    ⟨14,2,by decide,rfl,rfl⟩,
    ⟨15,3,by decide,rfl,rfl⟩]⟩

private def pointGroup6 : PointGroup :=
  ⟨6,[
    ⟨15,4,by decide,rfl,rfl⟩,
    ⟨16,5,by decide,rfl,rfl⟩,
    ⟨17,6,by decide,rfl,rfl⟩,
    ⟨18,7,by decide,rfl,rfl⟩,
    ⟨19,8,by decide,rfl,rfl⟩,
    ⟨20,9,by decide,rfl,rfl⟩,
    ⟨21,10,by decide,rfl,rfl⟩,
    ⟨22,11,by decide,rfl,rfl⟩,
    ⟨23,12,by decide,rfl,rfl⟩,
    ⟨24,13,by decide,rfl,rfl⟩,
    ⟨25,14,by decide,rfl,rfl⟩,
    ⟨28,15,by decide,rfl,rfl⟩]⟩

private def pointGroup8 : PointGroup :=
  ⟨8,[
    ⟨19,16,by decide,rfl,rfl⟩,
    ⟨20,17,by decide,rfl,rfl⟩,
    ⟨21,18,by decide,rfl,rfl⟩,
    ⟨24,19,by decide,rfl,rfl⟩,
    ⟨25,20,by decide,rfl,rfl⟩]⟩

private def pointGroup10 : PointGroup :=
  ⟨10,[
    ⟨24,21,by decide,rfl,rfl⟩,
    ⟨25,22,by decide,rfl,rfl⟩,
    ⟨26,23,by decide,rfl,rfl⟩,
    ⟨27,24,by decide,rfl,rfl⟩,
    ⟨32,25,by decide,rfl,rfl⟩,
    ⟨33,26,by decide,rfl,rfl⟩]⟩

private def pointGroup12 : PointGroup :=
  ⟨12,[
    ⟨27,27,by decide,rfl,rfl⟩,
    ⟨28,28,by decide,rfl,rfl⟩,
    ⟨29,29,by decide,rfl,rfl⟩,
    ⟨30,30,by decide,rfl,rfl⟩,
    ⟨31,31,by decide,rfl,rfl⟩,
    ⟨32,32,by decide,rfl,rfl⟩,
    ⟨33,33,by decide,rfl,rfl⟩,
    ⟨34,34,by decide,rfl,rfl⟩,
    ⟨35,35,by decide,rfl,rfl⟩,
    ⟨38,36,by decide,rfl,rfl⟩,
    ⟨39,37,by decide,rfl,rfl⟩,
    ⟨40,38,by decide,rfl,rfl⟩,
    ⟨41,39,by decide,rfl,rfl⟩,
    ⟨42,40,by decide,rfl,rfl⟩,
    ⟨43,41,by decide,rfl,rfl⟩,
    ⟨44,42,by decide,rfl,rfl⟩,
    ⟨45,43,by decide,rfl,rfl⟩,
    ⟨46,44,by decide,rfl,rfl⟩,
    ⟨47,45,by decide,rfl,rfl⟩,
    ⟨48,46,by decide,rfl,rfl⟩,
    ⟨49,47,by decide,rfl,rfl⟩,
    ⟨52,48,by decide,rfl,rfl⟩,
    ⟨53,49,by decide,rfl,rfl⟩,
    ⟨54,50,by decide,rfl,rfl⟩,
    ⟨55,51,by decide,rfl,rfl⟩,
    ⟨60,52,by decide,rfl,rfl⟩,
    ⟨61,53,by decide,rfl,rfl⟩,
    ⟨62,54,by decide,rfl,rfl⟩,
    ⟨63,55,by decide,rfl,rfl⟩,
    ⟨64,56,by decide,rfl,rfl⟩,
    ⟨65,57,by decide,rfl,rfl⟩]⟩

private def pointGroup14 : PointGroup :=
  ⟨14,[
    ⟨32,58,by decide,rfl,rfl⟩,
    ⟨33,59,by decide,rfl,rfl⟩,
    ⟨38,60,by decide,rfl,rfl⟩,
    ⟨39,61,by decide,rfl,rfl⟩,
    ⟨44,62,by decide,rfl,rfl⟩,
    ⟨45,63,by decide,rfl,rfl⟩]⟩

private def pointGroup16 : PointGroup :=
  ⟨16,[
    ⟨38,64,by decide,rfl,rfl⟩,
    ⟨39,65,by decide,rfl,rfl⟩,
    ⟨44,66,by decide,rfl,rfl⟩,
    ⟨45,67,by decide,rfl,rfl⟩]⟩

private def pointGroup18 : PointGroup :=
  ⟨18,[
    ⟨39,68,by decide,rfl,rfl⟩,
    ⟨40,69,by decide,rfl,rfl⟩,
    ⟨41,70,by decide,rfl,rfl⟩,
    ⟨42,71,by decide,rfl,rfl⟩,
    ⟨43,72,by decide,rfl,rfl⟩,
    ⟨44,73,by decide,rfl,rfl⟩,
    ⟨45,74,by decide,rfl,rfl⟩,
    ⟨46,75,by decide,rfl,rfl⟩,
    ⟨47,76,by decide,rfl,rfl⟩,
    ⟨48,77,by decide,rfl,rfl⟩,
    ⟨49,78,by decide,rfl,rfl⟩,
    ⟨50,79,by decide,rfl,rfl⟩,
    ⟨51,80,by decide,rfl,rfl⟩,
    ⟨52,81,by decide,rfl,rfl⟩,
    ⟨53,82,by decide,rfl,rfl⟩,
    ⟨54,83,by decide,rfl,rfl⟩,
    ⟨55,84,by decide,rfl,rfl⟩,
    ⟨60,85,by decide,rfl,rfl⟩,
    ⟨61,86,by decide,rfl,rfl⟩,
    ⟨62,87,by decide,rfl,rfl⟩,
    ⟨63,88,by decide,rfl,rfl⟩,
    ⟨64,89,by decide,rfl,rfl⟩,
    ⟨65,90,by decide,rfl,rfl⟩,
    ⟨70,91,by decide,rfl,rfl⟩,
    ⟨71,92,by decide,rfl,rfl⟩,
    ⟨72,93,by decide,rfl,rfl⟩,
    ⟨73,94,by decide,rfl,rfl⟩,
    ⟨74,95,by decide,rfl,rfl⟩,
    ⟨75,96,by decide,rfl,rfl⟩,
    ⟨76,97,by decide,rfl,rfl⟩]⟩

private def pointGroup20 : PointGroup :=
  ⟨20,[
    ⟨43,98,by decide,rfl,rfl⟩,
    ⟨44,99,by decide,rfl,rfl⟩,
    ⟨45,100,by decide,rfl,rfl⟩]⟩

private def pointGroup24 : PointGroup :=
  ⟨24,[
    ⟨51,101,by decide,rfl,rfl⟩,
    ⟨52,102,by decide,rfl,rfl⟩,
    ⟨53,103,by decide,rfl,rfl⟩,
    ⟨54,104,by decide,rfl,rfl⟩,
    ⟨55,105,by decide,rfl,rfl⟩,
    ⟨60,106,by decide,rfl,rfl⟩,
    ⟨61,107,by decide,rfl,rfl⟩,
    ⟨62,108,by decide,rfl,rfl⟩,
    ⟨63,109,by decide,rfl,rfl⟩,
    ⟨64,110,by decide,rfl,rfl⟩,
    ⟨65,111,by decide,rfl,rfl⟩,
    ⟨70,112,by decide,rfl,rfl⟩,
    ⟨71,113,by decide,rfl,rfl⟩,
    ⟨72,114,by decide,rfl,rfl⟩,
    ⟨73,115,by decide,rfl,rfl⟩,
    ⟨74,116,by decide,rfl,rfl⟩,
    ⟨75,117,by decide,rfl,rfl⟩,
    ⟨76,118,by decide,rfl,rfl⟩,
    ⟨77,119,by decide,rfl,rfl⟩,
    ⟨82,120,by decide,rfl,rfl⟩,
    ⟨83,121,by decide,rfl,rfl⟩,
    ⟨84,122,by decide,rfl,rfl⟩,
    ⟨85,123,by decide,rfl,rfl⟩,
    ⟨102,124,by decide,rfl,rfl⟩,
    ⟨103,125,by decide,rfl,rfl⟩,
    ⟨104,126,by decide,rfl,rfl⟩,
    ⟨105,127,by decide,rfl,rfl⟩,
    ⟨106,128,by decide,rfl,rfl⟩,
    ⟨107,129,by decide,rfl,rfl⟩,
    ⟨108,130,by decide,rfl,rfl⟩,
    ⟨109,131,by decide,rfl,rfl⟩,
    ⟨110,132,by decide,rfl,rfl⟩,
    ⟨111,133,by decide,rfl,rfl⟩,
    ⟨112,134,by decide,rfl,rfl⟩,
    ⟨113,135,by decide,rfl,rfl⟩,
    ⟨114,136,by decide,rfl,rfl⟩,
    ⟨115,137,by decide,rfl,rfl⟩]⟩

private def pointGroup30 : PointGroup :=
  ⟨30,[
    ⟨63,138,by decide,rfl,rfl⟩,
    ⟨64,139,by decide,rfl,rfl⟩,
    ⟨65,140,by decide,rfl,rfl⟩,
    ⟨66,141,by decide,rfl,rfl⟩,
    ⟨67,142,by decide,rfl,rfl⟩,
    ⟨68,143,by decide,rfl,rfl⟩,
    ⟨69,144,by decide,rfl,rfl⟩,
    ⟨70,145,by decide,rfl,rfl⟩,
    ⟨71,146,by decide,rfl,rfl⟩,
    ⟨72,147,by decide,rfl,rfl⟩,
    ⟨73,148,by decide,rfl,rfl⟩,
    ⟨74,149,by decide,rfl,rfl⟩,
    ⟨75,150,by decide,rfl,rfl⟩,
    ⟨76,151,by decide,rfl,rfl⟩,
    ⟨77,152,by decide,rfl,rfl⟩,
    ⟨82,153,by decide,rfl,rfl⟩,
    ⟨83,154,by decide,rfl,rfl⟩,
    ⟨84,155,by decide,rfl,rfl⟩,
    ⟨85,156,by decide,rfl,rfl⟩,
    ⟨86,157,by decide,rfl,rfl⟩,
    ⟨87,158,by decide,rfl,rfl⟩,
    ⟨88,159,by decide,rfl,rfl⟩,
    ⟨89,160,by decide,rfl,rfl⟩,
    ⟨90,161,by decide,rfl,rfl⟩,
    ⟨91,162,by decide,rfl,rfl⟩,
    ⟨96,163,by decide,rfl,rfl⟩,
    ⟨97,164,by decide,rfl,rfl⟩,
    ⟨98,165,by decide,rfl,rfl⟩,
    ⟨99,166,by decide,rfl,rfl⟩,
    ⟨100,167,by decide,rfl,rfl⟩,
    ⟨101,168,by decide,rfl,rfl⟩,
    ⟨102,169,by decide,rfl,rfl⟩,
    ⟨103,170,by decide,rfl,rfl⟩,
    ⟨104,171,by decide,rfl,rfl⟩,
    ⟨105,172,by decide,rfl,rfl⟩,
    ⟨106,173,by decide,rfl,rfl⟩,
    ⟨107,174,by decide,rfl,rfl⟩,
    ⟨108,175,by decide,rfl,rfl⟩,
    ⟨109,176,by decide,rfl,rfl⟩,
    ⟨110,177,by decide,rfl,rfl⟩,
    ⟨111,178,by decide,rfl,rfl⟩,
    ⟨112,179,by decide,rfl,rfl⟩,
    ⟨113,180,by decide,rfl,rfl⟩,
    ⟨114,181,by decide,rfl,rfl⟩,
    ⟨115,182,by decide,rfl,rfl⟩,
    ⟨116,183,by decide,rfl,rfl⟩,
    ⟨117,184,by decide,rfl,rfl⟩,
    ⟨118,185,by decide,rfl,rfl⟩,
    ⟨119,186,by decide,rfl,rfl⟩]⟩

private def pointGroup36 : PointGroup :=
  ⟨36,[
    ⟨75,187,by decide,rfl,rfl⟩,
    ⟨76,188,by decide,rfl,rfl⟩,
    ⟨77,189,by decide,rfl,rfl⟩,
    ⟨82,190,by decide,rfl,rfl⟩,
    ⟨83,191,by decide,rfl,rfl⟩,
    ⟨84,192,by decide,rfl,rfl⟩,
    ⟨85,193,by decide,rfl,rfl⟩,
    ⟨92,194,by decide,rfl,rfl⟩,
    ⟨93,195,by decide,rfl,rfl⟩,
    ⟨94,196,by decide,rfl,rfl⟩,
    ⟨95,197,by decide,rfl,rfl⟩,
    ⟨102,198,by decide,rfl,rfl⟩,
    ⟨103,199,by decide,rfl,rfl⟩,
    ⟨104,200,by decide,rfl,rfl⟩,
    ⟨105,201,by decide,rfl,rfl⟩,
    ⟨106,202,by decide,rfl,rfl⟩,
    ⟨107,203,by decide,rfl,rfl⟩,
    ⟨108,204,by decide,rfl,rfl⟩,
    ⟨109,205,by decide,rfl,rfl⟩,
    ⟨110,206,by decide,rfl,rfl⟩,
    ⟨111,207,by decide,rfl,rfl⟩,
    ⟨112,208,by decide,rfl,rfl⟩,
    ⟨113,209,by decide,rfl,rfl⟩,
    ⟨114,210,by decide,rfl,rfl⟩,
    ⟨115,211,by decide,rfl,rfl⟩,
    ⟨140,212,by decide,rfl,rfl⟩,
    ⟨141,213,by decide,rfl,rfl⟩,
    ⟨142,214,by decide,rfl,rfl⟩,
    ⟨143,215,by decide,rfl,rfl⟩,
    ⟨166,216,by decide,rfl,rfl⟩,
    ⟨167,217,by decide,rfl,rfl⟩,
    ⟨168,218,by decide,rfl,rfl⟩,
    ⟨169,219,by decide,rfl,rfl⟩,
    ⟨170,220,by decide,rfl,rfl⟩,
    ⟨171,221,by decide,rfl,rfl⟩,
    ⟨172,222,by decide,rfl,rfl⟩,
    ⟨173,223,by decide,rfl,rfl⟩,
    ⟨174,224,by decide,rfl,rfl⟩,
    ⟨175,225,by decide,rfl,rfl⟩]⟩

private def pointGroup42 : PointGroup :=
  ⟨42,[
    ⟨92,226,by decide,rfl,rfl⟩,
    ⟨93,227,by decide,rfl,rfl⟩,
    ⟨94,228,by decide,rfl,rfl⟩,
    ⟨95,229,by decide,rfl,rfl⟩,
    ⟨102,230,by decide,rfl,rfl⟩,
    ⟨103,231,by decide,rfl,rfl⟩,
    ⟨104,232,by decide,rfl,rfl⟩,
    ⟨105,233,by decide,rfl,rfl⟩,
    ⟨106,234,by decide,rfl,rfl⟩,
    ⟨107,235,by decide,rfl,rfl⟩,
    ⟨108,236,by decide,rfl,rfl⟩,
    ⟨109,237,by decide,rfl,rfl⟩,
    ⟨110,238,by decide,rfl,rfl⟩,
    ⟨111,239,by decide,rfl,rfl⟩,
    ⟨112,240,by decide,rfl,rfl⟩,
    ⟨113,241,by decide,rfl,rfl⟩,
    ⟨114,242,by decide,rfl,rfl⟩,
    ⟨115,243,by decide,rfl,rfl⟩,
    ⟨134,244,by decide,rfl,rfl⟩,
    ⟨135,245,by decide,rfl,rfl⟩,
    ⟨136,246,by decide,rfl,rfl⟩,
    ⟨137,247,by decide,rfl,rfl⟩,
    ⟨138,248,by decide,rfl,rfl⟩,
    ⟨139,249,by decide,rfl,rfl⟩,
    ⟨140,250,by decide,rfl,rfl⟩,
    ⟨141,251,by decide,rfl,rfl⟩,
    ⟨142,252,by decide,rfl,rfl⟩,
    ⟨143,253,by decide,rfl,rfl⟩,
    ⟨166,254,by decide,rfl,rfl⟩,
    ⟨167,255,by decide,rfl,rfl⟩,
    ⟨168,256,by decide,rfl,rfl⟩,
    ⟨169,257,by decide,rfl,rfl⟩]⟩

private def pointGroup48 : PointGroup :=
  ⟨48,[
    ⟨102,258,by decide,rfl,rfl⟩,
    ⟨103,259,by decide,rfl,rfl⟩,
    ⟨104,260,by decide,rfl,rfl⟩,
    ⟨105,261,by decide,rfl,rfl⟩,
    ⟨106,262,by decide,rfl,rfl⟩,
    ⟨107,263,by decide,rfl,rfl⟩,
    ⟨108,264,by decide,rfl,rfl⟩,
    ⟨109,265,by decide,rfl,rfl⟩,
    ⟨110,266,by decide,rfl,rfl⟩,
    ⟨111,267,by decide,rfl,rfl⟩,
    ⟨112,268,by decide,rfl,rfl⟩,
    ⟨113,269,by decide,rfl,rfl⟩,
    ⟨114,270,by decide,rfl,rfl⟩,
    ⟨115,271,by decide,rfl,rfl⟩,
    ⟨134,272,by decide,rfl,rfl⟩,
    ⟨135,273,by decide,rfl,rfl⟩,
    ⟨136,274,by decide,rfl,rfl⟩,
    ⟨137,275,by decide,rfl,rfl⟩,
    ⟨138,276,by decide,rfl,rfl⟩,
    ⟨139,277,by decide,rfl,rfl⟩,
    ⟨140,278,by decide,rfl,rfl⟩,
    ⟨141,279,by decide,rfl,rfl⟩,
    ⟨142,280,by decide,rfl,rfl⟩,
    ⟨143,281,by decide,rfl,rfl⟩,
    ⟨144,282,by decide,rfl,rfl⟩,
    ⟨145,283,by decide,rfl,rfl⟩,
    ⟨170,284,by decide,rfl,rfl⟩,
    ⟨171,285,by decide,rfl,rfl⟩,
    ⟨172,286,by decide,rfl,rfl⟩,
    ⟨173,287,by decide,rfl,rfl⟩,
    ⟨174,288,by decide,rfl,rfl⟩,
    ⟨175,289,by decide,rfl,rfl⟩,
    ⟨198,290,by decide,rfl,rfl⟩,
    ⟨199,291,by decide,rfl,rfl⟩,
    ⟨200,292,by decide,rfl,rfl⟩,
    ⟨201,293,by decide,rfl,rfl⟩,
    ⟨202,294,by decide,rfl,rfl⟩,
    ⟨203,295,by decide,rfl,rfl⟩,
    ⟨204,296,by decide,rfl,rfl⟩,
    ⟨205,297,by decide,rfl,rfl⟩,
    ⟨230,298,by decide,rfl,rfl⟩,
    ⟨231,299,by decide,rfl,rfl⟩,
    ⟨232,300,by decide,rfl,rfl⟩,
    ⟨233,301,by decide,rfl,rfl⟩,
    ⟨234,302,by decide,rfl,rfl⟩,
    ⟨235,303,by decide,rfl,rfl⟩]⟩

private def pointGroup54 : PointGroup :=
  ⟨54,[
    ⟨111,304,by decide,rfl,rfl⟩,
    ⟨112,305,by decide,rfl,rfl⟩,
    ⟨113,306,by decide,rfl,rfl⟩,
    ⟨114,307,by decide,rfl,rfl⟩,
    ⟨115,308,by decide,rfl,rfl⟩,
    ⟨140,309,by decide,rfl,rfl⟩,
    ⟨141,310,by decide,rfl,rfl⟩,
    ⟨142,311,by decide,rfl,rfl⟩,
    ⟨143,312,by decide,rfl,rfl⟩,
    ⟨170,313,by decide,rfl,rfl⟩,
    ⟨171,314,by decide,rfl,rfl⟩,
    ⟨172,315,by decide,rfl,rfl⟩,
    ⟨173,316,by decide,rfl,rfl⟩,
    ⟨174,317,by decide,rfl,rfl⟩,
    ⟨175,318,by decide,rfl,rfl⟩,
    ⟨198,319,by decide,rfl,rfl⟩,
    ⟨199,320,by decide,rfl,rfl⟩,
    ⟨200,321,by decide,rfl,rfl⟩,
    ⟨201,322,by decide,rfl,rfl⟩,
    ⟨202,323,by decide,rfl,rfl⟩,
    ⟨203,324,by decide,rfl,rfl⟩]⟩

private def pointGroup60 : PointGroup :=
  ⟨60,[
    ⟨126,325,by decide,rfl,rfl⟩,
    ⟨127,326,by decide,rfl,rfl⟩,
    ⟨128,327,by decide,rfl,rfl⟩,
    ⟨129,328,by decide,rfl,rfl⟩,
    ⟨130,329,by decide,rfl,rfl⟩,
    ⟨131,330,by decide,rfl,rfl⟩,
    ⟨132,331,by decide,rfl,rfl⟩,
    ⟨133,332,by decide,rfl,rfl⟩,
    ⟨140,333,by decide,rfl,rfl⟩,
    ⟨141,334,by decide,rfl,rfl⟩,
    ⟨142,335,by decide,rfl,rfl⟩,
    ⟨143,336,by decide,rfl,rfl⟩,
    ⟨148,337,by decide,rfl,rfl⟩,
    ⟨149,338,by decide,rfl,rfl⟩,
    ⟨150,339,by decide,rfl,rfl⟩,
    ⟨151,340,by decide,rfl,rfl⟩,
    ⟨152,341,by decide,rfl,rfl⟩,
    ⟨153,342,by decide,rfl,rfl⟩,
    ⟨154,343,by decide,rfl,rfl⟩,
    ⟨155,344,by decide,rfl,rfl⟩,
    ⟨156,345,by decide,rfl,rfl⟩,
    ⟨157,346,by decide,rfl,rfl⟩,
    ⟨158,347,by decide,rfl,rfl⟩,
    ⟨159,348,by decide,rfl,rfl⟩,
    ⟨160,349,by decide,rfl,rfl⟩,
    ⟨161,350,by decide,rfl,rfl⟩,
    ⟨174,351,by decide,rfl,rfl⟩,
    ⟨175,352,by decide,rfl,rfl⟩,
    ⟨176,353,by decide,rfl,rfl⟩,
    ⟨177,354,by decide,rfl,rfl⟩,
    ⟨178,355,by decide,rfl,rfl⟩,
    ⟨179,356,by decide,rfl,rfl⟩,
    ⟨180,357,by decide,rfl,rfl⟩,
    ⟨181,358,by decide,rfl,rfl⟩,
    ⟨182,359,by decide,rfl,rfl⟩,
    ⟨183,360,by decide,rfl,rfl⟩,
    ⟨184,361,by decide,rfl,rfl⟩,
    ⟨185,362,by decide,rfl,rfl⟩,
    ⟨186,363,by decide,rfl,rfl⟩,
    ⟨187,364,by decide,rfl,rfl⟩,
    ⟨194,365,by decide,rfl,rfl⟩,
    ⟨195,366,by decide,rfl,rfl⟩,
    ⟨196,367,by decide,rfl,rfl⟩,
    ⟨197,368,by decide,rfl,rfl⟩,
    ⟨198,369,by decide,rfl,rfl⟩,
    ⟨199,370,by decide,rfl,rfl⟩,
    ⟨200,371,by decide,rfl,rfl⟩,
    ⟨201,372,by decide,rfl,rfl⟩,
    ⟨202,373,by decide,rfl,rfl⟩,
    ⟨203,374,by decide,rfl,rfl⟩,
    ⟨216,375,by decide,rfl,rfl⟩,
    ⟨217,376,by decide,rfl,rfl⟩,
    ⟨228,377,by decide,rfl,rfl⟩,
    ⟨229,378,by decide,rfl,rfl⟩,
    ⟨230,379,by decide,rfl,rfl⟩,
    ⟨231,380,by decide,rfl,rfl⟩,
    ⟨232,381,by decide,rfl,rfl⟩,
    ⟨233,382,by decide,rfl,rfl⟩,
    ⟨234,383,by decide,rfl,rfl⟩,
    ⟨235,384,by decide,rfl,rfl⟩,
    ⟨236,385,by decide,rfl,rfl⟩,
    ⟨237,386,by decide,rfl,rfl⟩,
    ⟨238,387,by decide,rfl,rfl⟩,
    ⟨239,388,by decide,rfl,rfl⟩,
    ⟨240,389,by decide,rfl,rfl⟩,
    ⟨241,390,by decide,rfl,rfl⟩,
    ⟨242,391,by decide,rfl,rfl⟩,
    ⟨243,392,by decide,rfl,rfl⟩,
    ⟨244,393,by decide,rfl,rfl⟩,
    ⟨245,394,by decide,rfl,rfl⟩,
    ⟨246,395,by decide,rfl,rfl⟩,
    ⟨247,396,by decide,rfl,rfl⟩,
    ⟨248,397,by decide,rfl,rfl⟩,
    ⟨249,398,by decide,rfl,rfl⟩,
    ⟨250,399,by decide,rfl,rfl⟩,
    ⟨251,400,by decide,rfl,rfl⟩,
    ⟨252,401,by decide,rfl,rfl⟩,
    ⟨253,402,by decide,rfl,rfl⟩,
    ⟨272,403,by decide,rfl,rfl⟩,
    ⟨273,404,by decide,rfl,rfl⟩,
    ⟨274,405,by decide,rfl,rfl⟩,
    ⟨275,406,by decide,rfl,rfl⟩,
    ⟨276,407,by decide,rfl,rfl⟩,
    ⟨277,408,by decide,rfl,rfl⟩,
    ⟨278,409,by decide,rfl,rfl⟩,
    ⟨279,410,by decide,rfl,rfl⟩,
    ⟨280,411,by decide,rfl,rfl⟩,
    ⟨281,412,by decide,rfl,rfl⟩,
    ⟨282,413,by decide,rfl,rfl⟩,
    ⟨283,414,by decide,rfl,rfl⟩,
    ⟨284,415,by decide,rfl,rfl⟩,
    ⟨285,416,by decide,rfl,rfl⟩,
    ⟨286,417,by decide,rfl,rfl⟩,
    ⟨287,418,by decide,rfl,rfl⟩,
    ⟨316,419,by decide,rfl,rfl⟩,
    ⟨317,420,by decide,rfl,rfl⟩,
    ⟨318,421,by decide,rfl,rfl⟩,
    ⟨319,422,by decide,rfl,rfl⟩,
    ⟨320,423,by decide,rfl,rfl⟩,
    ⟨321,424,by decide,rfl,rfl⟩,
    ⟨322,425,by decide,rfl,rfl⟩,
    ⟨323,426,by decide,rfl,rfl⟩,
    ⟨360,427,by decide,rfl,rfl⟩,
    ⟨361,428,by decide,rfl,rfl⟩,
    ⟨362,429,by decide,rfl,rfl⟩,
    ⟨363,430,by decide,rfl,rfl⟩,
    ⟨364,431,by decide,rfl,rfl⟩,
    ⟨365,432,by decide,rfl,rfl⟩,
    ⟨366,433,by decide,rfl,rfl⟩,
    ⟨367,434,by decide,rfl,rfl⟩,
    ⟨368,435,by decide,rfl,rfl⟩,
    ⟨369,436,by decide,rfl,rfl⟩,
    ⟨370,437,by decide,rfl,rfl⟩,
    ⟨371,438,by decide,rfl,rfl⟩,
    ⟨390,439,by decide,rfl,rfl⟩,
    ⟨391,440,by decide,rfl,rfl⟩,
    ⟨400,441,by decide,rfl,rfl⟩,
    ⟨401,442,by decide,rfl,rfl⟩,
    ⟨402,443,by decide,rfl,rfl⟩,
    ⟨403,444,by decide,rfl,rfl⟩,
    ⟨404,445,by decide,rfl,rfl⟩,
    ⟨405,446,by decide,rfl,rfl⟩,
    ⟨406,447,by decide,rfl,rfl⟩,
    ⟨407,448,by decide,rfl,rfl⟩]⟩

private def pointGroup66 : PointGroup :=
  ⟨66,[
    ⟨140,449,by decide,rfl,rfl⟩,
    ⟨141,450,by decide,rfl,rfl⟩,
    ⟨142,451,by decide,rfl,rfl⟩,
    ⟨143,452,by decide,rfl,rfl⟩,
    ⟨144,453,by decide,rfl,rfl⟩,
    ⟨145,454,by decide,rfl,rfl⟩,
    ⟨166,455,by decide,rfl,rfl⟩,
    ⟨167,456,by decide,rfl,rfl⟩,
    ⟨168,457,by decide,rfl,rfl⟩,
    ⟨169,458,by decide,rfl,rfl⟩,
    ⟨174,459,by decide,rfl,rfl⟩,
    ⟨175,460,by decide,rfl,rfl⟩,
    ⟨198,461,by decide,rfl,rfl⟩,
    ⟨199,462,by decide,rfl,rfl⟩,
    ⟨200,463,by decide,rfl,rfl⟩,
    ⟨201,464,by decide,rfl,rfl⟩,
    ⟨202,465,by decide,rfl,rfl⟩,
    ⟨203,466,by decide,rfl,rfl⟩,
    ⟨230,467,by decide,rfl,rfl⟩,
    ⟨231,468,by decide,rfl,rfl⟩,
    ⟨232,469,by decide,rfl,rfl⟩,
    ⟨233,470,by decide,rfl,rfl⟩,
    ⟨234,471,by decide,rfl,rfl⟩,
    ⟨235,472,by decide,rfl,rfl⟩]⟩

private def pointGroup72 : PointGroup :=
  ⟨72,[
    ⟨174,473,by decide,rfl,rfl⟩,
    ⟨175,474,by decide,rfl,rfl⟩,
    ⟨198,475,by decide,rfl,rfl⟩,
    ⟨199,476,by decide,rfl,rfl⟩,
    ⟨200,477,by decide,rfl,rfl⟩,
    ⟨201,478,by decide,rfl,rfl⟩,
    ⟨202,479,by decide,rfl,rfl⟩,
    ⟨203,480,by decide,rfl,rfl⟩,
    ⟨230,481,by decide,rfl,rfl⟩,
    ⟨231,482,by decide,rfl,rfl⟩,
    ⟨232,483,by decide,rfl,rfl⟩,
    ⟨233,484,by decide,rfl,rfl⟩,
    ⟨234,485,by decide,rfl,rfl⟩,
    ⟨235,486,by decide,rfl,rfl⟩,
    ⟨294,487,by decide,rfl,rfl⟩,
    ⟨295,488,by decide,rfl,rfl⟩]⟩

private def pointGroup78 : PointGroup :=
  ⟨78,[
    ⟨170,489,by decide,rfl,rfl⟩,
    ⟨171,490,by decide,rfl,rfl⟩,
    ⟨172,491,by decide,rfl,rfl⟩,
    ⟨173,492,by decide,rfl,rfl⟩,
    ⟨174,493,by decide,rfl,rfl⟩,
    ⟨175,494,by decide,rfl,rfl⟩,
    ⟨198,495,by decide,rfl,rfl⟩,
    ⟨199,496,by decide,rfl,rfl⟩,
    ⟨200,497,by decide,rfl,rfl⟩,
    ⟨201,498,by decide,rfl,rfl⟩,
    ⟨202,499,by decide,rfl,rfl⟩,
    ⟨203,500,by decide,rfl,rfl⟩,
    ⟨204,501,by decide,rfl,rfl⟩,
    ⟨205,502,by decide,rfl,rfl⟩,
    ⟨230,503,by decide,rfl,rfl⟩,
    ⟨231,504,by decide,rfl,rfl⟩,
    ⟨232,505,by decide,rfl,rfl⟩,
    ⟨233,506,by decide,rfl,rfl⟩,
    ⟨234,507,by decide,rfl,rfl⟩,
    ⟨235,508,by decide,rfl,rfl⟩]⟩

private def pointGroup84 : PointGroup :=
  ⟨84,[
    ⟨171,509,by decide,rfl,rfl⟩,
    ⟨172,510,by decide,rfl,rfl⟩,
    ⟨173,511,by decide,rfl,rfl⟩,
    ⟨174,512,by decide,rfl,rfl⟩,
    ⟨175,513,by decide,rfl,rfl⟩,
    ⟨198,514,by decide,rfl,rfl⟩,
    ⟨199,515,by decide,rfl,rfl⟩,
    ⟨200,516,by decide,rfl,rfl⟩,
    ⟨201,517,by decide,rfl,rfl⟩,
    ⟨202,518,by decide,rfl,rfl⟩,
    ⟨203,519,by decide,rfl,rfl⟩,
    ⟨204,520,by decide,rfl,rfl⟩,
    ⟨205,521,by decide,rfl,rfl⟩,
    ⟨230,522,by decide,rfl,rfl⟩,
    ⟨231,523,by decide,rfl,rfl⟩,
    ⟨232,524,by decide,rfl,rfl⟩,
    ⟨233,525,by decide,rfl,rfl⟩,
    ⟨234,526,by decide,rfl,rfl⟩,
    ⟨235,527,by decide,rfl,rfl⟩,
    ⟨262,528,by decide,rfl,rfl⟩,
    ⟨263,529,by decide,rfl,rfl⟩,
    ⟨264,530,by decide,rfl,rfl⟩,
    ⟨265,531,by decide,rfl,rfl⟩,
    ⟨294,532,by decide,rfl,rfl⟩,
    ⟨295,533,by decide,rfl,rfl⟩]⟩

private def pointGroup90 : PointGroup :=
  ⟨90,[
    ⟨183,534,by decide,rfl,rfl⟩,
    ⟨184,535,by decide,rfl,rfl⟩,
    ⟨185,536,by decide,rfl,rfl⟩,
    ⟨186,537,by decide,rfl,rfl⟩,
    ⟨187,538,by decide,rfl,rfl⟩,
    ⟨194,539,by decide,rfl,rfl⟩,
    ⟨195,540,by decide,rfl,rfl⟩,
    ⟨196,541,by decide,rfl,rfl⟩,
    ⟨197,542,by decide,rfl,rfl⟩,
    ⟨198,543,by decide,rfl,rfl⟩,
    ⟨199,544,by decide,rfl,rfl⟩,
    ⟨200,545,by decide,rfl,rfl⟩,
    ⟨201,546,by decide,rfl,rfl⟩,
    ⟨202,547,by decide,rfl,rfl⟩,
    ⟨203,548,by decide,rfl,rfl⟩,
    ⟨214,549,by decide,rfl,rfl⟩,
    ⟨215,550,by decide,rfl,rfl⟩,
    ⟨216,551,by decide,rfl,rfl⟩,
    ⟨217,552,by decide,rfl,rfl⟩,
    ⟨228,553,by decide,rfl,rfl⟩,
    ⟨229,554,by decide,rfl,rfl⟩,
    ⟨230,555,by decide,rfl,rfl⟩,
    ⟨231,556,by decide,rfl,rfl⟩,
    ⟨232,557,by decide,rfl,rfl⟩,
    ⟨233,558,by decide,rfl,rfl⟩,
    ⟨234,559,by decide,rfl,rfl⟩,
    ⟨235,560,by decide,rfl,rfl⟩,
    ⟨236,561,by decide,rfl,rfl⟩,
    ⟨237,562,by decide,rfl,rfl⟩,
    ⟨238,563,by decide,rfl,rfl⟩,
    ⟨239,564,by decide,rfl,rfl⟩,
    ⟨240,565,by decide,rfl,rfl⟩,
    ⟨241,566,by decide,rfl,rfl⟩,
    ⟨242,567,by decide,rfl,rfl⟩,
    ⟨243,568,by decide,rfl,rfl⟩,
    ⟨244,569,by decide,rfl,rfl⟩,
    ⟨245,570,by decide,rfl,rfl⟩,
    ⟨246,571,by decide,rfl,rfl⟩,
    ⟨247,572,by decide,rfl,rfl⟩,
    ⟨272,573,by decide,rfl,rfl⟩,
    ⟨273,574,by decide,rfl,rfl⟩,
    ⟨274,575,by decide,rfl,rfl⟩,
    ⟨275,576,by decide,rfl,rfl⟩,
    ⟨276,577,by decide,rfl,rfl⟩,
    ⟨277,578,by decide,rfl,rfl⟩,
    ⟨278,579,by decide,rfl,rfl⟩,
    ⟨279,580,by decide,rfl,rfl⟩,
    ⟨280,581,by decide,rfl,rfl⟩,
    ⟨281,582,by decide,rfl,rfl⟩,
    ⟨282,583,by decide,rfl,rfl⟩,
    ⟨283,584,by decide,rfl,rfl⟩,
    ⟨284,585,by decide,rfl,rfl⟩,
    ⟨285,586,by decide,rfl,rfl⟩,
    ⟨286,587,by decide,rfl,rfl⟩,
    ⟨287,588,by decide,rfl,rfl⟩,
    ⟨316,589,by decide,rfl,rfl⟩,
    ⟨317,590,by decide,rfl,rfl⟩,
    ⟨318,591,by decide,rfl,rfl⟩,
    ⟨319,592,by decide,rfl,rfl⟩,
    ⟨360,593,by decide,rfl,rfl⟩,
    ⟨361,594,by decide,rfl,rfl⟩]⟩

private def pointGroup96 : PointGroup :=
  ⟨96,[
    ⟨198,595,by decide,rfl,rfl⟩,
    ⟨199,596,by decide,rfl,rfl⟩,
    ⟨200,597,by decide,rfl,rfl⟩,
    ⟨201,598,by decide,rfl,rfl⟩,
    ⟨202,599,by decide,rfl,rfl⟩,
    ⟨203,600,by decide,rfl,rfl⟩,
    ⟨230,601,by decide,rfl,rfl⟩,
    ⟨231,602,by decide,rfl,rfl⟩,
    ⟨232,603,by decide,rfl,rfl⟩,
    ⟨233,604,by decide,rfl,rfl⟩,
    ⟨234,605,by decide,rfl,rfl⟩,
    ⟨235,606,by decide,rfl,rfl⟩]⟩

private def pointGroup102 : PointGroup :=
  ⟨102,[
    ⟨230,607,by decide,rfl,rfl⟩,
    ⟨231,608,by decide,rfl,rfl⟩,
    ⟨232,609,by decide,rfl,rfl⟩,
    ⟨233,610,by decide,rfl,rfl⟩,
    ⟨234,611,by decide,rfl,rfl⟩,
    ⟨235,612,by decide,rfl,rfl⟩,
    ⟨294,613,by decide,rfl,rfl⟩,
    ⟨295,614,by decide,rfl,rfl⟩]⟩

private def pointGroup108 : PointGroup :=
  ⟨108,[
    ⟨230,615,by decide,rfl,rfl⟩,
    ⟨231,616,by decide,rfl,rfl⟩,
    ⟨232,617,by decide,rfl,rfl⟩,
    ⟨233,618,by decide,rfl,rfl⟩,
    ⟨234,619,by decide,rfl,rfl⟩,
    ⟨235,620,by decide,rfl,rfl⟩]⟩

private def pointGroup114 : PointGroup :=
  ⟨114,[
    ⟨231,621,by decide,rfl,rfl⟩,
    ⟨232,622,by decide,rfl,rfl⟩,
    ⟨233,623,by decide,rfl,rfl⟩,
    ⟨234,624,by decide,rfl,rfl⟩,
    ⟨235,625,by decide,rfl,rfl⟩,
    ⟨262,626,by decide,rfl,rfl⟩,
    ⟨263,627,by decide,rfl,rfl⟩,
    ⟨264,628,by decide,rfl,rfl⟩,
    ⟨265,629,by decide,rfl,rfl⟩]⟩

private def pointGroup120 : PointGroup :=
  ⟨120,[
    ⟨243,630,by decide,rfl,rfl⟩,
    ⟨244,631,by decide,rfl,rfl⟩,
    ⟨245,632,by decide,rfl,rfl⟩,
    ⟨246,633,by decide,rfl,rfl⟩,
    ⟨247,634,by decide,rfl,rfl⟩,
    ⟨254,635,by decide,rfl,rfl⟩,
    ⟨255,636,by decide,rfl,rfl⟩,
    ⟨256,637,by decide,rfl,rfl⟩,
    ⟨257,638,by decide,rfl,rfl⟩,
    ⟨258,639,by decide,rfl,rfl⟩,
    ⟨259,640,by decide,rfl,rfl⟩,
    ⟨272,641,by decide,rfl,rfl⟩,
    ⟨273,642,by decide,rfl,rfl⟩,
    ⟨274,643,by decide,rfl,rfl⟩,
    ⟨275,644,by decide,rfl,rfl⟩,
    ⟨276,645,by decide,rfl,rfl⟩,
    ⟨277,646,by decide,rfl,rfl⟩,
    ⟨278,647,by decide,rfl,rfl⟩,
    ⟨279,648,by decide,rfl,rfl⟩,
    ⟨280,649,by decide,rfl,rfl⟩,
    ⟨281,650,by decide,rfl,rfl⟩,
    ⟨282,651,by decide,rfl,rfl⟩,
    ⟨283,652,by decide,rfl,rfl⟩,
    ⟨284,653,by decide,rfl,rfl⟩,
    ⟨285,654,by decide,rfl,rfl⟩,
    ⟨286,655,by decide,rfl,rfl⟩,
    ⟨287,656,by decide,rfl,rfl⟩,
    ⟨316,657,by decide,rfl,rfl⟩,
    ⟨317,658,by decide,rfl,rfl⟩,
    ⟨318,659,by decide,rfl,rfl⟩,
    ⟨319,660,by decide,rfl,rfl⟩,
    ⟨360,661,by decide,rfl,rfl⟩,
    ⟨361,662,by decide,rfl,rfl⟩,
    ⟨368,663,by decide,rfl,rfl⟩,
    ⟨369,664,by decide,rfl,rfl⟩,
    ⟨370,665,by decide,rfl,rfl⟩,
    ⟨371,666,by decide,rfl,rfl⟩,
    ⟨390,667,by decide,rfl,rfl⟩,
    ⟨391,668,by decide,rfl,rfl⟩,
    ⟨400,669,by decide,rfl,rfl⟩,
    ⟨401,670,by decide,rfl,rfl⟩,
    ⟨402,671,by decide,rfl,rfl⟩,
    ⟨403,672,by decide,rfl,rfl⟩,
    ⟨448,673,by decide,rfl,rfl⟩,
    ⟨449,674,by decide,rfl,rfl⟩,
    ⟨450,675,by decide,rfl,rfl⟩,
    ⟨451,676,by decide,rfl,rfl⟩,
    ⟨466,677,by decide,rfl,rfl⟩,
    ⟨467,678,by decide,rfl,rfl⟩,
    ⟨468,679,by decide,rfl,rfl⟩,
    ⟨469,680,by decide,rfl,rfl⟩,
    ⟨538,681,by decide,rfl,rfl⟩,
    ⟨539,682,by decide,rfl,rfl⟩,
    ⟨580,683,by decide,rfl,rfl⟩,
    ⟨581,684,by decide,rfl,rfl⟩,
    ⟨610,685,by decide,rfl,rfl⟩,
    ⟨611,686,by decide,rfl,rfl⟩,
    ⟨830,687,by decide,rfl,rfl⟩,
    ⟨831,688,by decide,rfl,rfl⟩,
    ⟨832,689,by decide,rfl,rfl⟩,
    ⟨833,690,by decide,rfl,rfl⟩]⟩

private def pointGroup126 : PointGroup :=
  ⟨126,[
    ⟨262,691,by decide,rfl,rfl⟩,
    ⟨263,692,by decide,rfl,rfl⟩,
    ⟨264,693,by decide,rfl,rfl⟩,
    ⟨265,694,by decide,rfl,rfl⟩]⟩

private def pointGroup150 : PointGroup :=
  ⟨150,[
    ⟨316,695,by decide,rfl,rfl⟩,
    ⟨317,696,by decide,rfl,rfl⟩,
    ⟨318,697,by decide,rfl,rfl⟩,
    ⟨319,698,by decide,rfl,rfl⟩,
    ⟨360,699,by decide,rfl,rfl⟩,
    ⟨361,700,by decide,rfl,rfl⟩,
    ⟨368,701,by decide,rfl,rfl⟩,
    ⟨369,702,by decide,rfl,rfl⟩,
    ⟨370,703,by decide,rfl,rfl⟩,
    ⟨371,704,by decide,rfl,rfl⟩,
    ⟨390,705,by decide,rfl,rfl⟩,
    ⟨391,706,by decide,rfl,rfl⟩,
    ⟨400,707,by decide,rfl,rfl⟩,
    ⟨401,708,by decide,rfl,rfl⟩,
    ⟨402,709,by decide,rfl,rfl⟩,
    ⟨403,710,by decide,rfl,rfl⟩,
    ⟨404,711,by decide,rfl,rfl⟩,
    ⟨405,712,by decide,rfl,rfl⟩,
    ⟨406,713,by decide,rfl,rfl⟩,
    ⟨407,714,by decide,rfl,rfl⟩,
    ⟨448,715,by decide,rfl,rfl⟩,
    ⟨449,716,by decide,rfl,rfl⟩,
    ⟨450,717,by decide,rfl,rfl⟩,
    ⟨451,718,by decide,rfl,rfl⟩,
    ⟨452,719,by decide,rfl,rfl⟩,
    ⟨453,720,by decide,rfl,rfl⟩,
    ⟨454,721,by decide,rfl,rfl⟩,
    ⟨455,722,by decide,rfl,rfl⟩,
    ⟨456,723,by decide,rfl,rfl⟩,
    ⟨457,724,by decide,rfl,rfl⟩,
    ⟨458,725,by decide,rfl,rfl⟩,
    ⟨459,726,by decide,rfl,rfl⟩,
    ⟨460,727,by decide,rfl,rfl⟩,
    ⟨461,728,by decide,rfl,rfl⟩,
    ⟨462,729,by decide,rfl,rfl⟩,
    ⟨463,730,by decide,rfl,rfl⟩,
    ⟨464,731,by decide,rfl,rfl⟩,
    ⟨465,732,by decide,rfl,rfl⟩,
    ⟨466,733,by decide,rfl,rfl⟩,
    ⟨467,734,by decide,rfl,rfl⟩,
    ⟨468,735,by decide,rfl,rfl⟩,
    ⟨469,736,by decide,rfl,rfl⟩,
    ⟨494,737,by decide,rfl,rfl⟩,
    ⟨495,738,by decide,rfl,rfl⟩,
    ⟨496,739,by decide,rfl,rfl⟩,
    ⟨497,740,by decide,rfl,rfl⟩,
    ⟨580,741,by decide,rfl,rfl⟩,
    ⟨581,742,by decide,rfl,rfl⟩]⟩

private def pointGroup180 : PointGroup :=
  ⟨180,[
    ⟨368,743,by decide,rfl,rfl⟩,
    ⟨369,744,by decide,rfl,rfl⟩,
    ⟨370,745,by decide,rfl,rfl⟩,
    ⟨371,746,by decide,rfl,rfl⟩,
    ⟨390,747,by decide,rfl,rfl⟩,
    ⟨391,748,by decide,rfl,rfl⟩,
    ⟨400,749,by decide,rfl,rfl⟩,
    ⟨401,750,by decide,rfl,rfl⟩,
    ⟨402,751,by decide,rfl,rfl⟩,
    ⟨403,752,by decide,rfl,rfl⟩,
    ⟨448,753,by decide,rfl,rfl⟩,
    ⟨449,754,by decide,rfl,rfl⟩,
    ⟨450,755,by decide,rfl,rfl⟩,
    ⟨451,756,by decide,rfl,rfl⟩,
    ⟨466,757,by decide,rfl,rfl⟩,
    ⟨467,758,by decide,rfl,rfl⟩,
    ⟨468,759,by decide,rfl,rfl⟩,
    ⟨469,760,by decide,rfl,rfl⟩,
    ⟨492,761,by decide,rfl,rfl⟩,
    ⟨493,762,by decide,rfl,rfl⟩,
    ⟨580,763,by decide,rfl,rfl⟩,
    ⟨581,764,by decide,rfl,rfl⟩,
    ⟨610,765,by decide,rfl,rfl⟩,
    ⟨611,766,by decide,rfl,rfl⟩,
    ⟨830,767,by decide,rfl,rfl⟩,
    ⟨831,768,by decide,rfl,rfl⟩,
    ⟨832,769,by decide,rfl,rfl⟩,
    ⟨833,770,by decide,rfl,rfl⟩]⟩

private def pointGroup210 : PointGroup :=
  ⟨210,[
    ⟨423,771,by decide,rfl,rfl⟩,
    ⟨424,772,by decide,rfl,rfl⟩,
    ⟨425,773,by decide,rfl,rfl⟩,
    ⟨426,774,by decide,rfl,rfl⟩,
    ⟨427,775,by decide,rfl,rfl⟩,
    ⟨428,776,by decide,rfl,rfl⟩,
    ⟨429,777,by decide,rfl,rfl⟩,
    ⟨430,778,by decide,rfl,rfl⟩,
    ⟨431,779,by decide,rfl,rfl⟩,
    ⟨432,780,by decide,rfl,rfl⟩,
    ⟨433,781,by decide,rfl,rfl⟩,
    ⟨434,782,by decide,rfl,rfl⟩,
    ⟨435,783,by decide,rfl,rfl⟩,
    ⟨436,784,by decide,rfl,rfl⟩,
    ⟨437,785,by decide,rfl,rfl⟩,
    ⟨446,786,by decide,rfl,rfl⟩,
    ⟨447,787,by decide,rfl,rfl⟩,
    ⟨448,788,by decide,rfl,rfl⟩,
    ⟨449,789,by decide,rfl,rfl⟩,
    ⟨450,790,by decide,rfl,rfl⟩,
    ⟨451,791,by decide,rfl,rfl⟩,
    ⟨466,792,by decide,rfl,rfl⟩,
    ⟨467,793,by decide,rfl,rfl⟩,
    ⟨468,794,by decide,rfl,rfl⟩,
    ⟨469,795,by decide,rfl,rfl⟩,
    ⟨470,796,by decide,rfl,rfl⟩,
    ⟨471,797,by decide,rfl,rfl⟩,
    ⟨472,798,by decide,rfl,rfl⟩,
    ⟨473,799,by decide,rfl,rfl⟩,
    ⟨504,800,by decide,rfl,rfl⟩,
    ⟨505,801,by decide,rfl,rfl⟩,
    ⟨506,802,by decide,rfl,rfl⟩,
    ⟨507,803,by decide,rfl,rfl⟩,
    ⟨508,804,by decide,rfl,rfl⟩,
    ⟨509,805,by decide,rfl,rfl⟩,
    ⟨510,806,by decide,rfl,rfl⟩,
    ⟨511,807,by decide,rfl,rfl⟩,
    ⟨512,808,by decide,rfl,rfl⟩,
    ⟨513,809,by decide,rfl,rfl⟩,
    ⟨514,810,by decide,rfl,rfl⟩,
    ⟨515,811,by decide,rfl,rfl⟩,
    ⟨516,812,by decide,rfl,rfl⟩,
    ⟨517,813,by decide,rfl,rfl⟩,
    ⟨548,814,by decide,rfl,rfl⟩,
    ⟨549,815,by decide,rfl,rfl⟩,
    ⟨550,816,by decide,rfl,rfl⟩,
    ⟨551,817,by decide,rfl,rfl⟩,
    ⟨552,818,by decide,rfl,rfl⟩,
    ⟨553,819,by decide,rfl,rfl⟩,
    ⟨554,820,by decide,rfl,rfl⟩,
    ⟨555,821,by decide,rfl,rfl⟩,
    ⟨556,822,by decide,rfl,rfl⟩,
    ⟨557,823,by decide,rfl,rfl⟩,
    ⟨558,824,by decide,rfl,rfl⟩,
    ⟨559,825,by decide,rfl,rfl⟩,
    ⟨574,826,by decide,rfl,rfl⟩,
    ⟨575,827,by decide,rfl,rfl⟩,
    ⟨576,828,by decide,rfl,rfl⟩,
    ⟨577,829,by decide,rfl,rfl⟩,
    ⟨578,830,by decide,rfl,rfl⟩,
    ⟨579,831,by decide,rfl,rfl⟩,
    ⟨580,832,by decide,rfl,rfl⟩,
    ⟨581,833,by decide,rfl,rfl⟩,
    ⟨582,834,by decide,rfl,rfl⟩,
    ⟨583,835,by decide,rfl,rfl⟩,
    ⟨602,836,by decide,rfl,rfl⟩,
    ⟨603,837,by decide,rfl,rfl⟩,
    ⟨604,838,by decide,rfl,rfl⟩,
    ⟨605,839,by decide,rfl,rfl⟩,
    ⟨606,840,by decide,rfl,rfl⟩,
    ⟨607,841,by decide,rfl,rfl⟩,
    ⟨608,842,by decide,rfl,rfl⟩,
    ⟨609,843,by decide,rfl,rfl⟩,
    ⟨610,844,by decide,rfl,rfl⟩,
    ⟨611,845,by decide,rfl,rfl⟩,
    ⟨628,846,by decide,rfl,rfl⟩,
    ⟨629,847,by decide,rfl,rfl⟩,
    ⟨642,848,by decide,rfl,rfl⟩,
    ⟨643,849,by decide,rfl,rfl⟩,
    ⟨644,850,by decide,rfl,rfl⟩,
    ⟨645,851,by decide,rfl,rfl⟩,
    ⟨646,852,by decide,rfl,rfl⟩,
    ⟨647,853,by decide,rfl,rfl⟩,
    ⟨648,854,by decide,rfl,rfl⟩,
    ⟨649,855,by decide,rfl,rfl⟩,
    ⟨712,856,by decide,rfl,rfl⟩,
    ⟨713,857,by decide,rfl,rfl⟩,
    ⟨724,858,by decide,rfl,rfl⟩,
    ⟨725,859,by decide,rfl,rfl⟩,
    ⟨726,860,by decide,rfl,rfl⟩,
    ⟨727,861,by decide,rfl,rfl⟩,
    ⟨728,862,by decide,rfl,rfl⟩,
    ⟨729,863,by decide,rfl,rfl⟩,
    ⟨730,864,by decide,rfl,rfl⟩,
    ⟨731,865,by decide,rfl,rfl⟩,
    ⟨760,866,by decide,rfl,rfl⟩,
    ⟨761,867,by decide,rfl,rfl⟩,
    ⟨762,868,by decide,rfl,rfl⟩,
    ⟨763,869,by decide,rfl,rfl⟩,
    ⟨764,870,by decide,rfl,rfl⟩,
    ⟨765,871,by decide,rfl,rfl⟩,
    ⟨766,872,by decide,rfl,rfl⟩,
    ⟨767,873,by decide,rfl,rfl⟩,
    ⟨832,874,by decide,rfl,rfl⟩,
    ⟨833,875,by decide,rfl,rfl⟩,
    ⟨834,876,by decide,rfl,rfl⟩,
    ⟨835,877,by decide,rfl,rfl⟩,
    ⟨836,878,by decide,rfl,rfl⟩,
    ⟨837,879,by decide,rfl,rfl⟩,
    ⟨838,880,by decide,rfl,rfl⟩,
    ⟨839,881,by decide,rfl,rfl⟩,
    ⟨840,882,by decide,rfl,rfl⟩,
    ⟨841,883,by decide,rfl,rfl⟩]⟩

private def pointGroup240 : PointGroup :=
  ⟨240,[
    ⟨494,884,by decide,rfl,rfl⟩,
    ⟨495,885,by decide,rfl,rfl⟩,
    ⟨496,886,by decide,rfl,rfl⟩,
    ⟨497,887,by decide,rfl,rfl⟩,
    ⟨580,888,by decide,rfl,rfl⟩,
    ⟨581,889,by decide,rfl,rfl⟩,
    ⟨610,890,by decide,rfl,rfl⟩,
    ⟨611,891,by decide,rfl,rfl⟩,
    ⟨612,892,by decide,rfl,rfl⟩,
    ⟨613,893,by decide,rfl,rfl⟩,
    ⟨614,894,by decide,rfl,rfl⟩,
    ⟨615,895,by decide,rfl,rfl⟩,
    ⟨616,896,by decide,rfl,rfl⟩,
    ⟨617,897,by decide,rfl,rfl⟩,
    ⟨618,898,by decide,rfl,rfl⟩,
    ⟨619,899,by decide,rfl,rfl⟩,
    ⟨620,900,by decide,rfl,rfl⟩,
    ⟨621,901,by decide,rfl,rfl⟩,
    ⟨622,902,by decide,rfl,rfl⟩,
    ⟨623,903,by decide,rfl,rfl⟩,
    ⟨670,904,by decide,rfl,rfl⟩,
    ⟨671,905,by decide,rfl,rfl⟩,
    ⟨832,906,by decide,rfl,rfl⟩,
    ⟨833,907,by decide,rfl,rfl⟩]⟩

private def pointGroup270 : PointGroup :=
  ⟨270,[
    ⟨580,908,by decide,rfl,rfl⟩,
    ⟨581,909,by decide,rfl,rfl⟩,
    ⟨610,910,by decide,rfl,rfl⟩,
    ⟨611,911,by decide,rfl,rfl⟩,
    ⟨612,912,by decide,rfl,rfl⟩,
    ⟨613,913,by decide,rfl,rfl⟩,
    ⟨614,914,by decide,rfl,rfl⟩,
    ⟨615,915,by decide,rfl,rfl⟩,
    ⟨616,916,by decide,rfl,rfl⟩,
    ⟨617,917,by decide,rfl,rfl⟩,
    ⟨618,918,by decide,rfl,rfl⟩,
    ⟨619,919,by decide,rfl,rfl⟩,
    ⟨620,920,by decide,rfl,rfl⟩,
    ⟨621,921,by decide,rfl,rfl⟩,
    ⟨622,922,by decide,rfl,rfl⟩,
    ⟨623,923,by decide,rfl,rfl⟩,
    ⟨832,924,by decide,rfl,rfl⟩,
    ⟨833,925,by decide,rfl,rfl⟩]⟩

private def pointGroup300 : PointGroup :=
  ⟨300,[
    ⟨610,926,by decide,rfl,rfl⟩,
    ⟨611,927,by decide,rfl,rfl⟩,
    ⟨678,928,by decide,rfl,rfl⟩,
    ⟨679,929,by decide,rfl,rfl⟩,
    ⟨830,930,by decide,rfl,rfl⟩,
    ⟨831,931,by decide,rfl,rfl⟩,
    ⟨832,932,by decide,rfl,rfl⟩,
    ⟨833,933,by decide,rfl,rfl⟩]⟩

private def pointGroup330 : PointGroup :=
  ⟨330,[
    ⟨678,934,by decide,rfl,rfl⟩,
    ⟨679,935,by decide,rfl,rfl⟩,
    ⟨832,936,by decide,rfl,rfl⟩,
    ⟨833,937,by decide,rfl,rfl⟩]⟩

private def pointGroup360 : PointGroup :=
  ⟨360,[
    ⟨832,938,by decide,rfl,rfl⟩,
    ⟨833,939,by decide,rfl,rfl⟩]⟩

private def pointGroup390 : PointGroup :=
  ⟨390,[
    ⟨830,940,by decide,rfl,rfl⟩,
    ⟨831,941,by decide,rfl,rfl⟩,
    ⟨832,942,by decide,rfl,rfl⟩,
    ⟨833,943,by decide,rfl,rfl⟩]⟩

private def pointGroup420 : PointGroup :=
  ⟨420,[
    ⟨864,944,by decide,rfl,rfl⟩,
    ⟨865,945,by decide,rfl,rfl⟩,
    ⟨866,946,by decide,rfl,rfl⟩,
    ⟨867,947,by decide,rfl,rfl⟩,
    ⟨868,948,by decide,rfl,rfl⟩,
    ⟨869,949,by decide,rfl,rfl⟩,
    ⟨896,950,by decide,rfl,rfl⟩,
    ⟨897,951,by decide,rfl,rfl⟩,
    ⟨898,952,by decide,rfl,rfl⟩,
    ⟨899,953,by decide,rfl,rfl⟩,
    ⟨910,954,by decide,rfl,rfl⟩,
    ⟨911,955,by decide,rfl,rfl⟩,
    ⟨912,956,by decide,rfl,rfl⟩,
    ⟨913,957,by decide,rfl,rfl⟩,
    ⟨974,958,by decide,rfl,rfl⟩,
    ⟨975,959,by decide,rfl,rfl⟩,
    ⟨976,960,by decide,rfl,rfl⟩,
    ⟨977,961,by decide,rfl,rfl⟩,
    ⟨978,962,by decide,rfl,rfl⟩,
    ⟨979,963,by decide,rfl,rfl⟩,
    ⟨1026,964,by decide,rfl,rfl⟩,
    ⟨1027,965,by decide,rfl,rfl⟩,
    ⟨1058,966,by decide,rfl,rfl⟩,
    ⟨1059,967,by decide,rfl,rfl⟩,
    ⟨1060,968,by decide,rfl,rfl⟩,
    ⟨1061,969,by decide,rfl,rfl⟩,
    ⟨1062,970,by decide,rfl,rfl⟩,
    ⟨1063,971,by decide,rfl,rfl⟩,
    ⟨1064,972,by decide,rfl,rfl⟩,
    ⟨1065,973,by decide,rfl,rfl⟩,
    ⟨1066,974,by decide,rfl,rfl⟩,
    ⟨1067,975,by decide,rfl,rfl⟩,
    ⟨1108,976,by decide,rfl,rfl⟩,
    ⟨1109,977,by decide,rfl,rfl⟩,
    ⟨1110,978,by decide,rfl,rfl⟩,
    ⟨1111,979,by decide,rfl,rfl⟩,
    ⟨1236,980,by decide,rfl,rfl⟩,
    ⟨1237,981,by decide,rfl,rfl⟩,
    ⟨1238,982,by decide,rfl,rfl⟩,
    ⟨1239,983,by decide,rfl,rfl⟩,
    ⟨1240,984,by decide,rfl,rfl⟩,
    ⟨1241,985,by decide,rfl,rfl⟩,
    ⟨1296,986,by decide,rfl,rfl⟩,
    ⟨1297,987,by decide,rfl,rfl⟩,
    ⟨1298,988,by decide,rfl,rfl⟩,
    ⟨1299,989,by decide,rfl,rfl⟩,
    ⟨1300,990,by decide,rfl,rfl⟩,
    ⟨1301,991,by decide,rfl,rfl⟩,
    ⟨1302,992,by decide,rfl,rfl⟩,
    ⟨1303,993,by decide,rfl,rfl⟩,
    ⟨1304,994,by decide,rfl,rfl⟩,
    ⟨1305,995,by decide,rfl,rfl⟩,
    ⟨1306,996,by decide,rfl,rfl⟩,
    ⟨1307,997,by decide,rfl,rfl⟩,
    ⟨1308,998,by decide,rfl,rfl⟩,
    ⟨1309,999,by decide,rfl,rfl⟩,
    ⟨1310,1000,by decide,rfl,rfl⟩,
    ⟨1311,1001,by decide,rfl,rfl⟩,
    ⟨1312,1002,by decide,rfl,rfl⟩,
    ⟨1313,1003,by decide,rfl,rfl⟩,
    ⟨1378,1004,by decide,rfl,rfl⟩,
    ⟨1379,1005,by decide,rfl,rfl⟩,
    ⟨1380,1006,by decide,rfl,rfl⟩,
    ⟨1381,1007,by decide,rfl,rfl⟩,
    ⟨1382,1008,by decide,rfl,rfl⟩,
    ⟨1383,1009,by decide,rfl,rfl⟩,
    ⟨1384,1010,by decide,rfl,rfl⟩,
    ⟨1385,1011,by decide,rfl,rfl⟩,
    ⟨1386,1012,by decide,rfl,rfl⟩,
    ⟨1387,1013,by decide,rfl,rfl⟩,
    ⟨1622,1014,by decide,rfl,rfl⟩,
    ⟨1623,1015,by decide,rfl,rfl⟩,
    ⟨1624,1016,by decide,rfl,rfl⟩,
    ⟨1625,1017,by decide,rfl,rfl⟩,
    ⟨1626,1018,by decide,rfl,rfl⟩,
    ⟨1627,1019,by decide,rfl,rfl⟩,
    ⟨1628,1020,by decide,rfl,rfl⟩,
    ⟨1629,1021,by decide,rfl,rfl⟩,
    ⟨1630,1022,by decide,rfl,rfl⟩,
    ⟨1631,1023,by decide,rfl,rfl⟩,
    ⟨1632,1024,by decide,rfl,rfl⟩,
    ⟨1633,1025,by decide,rfl,rfl⟩,
    ⟨1780,1026,by decide,rfl,rfl⟩,
    ⟨1781,1027,by decide,rfl,rfl⟩]⟩

private def pointGroup630 : PointGroup :=
  ⟨630,[
    ⟨1296,1028,by decide,rfl,rfl⟩,
    ⟨1297,1029,by decide,rfl,rfl⟩,
    ⟨1298,1030,by decide,rfl,rfl⟩,
    ⟨1299,1031,by decide,rfl,rfl⟩,
    ⟨1300,1032,by decide,rfl,rfl⟩,
    ⟨1301,1033,by decide,rfl,rfl⟩,
    ⟨1302,1034,by decide,rfl,rfl⟩,
    ⟨1303,1035,by decide,rfl,rfl⟩,
    ⟨1304,1036,by decide,rfl,rfl⟩,
    ⟨1305,1037,by decide,rfl,rfl⟩,
    ⟨1306,1038,by decide,rfl,rfl⟩,
    ⟨1307,1039,by decide,rfl,rfl⟩,
    ⟨1308,1040,by decide,rfl,rfl⟩,
    ⟨1309,1041,by decide,rfl,rfl⟩,
    ⟨1310,1042,by decide,rfl,rfl⟩,
    ⟨1311,1043,by decide,rfl,rfl⟩,
    ⟨1312,1044,by decide,rfl,rfl⟩,
    ⟨1313,1045,by decide,rfl,rfl⟩,
    ⟨1382,1046,by decide,rfl,rfl⟩,
    ⟨1383,1047,by decide,rfl,rfl⟩,
    ⟨1384,1048,by decide,rfl,rfl⟩,
    ⟨1385,1049,by decide,rfl,rfl⟩,
    ⟨1386,1050,by decide,rfl,rfl⟩,
    ⟨1387,1051,by decide,rfl,rfl⟩,
    ⟨1622,1052,by decide,rfl,rfl⟩,
    ⟨1623,1053,by decide,rfl,rfl⟩,
    ⟨1624,1054,by decide,rfl,rfl⟩,
    ⟨1625,1055,by decide,rfl,rfl⟩,
    ⟨1626,1056,by decide,rfl,rfl⟩,
    ⟨1627,1057,by decide,rfl,rfl⟩,
    ⟨1628,1058,by decide,rfl,rfl⟩,
    ⟨1629,1059,by decide,rfl,rfl⟩,
    ⟨1630,1060,by decide,rfl,rfl⟩,
    ⟨1631,1061,by decide,rfl,rfl⟩,
    ⟨1632,1062,by decide,rfl,rfl⟩,
    ⟨1633,1063,by decide,rfl,rfl⟩,
    ⟨1634,1064,by decide,rfl,rfl⟩,
    ⟨1635,1065,by decide,rfl,rfl⟩,
    ⟨1636,1066,by decide,rfl,rfl⟩,
    ⟨1637,1067,by decide,rfl,rfl⟩,
    ⟨1638,1068,by decide,rfl,rfl⟩,
    ⟨1639,1069,by decide,rfl,rfl⟩]⟩

private def pointGroup1050 : PointGroup :=
  ⟨1050,[
    ⟨2298,1070,by decide,rfl,rfl⟩,
    ⟨2299,1071,by decide,rfl,rfl⟩]⟩

private def pointGroups : List PointGroup :=
  [pointGroup4,pointGroup6,pointGroup8,pointGroup10,pointGroup12,pointGroup14,pointGroup16,pointGroup18,pointGroup20,pointGroup24,pointGroup30,pointGroup36,pointGroup42,pointGroup48,pointGroup54,pointGroup60,pointGroup66,pointGroup72,pointGroup78,pointGroup84,pointGroup90,pointGroup96,pointGroup102,pointGroup108,pointGroup114,pointGroup120,pointGroup126,pointGroup150,pointGroup180,pointGroup210,pointGroup240,pointGroup270,pointGroup300,pointGroup330,pointGroup360,pointGroup390,pointGroup420,pointGroup630,pointGroup1050]

private def selectPoints (g : Nat) : List PointGroup → List (IndexedPoint g)
  | [] => []
  | w :: ws => if eq : g = w.gap then eq ▸ w.entries else selectPoints g ws

def exceptionalFor (g : Nat) : List Nat :=
  (selectPoints g pointGroups).map IndexedPoint.color

theorem indexed_of_exception {g c : Nat} (member : c ∈ exceptionalFor g) :
    IndexedWitness g c := by
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp member
  exact w.verified

end EricksonInterior

namespace EricksonInterior

structure CoverRow (s : SieveRow) where
  witness : CheckedIntervals
  complete : checkCover (exceptionalFor witness.gap) (lastColor s witness.gap)
    (firstColor witness.gap) (witness.entries.map fun z => (z.lo,z.hi)) = true

private theorem local_choice {s : SieveRow} (r : CoverRow s) {c m : Nat}
    (lower : firstColor r.witness.gap ≤ c) (upper : c ≤ lastColor s r.witness.gap)
    (total : c=m+r.witness.gap) : TriangleWitness c m ∨ IndexedWitness r.witness.gap c := by
  rcases cover_sound r.complete lower upper with ⟨v,mem,lo,hi⟩ | exc
  · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp mem
    exact Or.inl (interval_triangle (List.all_eq_true.mp r.witness.verified z hz) lo hi total)
  · exact Or.inr (indexed_of_exception exc)

private def findCoverRow {s : SieveRow} (entries : List (CoverRow s)) (g : Nat) :=
  entries.find? fun r => r.witness.gap == g

def hasCoverRow {s : SieveRow} (entries : List (CoverRow s)) (g : Nat) :=
  (findCoverRow entries g).any fun r => r.witness.gap == g

structure CoverFamily (s : SieveRow) where
  entries : List (CoverRow s)
  found : (gaps s).all (hasCoverRow entries) = true

theorem choice_in_family {s : SieveRow} (f : CoverFamily s) {g c m : Nat}
    (hg : g ∈ gaps s) (lower : firstColor g ≤ c) (upper : c ≤ lastColor s g)
    (total : c=m+g) : TriangleWitness c m ∨ IndexedWitness g c := by
  have has := List.all_eq_true.mp f.found g hg
  cases hit : findCoverRow f.entries g with
  | none => simp [hasCoverRow,hit] at has
  | some r =>
    have eq : r.witness.gap = g := by simpa [hasCoverRow,hit] using has
    exact eq ▸ local_choice r (by simpa only [eq] using lower)
      (by simpa only [eq] using upper) (by simpa only [eq] using total)

end EricksonInterior

namespace EricksonInterior

private def coverGap2 : CoverRow (⟨3,1,108⟩ : SieveRow) :=
  ⟨⟨2,[],rfl⟩,by decide +kernel⟩

private def coverGap4 : CoverRow (⟨3,1,108⟩ : SieveRow) :=
  ⟨intervalGap4,by decide +kernel⟩

private def coverGap8 : CoverRow (⟨3,1,108⟩ : SieveRow) :=
  ⟨intervalGap8,by decide +kernel⟩

private def coverGap10 : CoverRow (⟨3,1,108⟩ : SieveRow) :=
  ⟨intervalGap10,by decide +kernel⟩

private def coverGap14 : CoverRow (⟨3,1,108⟩ : SieveRow) :=
  ⟨intervalGap14,by decide +kernel⟩

private def coverGap16 : CoverRow (⟨3,1,108⟩ : SieveRow) :=
  ⟨intervalGap16,by decide +kernel⟩

private def coverGap20 : CoverRow (⟨3,1,108⟩ : SieveRow) :=
  ⟨intervalGap20,by decide +kernel⟩

private def coverGap22 : CoverRow (⟨3,1,108⟩ : SieveRow) :=
  ⟨intervalGap22,by decide +kernel⟩

private def coverGap26 : CoverRow (⟨3,1,108⟩ : SieveRow) :=
  ⟨intervalGap26,by decide +kernel⟩

private def coverGap28 : CoverRow (⟨3,1,108⟩ : SieveRow) :=
  ⟨intervalGap28,by decide +kernel⟩

private def coverGap32 : CoverRow (⟨3,1,108⟩ : SieveRow) :=
  ⟨intervalGap32,by decide +kernel⟩

private def coverGap34 : CoverRow (⟨3,1,108⟩ : SieveRow) :=
  ⟨intervalGap34,by decide +kernel⟩

private def coverGap38 : CoverRow (⟨3,1,108⟩ : SieveRow) :=
  ⟨intervalGap38,by decide +kernel⟩

private def coverGap40 : CoverRow (⟨3,1,108⟩ : SieveRow) :=
  ⟨intervalGap40,by decide +kernel⟩

private def coverGap44 : CoverRow (⟨3,1,108⟩ : SieveRow) :=
  ⟨intervalGap44,by decide +kernel⟩

private def coverGap46 : CoverRow (⟨3,1,108⟩ : SieveRow) :=
  ⟨intervalGap46,by decide +kernel⟩

private def coverGap50 : CoverRow (⟨3,1,108⟩ : SieveRow) :=
  ⟨intervalGap50,by decide +kernel⟩

private def coverGap52 : CoverRow (⟨3,1,108⟩ : SieveRow) :=
  ⟨intervalGap52,by decide +kernel⟩

private def coverGap56 : CoverRow (⟨3,1,108⟩ : SieveRow) :=
  ⟨intervalGap56,by decide +kernel⟩

private def coverGap58 : CoverRow (⟨3,1,108⟩ : SieveRow) :=
  ⟨intervalGap58,by decide +kernel⟩

private def coverGap62 : CoverRow (⟨3,1,108⟩ : SieveRow) :=
  ⟨intervalGap62,by decide +kernel⟩

private def coverGap64 : CoverRow (⟨3,1,108⟩ : SieveRow) :=
  ⟨intervalGap64,by decide +kernel⟩

private def coverGap68 : CoverRow (⟨3,1,108⟩ : SieveRow) :=
  ⟨intervalGap68,by decide +kernel⟩

private def coverGap70 : CoverRow (⟨3,1,108⟩ : SieveRow) :=
  ⟨intervalGap70,by decide +kernel⟩

private def coverGap74 : CoverRow (⟨3,1,108⟩ : SieveRow) :=
  ⟨intervalGap74,by decide +kernel⟩

private def coverGap76 : CoverRow (⟨3,1,108⟩ : SieveRow) :=
  ⟨intervalGap76,by decide +kernel⟩

private def coverGap80 : CoverRow (⟨3,1,108⟩ : SieveRow) :=
  ⟨intervalGap80,by decide +kernel⟩

private def coverGap82 : CoverRow (⟨3,1,108⟩ : SieveRow) :=
  ⟨intervalGap82,by decide +kernel⟩

private def coverGap86 : CoverRow (⟨3,1,108⟩ : SieveRow) :=
  ⟨intervalGap86,by decide +kernel⟩

private def coverGap88 : CoverRow (⟨3,1,108⟩ : SieveRow) :=
  ⟨intervalGap88,by decide +kernel⟩

private def coverGap92 : CoverRow (⟨3,1,108⟩ : SieveRow) :=
  ⟨intervalGap92,by decide +kernel⟩

private def coverGap94 : CoverRow (⟨3,1,108⟩ : SieveRow) :=
  ⟨intervalGap94,by decide +kernel⟩

private def coverGap98 : CoverRow (⟨3,1,108⟩ : SieveRow) :=
  ⟨intervalGap98,by decide +kernel⟩

private def coverGap100 : CoverRow (⟨3,1,108⟩ : SieveRow) :=
  ⟨intervalGap100,by decide +kernel⟩

private def coverGap104 : CoverRow (⟨3,1,108⟩ : SieveRow) :=
  ⟨intervalGap104,by decide +kernel⟩

private def coverGap106 : CoverRow (⟨3,1,108⟩ : SieveRow) :=
  ⟨intervalGap106,by decide +kernel⟩

def coverFamily3 : CoverFamily (⟨3,1,108⟩ : SieveRow) :=
  ⟨[coverGap2,coverGap4,coverGap8,coverGap10,coverGap14,coverGap16,coverGap20,coverGap22,coverGap26,coverGap28,coverGap32,coverGap34,coverGap38,coverGap40,coverGap44,coverGap46,coverGap50,coverGap52,coverGap56,coverGap58,coverGap62,coverGap64,coverGap68,coverGap70,coverGap74,coverGap76,coverGap80,coverGap82,coverGap86,coverGap88,coverGap92,coverGap94,coverGap98,coverGap100,coverGap104,coverGap106],by decide +kernel⟩

end EricksonInterior

namespace EricksonInterior

private def coverGap6 : CoverRow (⟨5,3,700⟩ : SieveRow) :=
  ⟨intervalGap6,by decide +kernel⟩

private def coverGap12 : CoverRow (⟨5,3,700⟩ : SieveRow) :=
  ⟨intervalGap12,by decide +kernel⟩

private def coverGap18 : CoverRow (⟨5,3,700⟩ : SieveRow) :=
  ⟨intervalGap18,by decide +kernel⟩

private def coverGap24 : CoverRow (⟨5,3,700⟩ : SieveRow) :=
  ⟨intervalGap24,by decide +kernel⟩

private def coverGap36 : CoverRow (⟨5,3,700⟩ : SieveRow) :=
  ⟨intervalGap36,by decide +kernel⟩

private def coverGap42 : CoverRow (⟨5,3,700⟩ : SieveRow) :=
  ⟨intervalGap42,by decide +kernel⟩

private def coverGap48 : CoverRow (⟨5,3,700⟩ : SieveRow) :=
  ⟨intervalGap48,by decide +kernel⟩

private def coverGap54 : CoverRow (⟨5,3,700⟩ : SieveRow) :=
  ⟨intervalGap54,by decide +kernel⟩

private def coverGap66 : CoverRow (⟨5,3,700⟩ : SieveRow) :=
  ⟨intervalGap66,by decide +kernel⟩

private def coverGap72 : CoverRow (⟨5,3,700⟩ : SieveRow) :=
  ⟨intervalGap72,by decide +kernel⟩

private def coverGap78 : CoverRow (⟨5,3,700⟩ : SieveRow) :=
  ⟨intervalGap78,by decide +kernel⟩

private def coverGap84 : CoverRow (⟨5,3,700⟩ : SieveRow) :=
  ⟨intervalGap84,by decide +kernel⟩

private def coverGap96 : CoverRow (⟨5,3,700⟩ : SieveRow) :=
  ⟨intervalGap96,by decide +kernel⟩

private def coverGap102 : CoverRow (⟨5,3,700⟩ : SieveRow) :=
  ⟨intervalGap102,by decide +kernel⟩

private def coverGap108 : CoverRow (⟨5,3,700⟩ : SieveRow) :=
  ⟨intervalGap108,by decide +kernel⟩

private def coverGap114 : CoverRow (⟨5,3,700⟩ : SieveRow) :=
  ⟨intervalGap114,by decide +kernel⟩

private def coverGap126 : CoverRow (⟨5,3,700⟩ : SieveRow) :=
  ⟨intervalGap126,by decide +kernel⟩

private def coverGap132 : CoverRow (⟨5,3,700⟩ : SieveRow) :=
  ⟨intervalGap132,by decide +kernel⟩

private def coverGap138 : CoverRow (⟨5,3,700⟩ : SieveRow) :=
  ⟨intervalGap138,by decide +kernel⟩

private def coverGap144 : CoverRow (⟨5,3,700⟩ : SieveRow) :=
  ⟨intervalGap144,by decide +kernel⟩

private def coverGap156 : CoverRow (⟨5,3,700⟩ : SieveRow) :=
  ⟨intervalGap156,by decide +kernel⟩

private def coverGap162 : CoverRow (⟨5,3,700⟩ : SieveRow) :=
  ⟨intervalGap162,by decide +kernel⟩

private def coverGap168 : CoverRow (⟨5,3,700⟩ : SieveRow) :=
  ⟨intervalGap168,by decide +kernel⟩

private def coverGap174 : CoverRow (⟨5,3,700⟩ : SieveRow) :=
  ⟨intervalGap174,by decide +kernel⟩

private def coverGap186 : CoverRow (⟨5,3,700⟩ : SieveRow) :=
  ⟨intervalGap186,by decide +kernel⟩

private def coverGap192 : CoverRow (⟨5,3,700⟩ : SieveRow) :=
  ⟨intervalGap192,by decide +kernel⟩

private def coverGap198 : CoverRow (⟨5,3,700⟩ : SieveRow) :=
  ⟨intervalGap198,by decide +kernel⟩

private def coverGap204 : CoverRow (⟨5,3,700⟩ : SieveRow) :=
  ⟨intervalGap204,by decide +kernel⟩

private def coverGap216 : CoverRow (⟨5,3,700⟩ : SieveRow) :=
  ⟨intervalGap216,by decide +kernel⟩

private def coverGap222 : CoverRow (⟨5,3,700⟩ : SieveRow) :=
  ⟨intervalGap222,by decide +kernel⟩

private def coverGap228 : CoverRow (⟨5,3,700⟩ : SieveRow) :=
  ⟨intervalGap228,by decide +kernel⟩

private def coverGap234 : CoverRow (⟨5,3,700⟩ : SieveRow) :=
  ⟨intervalGap234,by decide +kernel⟩

private def coverGap246 : CoverRow (⟨5,3,700⟩ : SieveRow) :=
  ⟨intervalGap246,by decide +kernel⟩

private def coverGap252 : CoverRow (⟨5,3,700⟩ : SieveRow) :=
  ⟨intervalGap252,by decide +kernel⟩

private def coverGap258 : CoverRow (⟨5,3,700⟩ : SieveRow) :=
  ⟨intervalGap258,by decide +kernel⟩

private def coverGap264 : CoverRow (⟨5,3,700⟩ : SieveRow) :=
  ⟨intervalGap264,by decide +kernel⟩

private def coverGap276 : CoverRow (⟨5,3,700⟩ : SieveRow) :=
  ⟨intervalGap276,by decide +kernel⟩

private def coverGap282 : CoverRow (⟨5,3,700⟩ : SieveRow) :=
  ⟨intervalGap282,by decide +kernel⟩

private def coverGap288 : CoverRow (⟨5,3,700⟩ : SieveRow) :=
  ⟨intervalGap288,by decide +kernel⟩

private def coverGap294 : CoverRow (⟨5,3,700⟩ : SieveRow) :=
  ⟨intervalGap294,by decide +kernel⟩

private def coverGap306 : CoverRow (⟨5,3,700⟩ : SieveRow) :=
  ⟨intervalGap306,by decide +kernel⟩

private def coverGap312 : CoverRow (⟨5,3,700⟩ : SieveRow) :=
  ⟨intervalGap312,by decide +kernel⟩

private def coverGap318 : CoverRow (⟨5,3,700⟩ : SieveRow) :=
  ⟨intervalGap318,by decide +kernel⟩

private def coverGap324 : CoverRow (⟨5,3,700⟩ : SieveRow) :=
  ⟨intervalGap324,by decide +kernel⟩

private def coverGap336 : CoverRow (⟨5,3,700⟩ : SieveRow) :=
  ⟨intervalGap336,by decide +kernel⟩

private def coverGap342 : CoverRow (⟨5,3,700⟩ : SieveRow) :=
  ⟨intervalGap342,by decide +kernel⟩

private def coverGap348 : CoverRow (⟨5,3,700⟩ : SieveRow) :=
  ⟨intervalGap348,by decide +kernel⟩

private def coverGap354 : CoverRow (⟨5,3,700⟩ : SieveRow) :=
  ⟨intervalGap354,by decide +kernel⟩

private def coverGap366 : CoverRow (⟨5,3,700⟩ : SieveRow) :=
  ⟨intervalGap366,by decide +kernel⟩

private def coverGap372 : CoverRow (⟨5,3,700⟩ : SieveRow) :=
  ⟨intervalGap372,by decide +kernel⟩

private def coverGap378 : CoverRow (⟨5,3,700⟩ : SieveRow) :=
  ⟨intervalGap378,by decide +kernel⟩

private def coverGap384 : CoverRow (⟨5,3,700⟩ : SieveRow) :=
  ⟨intervalGap384,by decide +kernel⟩

private def coverGap396 : CoverRow (⟨5,3,700⟩ : SieveRow) :=
  ⟨intervalGap396,by decide +kernel⟩

private def coverGap402 : CoverRow (⟨5,3,700⟩ : SieveRow) :=
  ⟨intervalGap402,by decide +kernel⟩

private def coverGap408 : CoverRow (⟨5,3,700⟩ : SieveRow) :=
  ⟨intervalGap408,by decide +kernel⟩

private def coverGap414 : CoverRow (⟨5,3,700⟩ : SieveRow) :=
  ⟨intervalGap414,by decide +kernel⟩

private def coverGap426 : CoverRow (⟨5,3,700⟩ : SieveRow) :=
  ⟨intervalGap426,by decide +kernel⟩

private def coverGap432 : CoverRow (⟨5,3,700⟩ : SieveRow) :=
  ⟨intervalGap432,by decide +kernel⟩

private def coverGap438 : CoverRow (⟨5,3,700⟩ : SieveRow) :=
  ⟨intervalGap438,by decide +kernel⟩

private def coverGap444 : CoverRow (⟨5,3,700⟩ : SieveRow) :=
  ⟨intervalGap444,by decide +kernel⟩

private def coverGap456 : CoverRow (⟨5,3,700⟩ : SieveRow) :=
  ⟨intervalGap456,by decide +kernel⟩

private def coverGap462 : CoverRow (⟨5,3,700⟩ : SieveRow) :=
  ⟨intervalGap462,by decide +kernel⟩

private def coverGap468 : CoverRow (⟨5,3,700⟩ : SieveRow) :=
  ⟨intervalGap468,by decide +kernel⟩

private def coverGap474 : CoverRow (⟨5,3,700⟩ : SieveRow) :=
  ⟨intervalGap474,by decide +kernel⟩

private def coverGap486 : CoverRow (⟨5,3,700⟩ : SieveRow) :=
  ⟨intervalGap486,by decide +kernel⟩

private def coverGap492 : CoverRow (⟨5,3,700⟩ : SieveRow) :=
  ⟨intervalGap492,by decide +kernel⟩

private def coverGap498 : CoverRow (⟨5,3,700⟩ : SieveRow) :=
  ⟨intervalGap498,by decide +kernel⟩

private def coverGap504 : CoverRow (⟨5,3,700⟩ : SieveRow) :=
  ⟨intervalGap504,by decide +kernel⟩

private def coverGap516 : CoverRow (⟨5,3,700⟩ : SieveRow) :=
  ⟨intervalGap516,by decide +kernel⟩

private def coverGap522 : CoverRow (⟨5,3,700⟩ : SieveRow) :=
  ⟨intervalGap522,by decide +kernel⟩

private def coverGap528 : CoverRow (⟨5,3,700⟩ : SieveRow) :=
  ⟨intervalGap528,by decide +kernel⟩

private def coverGap534 : CoverRow (⟨5,3,700⟩ : SieveRow) :=
  ⟨intervalGap534,by decide +kernel⟩

private def coverGap546 : CoverRow (⟨5,3,700⟩ : SieveRow) :=
  ⟨intervalGap546,by decide +kernel⟩

private def coverGap552 : CoverRow (⟨5,3,700⟩ : SieveRow) :=
  ⟨intervalGap552,by decide +kernel⟩

private def coverGap558 : CoverRow (⟨5,3,700⟩ : SieveRow) :=
  ⟨intervalGap558,by decide +kernel⟩

private def coverGap564 : CoverRow (⟨5,3,700⟩ : SieveRow) :=
  ⟨intervalGap564,by decide +kernel⟩

private def coverGap576 : CoverRow (⟨5,3,700⟩ : SieveRow) :=
  ⟨intervalGap576,by decide +kernel⟩

private def coverGap582 : CoverRow (⟨5,3,700⟩ : SieveRow) :=
  ⟨intervalGap582,by decide +kernel⟩

private def coverGap588 : CoverRow (⟨5,3,700⟩ : SieveRow) :=
  ⟨intervalGap588,by decide +kernel⟩

private def coverGap594 : CoverRow (⟨5,3,700⟩ : SieveRow) :=
  ⟨intervalGap594,by decide +kernel⟩

private def coverGap606 : CoverRow (⟨5,3,700⟩ : SieveRow) :=
  ⟨intervalGap606,by decide +kernel⟩

private def coverGap612 : CoverRow (⟨5,3,700⟩ : SieveRow) :=
  ⟨intervalGap612,by decide +kernel⟩

private def coverGap618 : CoverRow (⟨5,3,700⟩ : SieveRow) :=
  ⟨intervalGap618,by decide +kernel⟩

private def coverGap624 : CoverRow (⟨5,3,700⟩ : SieveRow) :=
  ⟨intervalGap624,by decide +kernel⟩

private def coverGap636 : CoverRow (⟨5,3,700⟩ : SieveRow) :=
  ⟨intervalGap636,by decide +kernel⟩

private def coverGap642 : CoverRow (⟨5,3,700⟩ : SieveRow) :=
  ⟨intervalGap642,by decide +kernel⟩

private def coverGap648 : CoverRow (⟨5,3,700⟩ : SieveRow) :=
  ⟨intervalGap648,by decide +kernel⟩

private def coverGap654 : CoverRow (⟨5,3,700⟩ : SieveRow) :=
  ⟨intervalGap654,by decide +kernel⟩

private def coverGap666 : CoverRow (⟨5,3,700⟩ : SieveRow) :=
  ⟨intervalGap666,by decide +kernel⟩

private def coverGap672 : CoverRow (⟨5,3,700⟩ : SieveRow) :=
  ⟨intervalGap672,by decide +kernel⟩

private def coverGap678 : CoverRow (⟨5,3,700⟩ : SieveRow) :=
  ⟨intervalGap678,by decide +kernel⟩

private def coverGap684 : CoverRow (⟨5,3,700⟩ : SieveRow) :=
  ⟨intervalGap684,by decide +kernel⟩

private def coverGap696 : CoverRow (⟨5,3,700⟩ : SieveRow) :=
  ⟨intervalGap696,by decide +kernel⟩

def coverFamily5 : CoverFamily (⟨5,3,700⟩ : SieveRow) :=
  ⟨[coverGap6,coverGap12,coverGap18,coverGap24,coverGap36,coverGap42,coverGap48,coverGap54,coverGap66,coverGap72,coverGap78,coverGap84,coverGap96,coverGap102,coverGap108,coverGap114,coverGap126,coverGap132,coverGap138,coverGap144,coverGap156,coverGap162,coverGap168,coverGap174,coverGap186,coverGap192,coverGap198,coverGap204,coverGap216,coverGap222,coverGap228,coverGap234,coverGap246,coverGap252,coverGap258,coverGap264,coverGap276,coverGap282,coverGap288,coverGap294,coverGap306,coverGap312,coverGap318,coverGap324,coverGap336,coverGap342,coverGap348,coverGap354,coverGap366,coverGap372,coverGap378,coverGap384,coverGap396,coverGap402,coverGap408,coverGap414,coverGap426,coverGap432,coverGap438,coverGap444,coverGap456,coverGap462,coverGap468,coverGap474,coverGap486,coverGap492,coverGap498,coverGap504,coverGap516,coverGap522,coverGap528,coverGap534,coverGap546,coverGap552,coverGap558,coverGap564,coverGap576,coverGap582,coverGap588,coverGap594,coverGap606,coverGap612,coverGap618,coverGap624,coverGap636,coverGap642,coverGap648,coverGap654,coverGap666,coverGap672,coverGap678,coverGap684,coverGap696],by decide +kernel⟩

end EricksonInterior

namespace EricksonInterior

private def coverGap30 : CoverRow (⟨7,15,2548⟩ : SieveRow) :=
  ⟨intervalGap30,by decide +kernel⟩

private def coverGap60 : CoverRow (⟨7,15,2548⟩ : SieveRow) :=
  ⟨intervalGap60,by decide +kernel⟩

private def coverGap90 : CoverRow (⟨7,15,2548⟩ : SieveRow) :=
  ⟨intervalGap90,by decide +kernel⟩

private def coverGap120 : CoverRow (⟨7,15,2548⟩ : SieveRow) :=
  ⟨intervalGap120,by decide +kernel⟩

private def coverGap150 : CoverRow (⟨7,15,2548⟩ : SieveRow) :=
  ⟨intervalGap150,by decide +kernel⟩

private def coverGap180 : CoverRow (⟨7,15,2548⟩ : SieveRow) :=
  ⟨intervalGap180,by decide +kernel⟩

private def coverGap240 : CoverRow (⟨7,15,2548⟩ : SieveRow) :=
  ⟨intervalGap240,by decide +kernel⟩

private def coverGap270 : CoverRow (⟨7,15,2548⟩ : SieveRow) :=
  ⟨intervalGap270,by decide +kernel⟩

private def coverGap300 : CoverRow (⟨7,15,2548⟩ : SieveRow) :=
  ⟨intervalGap300,by decide +kernel⟩

private def coverGap330 : CoverRow (⟨7,15,2548⟩ : SieveRow) :=
  ⟨intervalGap330,by decide +kernel⟩

private def coverGap360 : CoverRow (⟨7,15,2548⟩ : SieveRow) :=
  ⟨intervalGap360,by decide +kernel⟩

private def coverGap390 : CoverRow (⟨7,15,2548⟩ : SieveRow) :=
  ⟨intervalGap390,by decide +kernel⟩

private def coverGap450 : CoverRow (⟨7,15,2548⟩ : SieveRow) :=
  ⟨intervalGap450,by decide +kernel⟩

private def coverGap480 : CoverRow (⟨7,15,2548⟩ : SieveRow) :=
  ⟨intervalGap480,by decide +kernel⟩

private def coverGap510 : CoverRow (⟨7,15,2548⟩ : SieveRow) :=
  ⟨intervalGap510,by decide +kernel⟩

private def coverGap540 : CoverRow (⟨7,15,2548⟩ : SieveRow) :=
  ⟨intervalGap540,by decide +kernel⟩

private def coverGap570 : CoverRow (⟨7,15,2548⟩ : SieveRow) :=
  ⟨intervalGap570,by decide +kernel⟩

private def coverGap600 : CoverRow (⟨7,15,2548⟩ : SieveRow) :=
  ⟨intervalGap600,by decide +kernel⟩

private def coverGap660 : CoverRow (⟨7,15,2548⟩ : SieveRow) :=
  ⟨intervalGap660,by decide +kernel⟩

private def coverGap690 : CoverRow (⟨7,15,2548⟩ : SieveRow) :=
  ⟨intervalGap690,by decide +kernel⟩

private def coverGap720 : CoverRow (⟨7,15,2548⟩ : SieveRow) :=
  ⟨intervalGap720,by decide +kernel⟩

private def coverGap750 : CoverRow (⟨7,15,2548⟩ : SieveRow) :=
  ⟨intervalGap750,by decide +kernel⟩

private def coverGap780 : CoverRow (⟨7,15,2548⟩ : SieveRow) :=
  ⟨intervalGap780,by decide +kernel⟩

private def coverGap810 : CoverRow (⟨7,15,2548⟩ : SieveRow) :=
  ⟨intervalGap810,by decide +kernel⟩

private def coverGap870 : CoverRow (⟨7,15,2548⟩ : SieveRow) :=
  ⟨intervalGap870,by decide +kernel⟩

private def coverGap900 : CoverRow (⟨7,15,2548⟩ : SieveRow) :=
  ⟨intervalGap900,by decide +kernel⟩

private def coverGap930 : CoverRow (⟨7,15,2548⟩ : SieveRow) :=
  ⟨intervalGap930,by decide +kernel⟩

private def coverGap960 : CoverRow (⟨7,15,2548⟩ : SieveRow) :=
  ⟨intervalGap960,by decide +kernel⟩

private def coverGap990 : CoverRow (⟨7,15,2548⟩ : SieveRow) :=
  ⟨intervalGap990,by decide +kernel⟩

private def coverGap1020 : CoverRow (⟨7,15,2548⟩ : SieveRow) :=
  ⟨intervalGap1020,by decide +kernel⟩

private def coverGap1080 : CoverRow (⟨7,15,2548⟩ : SieveRow) :=
  ⟨intervalGap1080,by decide +kernel⟩

private def coverGap1110 : CoverRow (⟨7,15,2548⟩ : SieveRow) :=
  ⟨intervalGap1110,by decide +kernel⟩

private def coverGap1140 : CoverRow (⟨7,15,2548⟩ : SieveRow) :=
  ⟨intervalGap1140,by decide +kernel⟩

private def coverGap1170 : CoverRow (⟨7,15,2548⟩ : SieveRow) :=
  ⟨intervalGap1170,by decide +kernel⟩

private def coverGap1200 : CoverRow (⟨7,15,2548⟩ : SieveRow) :=
  ⟨intervalGap1200,by decide +kernel⟩

private def coverGap1230 : CoverRow (⟨7,15,2548⟩ : SieveRow) :=
  ⟨intervalGap1230,by decide +kernel⟩

private def coverGap1290 : CoverRow (⟨7,15,2548⟩ : SieveRow) :=
  ⟨intervalGap1290,by decide +kernel⟩

private def coverGap1320 : CoverRow (⟨7,15,2548⟩ : SieveRow) :=
  ⟨intervalGap1320,by decide +kernel⟩

private def coverGap1350 : CoverRow (⟨7,15,2548⟩ : SieveRow) :=
  ⟨intervalGap1350,by decide +kernel⟩

private def coverGap1380 : CoverRow (⟨7,15,2548⟩ : SieveRow) :=
  ⟨intervalGap1380,by decide +kernel⟩

private def coverGap1410 : CoverRow (⟨7,15,2548⟩ : SieveRow) :=
  ⟨intervalGap1410,by decide +kernel⟩

private def coverGap1440 : CoverRow (⟨7,15,2548⟩ : SieveRow) :=
  ⟨intervalGap1440,by decide +kernel⟩

private def coverGap1500 : CoverRow (⟨7,15,2548⟩ : SieveRow) :=
  ⟨intervalGap1500,by decide +kernel⟩

private def coverGap1530 : CoverRow (⟨7,15,2548⟩ : SieveRow) :=
  ⟨intervalGap1530,by decide +kernel⟩

private def coverGap1560 : CoverRow (⟨7,15,2548⟩ : SieveRow) :=
  ⟨intervalGap1560,by decide +kernel⟩

private def coverGap1590 : CoverRow (⟨7,15,2548⟩ : SieveRow) :=
  ⟨intervalGap1590,by decide +kernel⟩

private def coverGap1620 : CoverRow (⟨7,15,2548⟩ : SieveRow) :=
  ⟨intervalGap1620,by decide +kernel⟩

private def coverGap1650 : CoverRow (⟨7,15,2548⟩ : SieveRow) :=
  ⟨intervalGap1650,by decide +kernel⟩

private def coverGap1710 : CoverRow (⟨7,15,2548⟩ : SieveRow) :=
  ⟨intervalGap1710,by decide +kernel⟩

private def coverGap1740 : CoverRow (⟨7,15,2548⟩ : SieveRow) :=
  ⟨intervalGap1740,by decide +kernel⟩

private def coverGap1770 : CoverRow (⟨7,15,2548⟩ : SieveRow) :=
  ⟨intervalGap1770,by decide +kernel⟩

private def coverGap1800 : CoverRow (⟨7,15,2548⟩ : SieveRow) :=
  ⟨intervalGap1800,by decide +kernel⟩

private def coverGap1830 : CoverRow (⟨7,15,2548⟩ : SieveRow) :=
  ⟨intervalGap1830,by decide +kernel⟩

private def coverGap1860 : CoverRow (⟨7,15,2548⟩ : SieveRow) :=
  ⟨intervalGap1860,by decide +kernel⟩

private def coverGap1920 : CoverRow (⟨7,15,2548⟩ : SieveRow) :=
  ⟨intervalGap1920,by decide +kernel⟩

private def coverGap1950 : CoverRow (⟨7,15,2548⟩ : SieveRow) :=
  ⟨intervalGap1950,by decide +kernel⟩

private def coverGap1980 : CoverRow (⟨7,15,2548⟩ : SieveRow) :=
  ⟨intervalGap1980,by decide +kernel⟩

private def coverGap2010 : CoverRow (⟨7,15,2548⟩ : SieveRow) :=
  ⟨intervalGap2010,by decide +kernel⟩

private def coverGap2040 : CoverRow (⟨7,15,2548⟩ : SieveRow) :=
  ⟨intervalGap2040,by decide +kernel⟩

private def coverGap2070 : CoverRow (⟨7,15,2548⟩ : SieveRow) :=
  ⟨intervalGap2070,by decide +kernel⟩

private def coverGap2130 : CoverRow (⟨7,15,2548⟩ : SieveRow) :=
  ⟨intervalGap2130,by decide +kernel⟩

private def coverGap2160 : CoverRow (⟨7,15,2548⟩ : SieveRow) :=
  ⟨intervalGap2160,by decide +kernel⟩

private def coverGap2190 : CoverRow (⟨7,15,2548⟩ : SieveRow) :=
  ⟨intervalGap2190,by decide +kernel⟩

private def coverGap2220 : CoverRow (⟨7,15,2548⟩ : SieveRow) :=
  ⟨intervalGap2220,by decide +kernel⟩

private def coverGap2250 : CoverRow (⟨7,15,2548⟩ : SieveRow) :=
  ⟨intervalGap2250,by decide +kernel⟩

private def coverGap2280 : CoverRow (⟨7,15,2548⟩ : SieveRow) :=
  ⟨intervalGap2280,by decide +kernel⟩

private def coverGap2340 : CoverRow (⟨7,15,2548⟩ : SieveRow) :=
  ⟨intervalGap2340,by decide +kernel⟩

private def coverGap2370 : CoverRow (⟨7,15,2548⟩ : SieveRow) :=
  ⟨intervalGap2370,by decide +kernel⟩

private def coverGap2400 : CoverRow (⟨7,15,2548⟩ : SieveRow) :=
  ⟨intervalGap2400,by decide +kernel⟩

private def coverGap2430 : CoverRow (⟨7,15,2548⟩ : SieveRow) :=
  ⟨intervalGap2430,by decide +kernel⟩

private def coverGap2460 : CoverRow (⟨7,15,2548⟩ : SieveRow) :=
  ⟨intervalGap2460,by decide +kernel⟩

private def coverGap2490 : CoverRow (⟨7,15,2548⟩ : SieveRow) :=
  ⟨intervalGap2490,by decide +kernel⟩

def coverFamily7 : CoverFamily (⟨7,15,2548⟩ : SieveRow) :=
  ⟨[coverGap30,coverGap60,coverGap90,coverGap120,coverGap150,coverGap180,coverGap240,coverGap270,coverGap300,coverGap330,coverGap360,coverGap390,coverGap450,coverGap480,coverGap510,coverGap540,coverGap570,coverGap600,coverGap660,coverGap690,coverGap720,coverGap750,coverGap780,coverGap810,coverGap870,coverGap900,coverGap930,coverGap960,coverGap990,coverGap1020,coverGap1080,coverGap1110,coverGap1140,coverGap1170,coverGap1200,coverGap1230,coverGap1290,coverGap1320,coverGap1350,coverGap1380,coverGap1410,coverGap1440,coverGap1500,coverGap1530,coverGap1560,coverGap1590,coverGap1620,coverGap1650,coverGap1710,coverGap1740,coverGap1770,coverGap1800,coverGap1830,coverGap1860,coverGap1920,coverGap1950,coverGap1980,coverGap2010,coverGap2040,coverGap2070,coverGap2130,coverGap2160,coverGap2190,coverGap2220,coverGap2250,coverGap2280,coverGap2340,coverGap2370,coverGap2400,coverGap2430,coverGap2460,coverGap2490],by decide +kernel⟩

end EricksonInterior

namespace EricksonInterior

private def coverGap210 : CoverRow (⟨11,105,9196⟩ : SieveRow) :=
  ⟨intervalGap210,by decide +kernel⟩

private def coverGap420 : CoverRow (⟨11,105,9196⟩ : SieveRow) :=
  ⟨intervalGap420,by decide +kernel⟩

private def coverGap630 : CoverRow (⟨11,105,9196⟩ : SieveRow) :=
  ⟨intervalGap630,by decide +kernel⟩

private def coverGap840 : CoverRow (⟨11,105,9196⟩ : SieveRow) :=
  ⟨intervalGap840,by decide +kernel⟩

private def coverGap1050 : CoverRow (⟨11,105,9196⟩ : SieveRow) :=
  ⟨intervalGap1050,by decide +kernel⟩

private def coverGap1260 : CoverRow (⟨11,105,9196⟩ : SieveRow) :=
  ⟨intervalGap1260,by decide +kernel⟩

private def coverGap1470 : CoverRow (⟨11,105,9196⟩ : SieveRow) :=
  ⟨intervalGap1470,by decide +kernel⟩

private def coverGap1680 : CoverRow (⟨11,105,9196⟩ : SieveRow) :=
  ⟨intervalGap1680,by decide +kernel⟩

private def coverGap1890 : CoverRow (⟨11,105,9196⟩ : SieveRow) :=
  ⟨intervalGap1890,by decide +kernel⟩

private def coverGap2100 : CoverRow (⟨11,105,9196⟩ : SieveRow) :=
  ⟨intervalGap2100,by decide +kernel⟩

private def coverGap2520 : CoverRow (⟨11,105,9196⟩ : SieveRow) :=
  ⟨intervalGap2520,by decide +kernel⟩

private def coverGap2730 : CoverRow (⟨11,105,9196⟩ : SieveRow) :=
  ⟨intervalGap2730,by decide +kernel⟩

private def coverGap2940 : CoverRow (⟨11,105,9196⟩ : SieveRow) :=
  ⟨intervalGap2940,by decide +kernel⟩

private def coverGap3150 : CoverRow (⟨11,105,9196⟩ : SieveRow) :=
  ⟨intervalGap3150,by decide +kernel⟩

private def coverGap3360 : CoverRow (⟨11,105,9196⟩ : SieveRow) :=
  ⟨intervalGap3360,by decide +kernel⟩

private def coverGap3570 : CoverRow (⟨11,105,9196⟩ : SieveRow) :=
  ⟨intervalGap3570,by decide +kernel⟩

private def coverGap3780 : CoverRow (⟨11,105,9196⟩ : SieveRow) :=
  ⟨intervalGap3780,by decide +kernel⟩

private def coverGap3990 : CoverRow (⟨11,105,9196⟩ : SieveRow) :=
  ⟨intervalGap3990,by decide +kernel⟩

private def coverGap4200 : CoverRow (⟨11,105,9196⟩ : SieveRow) :=
  ⟨intervalGap4200,by decide +kernel⟩

private def coverGap4410 : CoverRow (⟨11,105,9196⟩ : SieveRow) :=
  ⟨intervalGap4410,by decide +kernel⟩

private def coverGap4830 : CoverRow (⟨11,105,9196⟩ : SieveRow) :=
  ⟨intervalGap4830,by decide +kernel⟩

private def coverGap5040 : CoverRow (⟨11,105,9196⟩ : SieveRow) :=
  ⟨intervalGap5040,by decide +kernel⟩

private def coverGap5250 : CoverRow (⟨11,105,9196⟩ : SieveRow) :=
  ⟨intervalGap5250,by decide +kernel⟩

private def coverGap5460 : CoverRow (⟨11,105,9196⟩ : SieveRow) :=
  ⟨intervalGap5460,by decide +kernel⟩

private def coverGap5670 : CoverRow (⟨11,105,9196⟩ : SieveRow) :=
  ⟨intervalGap5670,by decide +kernel⟩

private def coverGap5880 : CoverRow (⟨11,105,9196⟩ : SieveRow) :=
  ⟨intervalGap5880,by decide +kernel⟩

private def coverGap6090 : CoverRow (⟨11,105,9196⟩ : SieveRow) :=
  ⟨intervalGap6090,by decide +kernel⟩

private def coverGap6300 : CoverRow (⟨11,105,9196⟩ : SieveRow) :=
  ⟨intervalGap6300,by decide +kernel⟩

private def coverGap6510 : CoverRow (⟨11,105,9196⟩ : SieveRow) :=
  ⟨intervalGap6510,by decide +kernel⟩

private def coverGap6720 : CoverRow (⟨11,105,9196⟩ : SieveRow) :=
  ⟨intervalGap6720,by decide +kernel⟩

private def coverGap7140 : CoverRow (⟨11,105,9196⟩ : SieveRow) :=
  ⟨intervalGap7140,by decide +kernel⟩

private def coverGap7350 : CoverRow (⟨11,105,9196⟩ : SieveRow) :=
  ⟨intervalGap7350,by decide +kernel⟩

private def coverGap7560 : CoverRow (⟨11,105,9196⟩ : SieveRow) :=
  ⟨intervalGap7560,by decide +kernel⟩

private def coverGap7770 : CoverRow (⟨11,105,9196⟩ : SieveRow) :=
  ⟨intervalGap7770,by decide +kernel⟩

private def coverGap7980 : CoverRow (⟨11,105,9196⟩ : SieveRow) :=
  ⟨intervalGap7980,by decide +kernel⟩

private def coverGap8190 : CoverRow (⟨11,105,9196⟩ : SieveRow) :=
  ⟨intervalGap8190,by decide +kernel⟩

private def coverGap8400 : CoverRow (⟨11,105,9196⟩ : SieveRow) :=
  ⟨intervalGap8400,by decide +kernel⟩

private def coverGap8610 : CoverRow (⟨11,105,9196⟩ : SieveRow) :=
  ⟨intervalGap8610,by decide +kernel⟩

private def coverGap8820 : CoverRow (⟨11,105,9196⟩ : SieveRow) :=
  ⟨intervalGap8820,by decide +kernel⟩

private def coverGap9030 : CoverRow (⟨11,105,9196⟩ : SieveRow) :=
  ⟨intervalGap9030,by decide +kernel⟩

def coverFamily11 : CoverFamily (⟨11,105,9196⟩ : SieveRow) :=
  ⟨[coverGap210,coverGap420,coverGap630,coverGap840,coverGap1050,coverGap1260,coverGap1470,coverGap1680,coverGap1890,coverGap2100,coverGap2520,coverGap2730,coverGap2940,coverGap3150,coverGap3360,coverGap3570,coverGap3780,coverGap3990,coverGap4200,coverGap4410,coverGap4830,coverGap5040,coverGap5250,coverGap5460,coverGap5670,coverGap5880,coverGap6090,coverGap6300,coverGap6510,coverGap6720,coverGap7140,coverGap7350,coverGap7560,coverGap7770,coverGap7980,coverGap8190,coverGap8400,coverGap8610,coverGap8820,coverGap9030],by decide +kernel⟩

end EricksonInterior

namespace EricksonInterior

private def coverGap2310 : CoverRow (⟨13,1155,16900⟩ : SieveRow) :=
  ⟨intervalGap2310,by decide +kernel⟩

private def coverGap4620 : CoverRow (⟨13,1155,16900⟩ : SieveRow) :=
  ⟨intervalGap4620,by decide +kernel⟩

private def coverGap6930 : CoverRow (⟨13,1155,16900⟩ : SieveRow) :=
  ⟨intervalGap6930,by decide +kernel⟩

private def coverGap9240 : CoverRow (⟨13,1155,16900⟩ : SieveRow) :=
  ⟨intervalGap9240,by decide +kernel⟩

private def coverGap11550 : CoverRow (⟨13,1155,16900⟩ : SieveRow) :=
  ⟨intervalGap11550,by decide +kernel⟩

private def coverGap13860 : CoverRow (⟨13,1155,16900⟩ : SieveRow) :=
  ⟨intervalGap13860,by decide +kernel⟩

private def coverGap16170 : CoverRow (⟨13,1155,16900⟩ : SieveRow) :=
  ⟨intervalGap16170,by decide +kernel⟩

def coverFamily13 : CoverFamily (⟨13,1155,16900⟩ : SieveRow) :=
  ⟨[coverGap2310,coverGap4620,coverGap6930,coverGap9240,coverGap11550,coverGap13860,coverGap16170],by decide +kernel⟩

end EricksonInterior

namespace EricksonInterior

private def coverGap30030 : CoverRow (⟨17,15015,35836⟩ : SieveRow) :=
  ⟨intervalGap30030,by decide +kernel⟩

def coverFamily17 : CoverFamily (⟨17,15015,35836⟩ : SieveRow) :=
  ⟨[coverGap30030],by decide +kernel⟩

end EricksonInterior

namespace EricksonInterior

def coverFamily19 : CoverFamily (⟨19,255255,218044⟩ : SieveRow) :=
  ⟨[],by decide +kernel⟩

end EricksonInterior

namespace EricksonInterior

def coverFamily23 : CoverFamily (⟨23,4849845,2223916⟩ : SieveRow) :=
  ⟨[],by decide +kernel⟩

end EricksonInterior

namespace EricksonInterior

theorem finite_choice {s : SieveRow} {g c m : Nat} (hs : s ∈ rows)
    (hg : g ∈ gaps s) (lo : firstColor g ≤ c) (hi : c ≤ lastColor s g)
    (hcm : c=m+g) : TriangleWitness c m ∨ IndexedWitness g c := by
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact choice_in_family coverFamily3 hg lo hi hcm
  · exact choice_in_family coverFamily5 hg lo hi hcm
  · exact choice_in_family coverFamily7 hg lo hi hcm
  · exact choice_in_family coverFamily11 hg lo hi hcm
  · exact choice_in_family coverFamily13 hg lo hi hcm
  · exact choice_in_family coverFamily17 hg lo hi hcm
  · exact choice_in_family coverFamily19 hg lo hi hcm
  · exact choice_in_family coverFamily23 hg lo hi hcm

end EricksonInterior

namespace EricksonInterior.Residual
open OMA.EricksonBoundary

def boxLo (w : MarkedCase) (i j : Nat) :=
  i*j + sideLo w.qa w.a w.r i + sideLo w.qb w.b w.s j + 1

def boxHi (w : MarkedCase) (i j : Nat) :=
  i*j + sideHi w.qa w.r i + sideHi w.qb w.s j + 1

private theorem monoLo (q : Bool) (n r j j' : Nat) (h : j≤j') :
    sideLo q n r j ≤ sideLo q n r j' := by
  cases q with
  | false => simp [sideLo] <;> omega
  | true =>
    change (if j=0 then 0 else 1) ≤ (if j'=0 then 0 else 1)
    split <;> split <;> omega

private theorem monoHi (q : Bool) (r j j' : Nat) (h : j≤j') :
    sideHi q r j ≤ sideHi q r j' := by
  cases q with
  | false => simp [sideHi] <;> omega
  | true =>
    change (if j=0 then 0 else 1) ≤ (if j'=0 then 0 else 1)
    split <;> split <;> omega

private theorem boxLo_mono (w : MarkedCase) (i j j' : Nat) (h : j≤j') :
    boxLo w i j ≤ boxLo w i j' := by
  have hm := Nat.mul_le_mul_left i h
  have hs := monoLo w.qb w.b w.s j j' h
  unfold boxLo
  omega

private theorem boxHi_mono (w : MarkedCase) (i j j' : Nat) (h : j≤j') :
    boxHi w i j ≤ boxHi w i j' := by
  have hm := Nat.mul_le_mul_left i h
  have hs := monoHi w.qb w.s j j' h
  unfold boxHi
  omega

def boxSplit (w : MarkedCase) (i : Nat) :=
  let k := w.m - (sideHi w.qa w.r i+1)
  let t := if k ≤ (i+1)*w.s then (k+i)/(i+1)
    else if i=0 then w.b+1 else (k-w.s+i-1)/i
  min (w.b+1) t

def rowOK (w : MarkedCase) (i : Nat) : Bool :=
  let t := boxSplit w i
  decide ((t=0 ∨ boxHi w i (t-1)<w.m) ∧ (w.b<t ∨ w.m<boxLo w i t))

def fastMarked (w : MarkedCase) : Bool :=
  decide (0 < w.a ∧ 0 < w.b ∧ w.r ≤ w.a ∧ w.s ≤ w.b ∧ w.c = w.a*w.b+(w.r+w.s)+1) &&
  (!w.qa || decide (w.r=1)) && (!w.qb || decide (w.s=1)) &&
  (List.range (w.a+1)).all (rowOK w)

private theorem rowOK_sound (w : MarkedCase) (i : Nat) (good : rowOK w i = true)
    (j : Nat) (h : j≤w.b) : w.m<boxLo w i j ∨ boxHi w i j<w.m := by
  let t := boxSplit w i
  change decide ((t=0 ∨ boxHi w i (t-1)<w.m) ∧ (w.b<t ∨ w.m<boxLo w i t))=true at good
  obtain ⟨upper,lower⟩ := of_decide_eq_true good
  by_cases hj : j<t
  · have le := boxHi_mono w i j (t-1) (by omega)
    exact Or.inr (by omega)
  · have le := boxLo_mono w i t j (by omega)
    exact Or.inl (by omega)

theorem fastMarked_sound {w : MarkedCase} (ok : fastMarked w=true) : markedEntry w=true := by
  unfold fastMarked at ok
  unfold markedEntry
  simp only [Bool.and_eq_true] at ok ⊢
  refine ⟨ok.1, List.all_eq_true.mpr ?_⟩
  intro i hi
  apply List.all_eq_true.mpr
  intro j hj
  apply decide_eq_true
  exact rowOK_sound w i (List.all_eq_true.mp ok.2 i hi) j (by have := List.mem_range.mp hj; omega)

def quick : Entry → Bool
  | .marked w => fastMarked w
  | e@(.hom _) => good e

theorem quick_sound {e : Entry} (h : quick e=true) : good e=true := by
  cases e with
  | marked w => exact fastMarked_sound h
  | hom w => exact h

end EricksonInterior.Residual

namespace EricksonInterior.Residual

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem good_b0 (j : Fin 16) : good ((b0)[j.val]!) = true := by
  match j with
  | ⟨0,_⟩ => exact @quick_sound (.marked ⟨12,8,3,3,1,1,true,true⟩) (by decide +kernel)
  | ⟨1,_⟩ => exact @quick_sound (.hom ⟨13,9,2,3,0,0,2,2,2⟩) (by decide +kernel)
  | ⟨2,_⟩ => exact @quick_sound (.marked ⟨14,10,2,4,2,3,false,false⟩) (by decide +kernel)
  | ⟨3,_⟩ => exact @quick_sound (.marked ⟨15,11,2,5,0,4,false,false⟩) (by decide +kernel)
  | ⟨4,_⟩ => exact @quick_sound (.hom ⟨15,9,1,4,0,0,2,2,2⟩) (by decide +kernel)
  | ⟨5,_⟩ => exact @quick_sound (.marked ⟨16,10,3,3,3,3,false,false⟩) (by decide +kernel)
  | ⟨6,_⟩ => exact @quick_sound (.marked ⟨17,11,3,4,0,4,false,false⟩) (by decide +kernel)
  | ⟨7,_⟩ => exact @quick_sound (.marked ⟨18,12,3,4,1,4,false,false⟩) (by decide +kernel)
  | ⟨8,_⟩ => exact @quick_sound (.marked ⟨19,13,3,4,2,4,false,false⟩) (by decide +kernel)
  | ⟨9,_⟩ => exact @quick_sound (.marked ⟨20,14,3,5,0,4,false,false⟩) (by decide +kernel)
  | ⟨10,_⟩ => exact @quick_sound (.marked ⟨21,15,3,5,0,5,false,false⟩) (by decide +kernel)
  | ⟨11,_⟩ => exact @quick_sound (.marked ⟨22,16,3,5,1,5,true,false⟩) (by decide +kernel)
  | ⟨12,_⟩ => exact @quick_sound (.marked ⟨23,17,4,5,0,2,false,false⟩) (by decide +kernel)
  | ⟨13,_⟩ => exact @quick_sound (.marked ⟨24,18,4,5,0,3,false,false⟩) (by decide +kernel)
  | ⟨14,_⟩ => exact @quick_sound (.marked ⟨25,19,4,5,0,4,false,false⟩) (by decide +kernel)
  | ⟨15,_⟩ => exact @quick_sound (.marked ⟨28,22,3,7,0,6,false,false⟩) (by decide +kernel)
  | ⟨n+16,h⟩ => omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem good_b1 (j : Fin 16) : good ((b1)[j.val]!) = true := by
  match j with
  | ⟨0,_⟩ => exact @quick_sound (.hom ⟨19,11,2,4,1,2,2,1,2⟩) (by decide +kernel)
  | ⟨1,_⟩ => exact @quick_sound (.hom ⟨20,12,2,4,0,1,2,2,2⟩) (by decide +kernel)
  | ⟨2,_⟩ => exact @quick_sound (.marked ⟨21,13,2,6,2,6,false,false⟩) (by decide +kernel)
  | ⟨3,_⟩ => exact @quick_sound (.marked ⟨24,16,3,7,1,1,true,false⟩) (by decide +kernel)
  | ⟨4,_⟩ => exact @quick_sound (.marked ⟨25,17,4,4,4,4,false,false⟩) (by decide +kernel)
  | ⟨5,_⟩ => exact @quick_sound (.marked ⟨24,14,3,7,1,1,true,true⟩) (by decide +kernel)
  | ⟨6,_⟩ => exact @quick_sound (.marked ⟨25,15,3,6,0,6,false,false⟩) (by decide +kernel)
  | ⟨7,_⟩ => exact @quick_sound (.marked ⟨26,16,3,6,1,6,true,false⟩) (by decide +kernel)
  | ⟨8,_⟩ => exact @quick_sound (.marked ⟨27,17,2,8,2,8,false,false⟩) (by decide +kernel)
  | ⟨9,_⟩ => exact @quick_sound (.marked ⟨32,22,2,10,2,9,false,false⟩) (by decide +kernel)
  | ⟨10,_⟩ => exact @quick_sound (.marked ⟨33,23,2,11,0,10,false,false⟩) (by decide +kernel)
  | ⟨11,_⟩ => exact @quick_sound (.marked ⟨27,15,4,5,1,5,false,false⟩) (by decide +kernel)
  | ⟨12,_⟩ => exact @quick_sound (.marked ⟨28,16,5,5,1,1,false,false⟩) (by decide +kernel)
  | ⟨13,_⟩ => exact @quick_sound (.hom ⟨29,17,0,7,0,0,2,2,0⟩) (by decide +kernel)
  | ⟨14,_⟩ => exact @quick_sound (.hom ⟨30,18,0,8,0,0,2,1,0⟩) (by decide +kernel)
  | ⟨15,_⟩ => exact @quick_sound (.hom ⟨31,19,1,7,0,1,2,1,2⟩) (by decide +kernel)
  | ⟨n+16,h⟩ => omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem good_b2 (j : Fin 16) : good ((b2)[j.val]!) = true := by
  match j with
  | ⟨0,_⟩ => exact @quick_sound (.hom ⟨32,20,2,6,1,2,2,1,2⟩) (by decide +kernel)
  | ⟨1,_⟩ => exact @quick_sound (.marked ⟨33,21,4,6,3,5,false,false⟩) (by decide +kernel)
  | ⟨2,_⟩ => exact @quick_sound (.marked ⟨34,22,4,7,0,5,false,false⟩) (by decide +kernel)
  | ⟨3,_⟩ => exact @quick_sound (.marked ⟨35,23,4,7,0,6,false,false⟩) (by decide +kernel)
  | ⟨4,_⟩ => exact @quick_sound (.marked ⟨38,26,5,7,1,1,true,true⟩) (by decide +kernel)
  | ⟨5,_⟩ => exact @quick_sound (.hom ⟨39,27,1,8,0,1,2,1,2⟩) (by decide +kernel)
  | ⟨6,_⟩ => exact @quick_sound (.hom ⟨40,28,2,7,1,2,2,1,2⟩) (by decide +kernel)
  | ⟨7,_⟩ => exact @quick_sound (.hom ⟨41,29,3,6,1,0,2,2,2⟩) (by decide +kernel)
  | ⟨8,_⟩ => exact @quick_sound (.hom ⟨42,30,3,6,1,1,2,2,2⟩) (by decide +kernel)
  | ⟨9,_⟩ => exact @quick_sound (.hom ⟨43,31,2,7,0,0,2,2,2⟩) (by decide +kernel)
  | ⟨10,_⟩ => exact @quick_sound (.hom ⟨44,32,2,7,0,1,2,2,2⟩) (by decide +kernel)
  | ⟨11,_⟩ => exact @quick_sound (.marked ⟨45,33,4,8,4,8,false,false⟩) (by decide +kernel)
  | ⟨12,_⟩ => exact @quick_sound (.marked ⟨46,34,4,9,0,9,false,false⟩) (by decide +kernel)
  | ⟨13,_⟩ => exact @quick_sound (.marked ⟨47,35,4,9,1,9,false,false⟩) (by decide +kernel)
  | ⟨14,_⟩ => exact @quick_sound (.marked ⟨48,36,4,9,2,9,false,false⟩) (by decide +kernel)
  | ⟨15,_⟩ => exact @quick_sound (.marked ⟨49,37,4,10,0,8,false,false⟩) (by decide +kernel)
  | ⟨n+16,h⟩ => omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem good_b3 (j : Fin 16) : good ((b3)[j.val]!) = true := by
  match j with
  | ⟨0,_⟩ => exact @quick_sound (.marked ⟨52,40,4,10,1,10,false,false⟩) (by decide +kernel)
  | ⟨1,_⟩ => exact @quick_sound (.marked ⟨53,41,4,10,2,10,false,false⟩) (by decide +kernel)
  | ⟨2,_⟩ => exact @quick_sound (.marked ⟨54,42,4,11,0,9,false,false⟩) (by decide +kernel)
  | ⟨3,_⟩ => exact @quick_sound (.marked ⟨55,43,4,11,0,10,false,false⟩) (by decide +kernel)
  | ⟨4,_⟩ => exact @quick_sound (.marked ⟨60,48,6,8,3,8,false,false⟩) (by decide +kernel)
  | ⟨5,_⟩ => exact @quick_sound (.marked ⟨61,49,6,8,4,8,false,false⟩) (by decide +kernel)
  | ⟨6,_⟩ => exact @quick_sound (.marked ⟨62,50,6,8,5,8,false,false⟩) (by decide +kernel)
  | ⟨7,_⟩ => exact @quick_sound (.marked ⟨63,51,4,12,4,10,false,false⟩) (by decide +kernel)
  | ⟨8,_⟩ => exact @quick_sound (.marked ⟨64,52,4,13,0,11,false,false⟩) (by decide +kernel)
  | ⟨9,_⟩ => exact @quick_sound (.marked ⟨65,53,4,13,0,12,false,false⟩) (by decide +kernel)
  | ⟨10,_⟩ => exact @quick_sound (.hom ⟨32,18,3,5,0,1,2,2,2⟩) (by decide +kernel)
  | ⟨11,_⟩ => exact @quick_sound (.marked ⟨33,19,2,10,2,10,false,false⟩) (by decide +kernel)
  | ⟨12,_⟩ => exact @quick_sound (.marked ⟨38,24,3,9,1,9,false,false⟩) (by decide +kernel)
  | ⟨13,_⟩ => exact @quick_sound (.marked ⟨39,25,2,12,2,12,false,false⟩) (by decide +kernel)
  | ⟨14,_⟩ => exact @quick_sound (.marked ⟨44,30,4,8,3,8,false,false⟩) (by decide +kernel)
  | ⟨15,_⟩ => exact @quick_sound (.marked ⟨45,31,2,14,2,14,false,false⟩) (by decide +kernel)
  | ⟨n+16,h⟩ => omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem good_b4 (j : Fin 16) : good ((b4)[j.val]!) = true := by
  match j with
  | ⟨0,_⟩ => exact @quick_sound (.marked ⟨38,22,5,7,1,1,true,true⟩) (by decide +kernel)
  | ⟨1,_⟩ => exact @quick_sound (.marked ⟨39,23,2,12,2,12,false,false⟩) (by decide +kernel)
  | ⟨2,_⟩ => exact @quick_sound (.marked ⟨44,28,5,7,1,7,false,false⟩) (by decide +kernel)
  | ⟨3,_⟩ => exact @quick_sound (.marked ⟨45,29,2,14,2,14,false,false⟩) (by decide +kernel)
  | ⟨4,_⟩ => exact @quick_sound (.hom ⟨39,21,1,8,0,1,2,1,2⟩) (by decide +kernel)
  | ⟨5,_⟩ => exact @quick_sound (.marked ⟨40,22,3,9,3,9,false,false⟩) (by decide +kernel)
  | ⟨6,_⟩ => exact @quick_sound (.marked ⟨41,23,3,10,0,10,false,false⟩) (by decide +kernel)
  | ⟨7,_⟩ => exact @quick_sound (.marked ⟨42,24,3,10,1,10,false,false⟩) (by decide +kernel)
  | ⟨8,_⟩ => exact @quick_sound (.marked ⟨43,25,3,10,2,10,false,false⟩) (by decide +kernel)
  | ⟨9,_⟩ => exact @quick_sound (.marked ⟨44,26,3,11,0,10,false,false⟩) (by decide +kernel)
  | ⟨10,_⟩ => exact @quick_sound (.marked ⟨45,27,3,11,0,11,false,false⟩) (by decide +kernel)
  | ⟨11,_⟩ => exact @quick_sound (.marked ⟨46,28,3,11,1,11,true,false⟩) (by decide +kernel)
  | ⟨12,_⟩ => exact @quick_sound (.marked ⟨47,29,4,11,1,1,true,true⟩) (by decide +kernel)
  | ⟨13,_⟩ => exact @quick_sound (.hom ⟨48,30,1,9,0,1,2,2,1⟩) (by decide +kernel)
  | ⟨14,_⟩ => exact @quick_sound (.marked ⟨49,31,6,6,6,6,false,false⟩) (by decide +kernel)
  | ⟨15,_⟩ => exact @quick_sound (.marked ⟨50,32,6,7,0,7,false,false⟩) (by decide +kernel)
  | ⟨n+16,h⟩ => omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem good_b5 (j : Fin 16) : good ((b5)[j.val]!) = true := by
  match j with
  | ⟨0,_⟩ => exact @quick_sound (.marked ⟨51,33,6,7,1,7,false,false⟩) (by decide +kernel)
  | ⟨1,_⟩ => exact @quick_sound (.marked ⟨52,34,3,12,3,12,false,false⟩) (by decide +kernel)
  | ⟨2,_⟩ => exact @quick_sound (.marked ⟨53,35,3,13,0,13,false,false⟩) (by decide +kernel)
  | ⟨3,_⟩ => exact @quick_sound (.marked ⟨54,36,3,13,1,13,false,false⟩) (by decide +kernel)
  | ⟨4,_⟩ => exact @quick_sound (.marked ⟨55,37,3,13,2,13,false,false⟩) (by decide +kernel)
  | ⟨5,_⟩ => exact @quick_sound (.marked ⟨60,42,4,12,0,11,false,false⟩) (by decide +kernel)
  | ⟨6,_⟩ => exact @quick_sound (.marked ⟨61,43,4,12,0,12,false,false⟩) (by decide +kernel)
  | ⟨7,_⟩ => exact @quick_sound (.marked ⟨62,44,4,12,1,12,false,false⟩) (by decide +kernel)
  | ⟨8,_⟩ => exact @quick_sound (.marked ⟨63,45,4,12,2,12,false,false⟩) (by decide +kernel)
  | ⟨9,_⟩ => exact @quick_sound (.marked ⟨64,46,3,15,3,15,false,false⟩) (by decide +kernel)
  | ⟨10,_⟩ => exact @quick_sound (.marked ⟨65,47,3,16,0,16,false,false⟩) (by decide +kernel)
  | ⟨11,_⟩ => exact @quick_sound (.marked ⟨70,52,3,17,1,17,true,false⟩) (by decide +kernel)
  | ⟨12,_⟩ => exact @quick_sound (.marked ⟨71,53,4,17,1,1,true,false⟩) (by decide +kernel)
  | ⟨13,_⟩ => exact @quick_sound (.marked ⟨72,54,6,10,1,10,false,false⟩) (by decide +kernel)
  | ⟨14,_⟩ => exact @quick_sound (.marked ⟨73,55,6,10,2,10,false,false⟩) (by decide +kernel)
  | ⟨15,_⟩ => exact @quick_sound (.marked ⟨74,56,6,10,3,10,false,false⟩) (by decide +kernel)
  | ⟨n+16,h⟩ => omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem good_b6 (j : Fin 16) : good ((b6)[j.val]!) = true := by
  match j with
  | ⟨0,_⟩ => exact @quick_sound (.marked ⟨75,57,3,18,3,17,false,false⟩) (by decide +kernel)
  | ⟨1,_⟩ => exact @quick_sound (.marked ⟨76,58,3,19,0,18,false,false⟩) (by decide +kernel)
  | ⟨2,_⟩ => exact @quick_sound (.marked ⟨43,23,5,7,0,7,false,false⟩) (by decide +kernel)
  | ⟨3,_⟩ => exact @quick_sound (.marked ⟨44,24,5,7,1,7,false,false⟩) (by decide +kernel)
  | ⟨4,_⟩ => exact @quick_sound (.marked ⟨45,25,2,14,2,14,false,false⟩) (by decide +kernel)
  | ⟨5,_⟩ => exact @quick_sound (.marked ⟨51,27,4,10,0,10,false,false⟩) (by decide +kernel)
  | ⟨6,_⟩ => exact @quick_sound (.marked ⟨52,28,4,10,1,10,true,false⟩) (by decide +kernel)
  | ⟨7,_⟩ => exact @quick_sound (.marked ⟨53,29,5,10,1,1,true,true⟩) (by decide +kernel)
  | ⟨8,_⟩ => exact @quick_sound (.hom ⟨54,30,2,8,0,1,2,2,2⟩) (by decide +kernel)
  | ⟨9,_⟩ => exact @quick_sound (.marked ⟨55,31,4,10,4,10,false,false⟩) (by decide +kernel)
  | ⟨10,_⟩ => exact @quick_sound (.marked ⟨60,36,6,8,4,7,false,false⟩) (by decide +kernel)
  | ⟨11,_⟩ => exact @quick_sound (.marked ⟨61,37,6,8,4,8,false,false⟩) (by decide +kernel)
  | ⟨12,_⟩ => exact @quick_sound (.marked ⟨62,38,6,9,0,7,false,false⟩) (by decide +kernel)
  | ⟨13,_⟩ => exact @quick_sound (.marked ⟨63,39,6,9,0,8,false,false⟩) (by decide +kernel)
  | ⟨14,_⟩ => exact @quick_sound (.marked ⟨64,40,6,9,0,9,false,false⟩) (by decide +kernel)
  | ⟨15,_⟩ => exact @quick_sound (.marked ⟨65,41,4,12,4,12,false,false⟩) (by decide +kernel)
  | ⟨n+16,h⟩ => omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem good_b7 (j : Fin 16) : good ((b7)[j.val]!) = true := by
  match j with
  | ⟨0,_⟩ => exact @quick_sound (.marked ⟨70,46,4,13,4,13,false,false⟩) (by decide +kernel)
  | ⟨1,_⟩ => exact @quick_sound (.marked ⟨71,47,4,14,0,14,false,false⟩) (by decide +kernel)
  | ⟨2,_⟩ => exact @quick_sound (.marked ⟨72,48,4,14,1,14,false,false⟩) (by decide +kernel)
  | ⟨3,_⟩ => exact @quick_sound (.marked ⟨73,49,4,14,2,14,false,false⟩) (by decide +kernel)
  | ⟨4,_⟩ => exact @quick_sound (.marked ⟨74,50,4,14,3,14,false,false⟩) (by decide +kernel)
  | ⟨5,_⟩ => exact @quick_sound (.marked ⟨75,51,4,14,4,14,false,false⟩) (by decide +kernel)
  | ⟨6,_⟩ => exact @quick_sound (.marked ⟨76,52,4,15,0,15,false,false⟩) (by decide +kernel)
  | ⟨7,_⟩ => exact @quick_sound (.marked ⟨77,53,4,15,1,15,true,false⟩) (by decide +kernel)
  | ⟨8,_⟩ => exact @quick_sound (.marked ⟨82,58,8,9,0,9,false,false⟩) (by decide +kernel)
  | ⟨9,_⟩ => exact @quick_sound (.marked ⟨83,59,8,9,1,9,false,false⟩) (by decide +kernel)
  | ⟨10,_⟩ => exact @quick_sound (.marked ⟨84,60,8,9,2,9,false,false⟩) (by decide +kernel)
  | ⟨11,_⟩ => exact @quick_sound (.marked ⟨85,61,4,16,4,16,false,false⟩) (by decide +kernel)
  | ⟨12,_⟩ => exact @quick_sound (.marked ⟨102,78,6,14,3,14,false,false⟩) (by decide +kernel)
  | ⟨13,_⟩ => exact @quick_sound (.marked ⟨103,79,6,15,0,12,false,false⟩) (by decide +kernel)
  | ⟨14,_⟩ => exact @quick_sound (.marked ⟨104,80,6,15,0,13,false,false⟩) (by decide +kernel)
  | ⟨15,_⟩ => exact @quick_sound (.marked ⟨105,81,4,20,4,20,false,false⟩) (by decide +kernel)
  | ⟨n+16,h⟩ => omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem good_b8 (j : Fin 16) : good ((b8)[j.val]!) = true := by
  match j with
  | ⟨0,_⟩ => exact @quick_sound (.marked ⟨106,82,4,21,0,21,false,false⟩) (by decide +kernel)
  | ⟨1,_⟩ => exact @quick_sound (.marked ⟨107,83,4,21,1,21,false,false⟩) (by decide +kernel)
  | ⟨2,_⟩ => exact @quick_sound (.marked ⟨108,84,4,21,2,21,false,false⟩) (by decide +kernel)
  | ⟨3,_⟩ => exact @quick_sound (.marked ⟨109,85,4,21,3,21,false,false⟩) (by decide +kernel)
  | ⟨4,_⟩ => exact @quick_sound (.marked ⟨110,86,4,21,4,21,false,false⟩) (by decide +kernel)
  | ⟨5,_⟩ => exact @quick_sound (.marked ⟨111,87,4,22,0,22,false,false⟩) (by decide +kernel)
  | ⟨6,_⟩ => exact @quick_sound (.marked ⟨112,88,4,22,1,22,false,false⟩) (by decide +kernel)
  | ⟨7,_⟩ => exact @quick_sound (.marked ⟨113,89,4,22,2,22,false,false⟩) (by decide +kernel)
  | ⟨8,_⟩ => exact @quick_sound (.marked ⟨114,90,4,22,3,22,false,false⟩) (by decide +kernel)
  | ⟨9,_⟩ => exact @quick_sound (.marked ⟨115,91,4,22,4,22,false,false⟩) (by decide +kernel)
  | ⟨10,_⟩ => exact @quick_sound (.marked ⟨63,33,6,8,6,8,false,false⟩) (by decide +kernel)
  | ⟨11,_⟩ => exact @quick_sound (.marked ⟨64,34,3,15,3,15,false,false⟩) (by decide +kernel)
  | ⟨12,_⟩ => exact @quick_sound (.marked ⟨65,35,3,16,0,16,false,false⟩) (by decide +kernel)
  | ⟨13,_⟩ => exact @quick_sound (.marked ⟨66,36,3,16,1,16,false,false⟩) (by decide +kernel)
  | ⟨14,_⟩ => exact @quick_sound (.marked ⟨67,37,3,16,2,16,false,false⟩) (by decide +kernel)
  | ⟨15,_⟩ => exact @quick_sound (.marked ⟨68,38,3,17,0,16,false,false⟩) (by decide +kernel)
  | ⟨n+16,h⟩ => omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem good_b9 (j : Fin 16) : good ((b9)[j.val]!) = true := by
  match j with
  | ⟨0,_⟩ => exact @quick_sound (.marked ⟨69,39,3,17,0,17,false,false⟩) (by decide +kernel)
  | ⟨1,_⟩ => exact @quick_sound (.marked ⟨70,40,3,17,1,17,true,false⟩) (by decide +kernel)
  | ⟨2,_⟩ => exact @quick_sound (.marked ⟨71,41,4,17,1,1,true,true⟩) (by decide +kernel)
  | ⟨3,_⟩ => exact @quick_sound (.hom ⟨72,42,5,8,1,1,2,1,2⟩) (by decide +kernel)
  | ⟨4,_⟩ => exact @quick_sound (.hom ⟨73,43,5,11,2,2,2,1,1⟩) (by decide +kernel)
  | ⟨5,_⟩ => exact @quick_sound (.hom ⟨74,44,6,11,2,1,2,1,1⟩) (by decide +kernel)
  | ⟨6,_⟩ => exact @quick_sound (.hom ⟨75,45,3,17,2,2,0,2,2⟩) (by decide +kernel)
  | ⟨7,_⟩ => exact @quick_sound (.marked ⟨76,46,3,18,3,18,false,false⟩) (by decide +kernel)
  | ⟨8,_⟩ => exact @quick_sound (.marked ⟨77,47,3,19,0,19,false,false⟩) (by decide +kernel)
  | ⟨9,_⟩ => exact @quick_sound (.marked ⟨82,52,3,20,1,20,true,false⟩) (by decide +kernel)
  | ⟨10,_⟩ => exact @quick_sound (.marked ⟨83,53,4,20,1,1,true,true⟩) (by decide +kernel)
  | ⟨11,_⟩ => exact @quick_sound (.marked ⟨84,54,8,9,2,9,false,false⟩) (by decide +kernel)
  | ⟨12,_⟩ => exact @quick_sound (.marked ⟨85,55,9,9,1,2,false,false⟩) (by decide +kernel)
  | ⟨13,_⟩ => exact @quick_sound (.marked ⟨86,56,7,10,5,10,false,false⟩) (by decide +kernel)
  | ⟨14,_⟩ => exact @quick_sound (.marked ⟨87,57,7,10,6,10,false,false⟩) (by decide +kernel)
  | ⟨15,_⟩ => exact @quick_sound (.marked ⟨88,58,3,21,3,21,false,false⟩) (by decide +kernel)
  | ⟨n+16,h⟩ => omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem good_b10 (j : Fin 16) : good ((b10)[j.val]!) = true := by
  match j with
  | ⟨0,_⟩ => exact @quick_sound (.marked ⟨89,59,3,22,0,22,false,false⟩) (by decide +kernel)
  | ⟨1,_⟩ => exact @quick_sound (.marked ⟨90,60,3,22,1,22,false,false⟩) (by decide +kernel)
  | ⟨2,_⟩ => exact @quick_sound (.marked ⟨91,61,3,22,2,22,false,false⟩) (by decide +kernel)
  | ⟨3,_⟩ => exact @quick_sound (.marked ⟨96,66,6,13,4,13,false,false⟩) (by decide +kernel)
  | ⟨4,_⟩ => exact @quick_sound (.marked ⟨97,67,6,13,5,13,false,false⟩) (by decide +kernel)
  | ⟨5,_⟩ => exact @quick_sound (.marked ⟨98,68,6,14,0,13,false,false⟩) (by decide +kernel)
  | ⟨6,_⟩ => exact @quick_sound (.marked ⟨99,69,6,14,0,14,false,false⟩) (by decide +kernel)
  | ⟨7,_⟩ => exact @quick_sound (.marked ⟨100,70,3,24,3,24,false,false⟩) (by decide +kernel)
  | ⟨8,_⟩ => exact @quick_sound (.marked ⟨101,71,3,25,0,25,false,false⟩) (by decide +kernel)
  | ⟨9,_⟩ => exact @quick_sound (.marked ⟨102,72,3,25,1,25,false,false⟩) (by decide +kernel)
  | ⟨10,_⟩ => exact @quick_sound (.marked ⟨103,73,3,25,2,25,false,false⟩) (by decide +kernel)
  | ⟨11,_⟩ => exact @quick_sound (.marked ⟨104,74,3,26,0,25,false,false⟩) (by decide +kernel)
  | ⟨12,_⟩ => exact @quick_sound (.marked ⟨105,75,3,26,0,26,false,false⟩) (by decide +kernel)
  | ⟨13,_⟩ => exact @quick_sound (.marked ⟨106,76,3,26,1,26,true,false⟩) (by decide +kernel)
  | ⟨14,_⟩ => exact @quick_sound (.marked ⟨107,77,4,26,1,1,true,true⟩) (by decide +kernel)
  | ⟨15,_⟩ => exact @quick_sound (.marked ⟨108,78,6,15,6,11,false,false⟩) (by decide +kernel)
  | ⟨n+16,h⟩ => omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem good_b11 (j : Fin 16) : good ((b11)[j.val]!) = true := by
  match j with
  | ⟨0,_⟩ => exact @quick_sound (.marked ⟨109,79,6,16,0,12,false,false⟩) (by decide +kernel)
  | ⟨1,_⟩ => exact @quick_sound (.marked ⟨110,80,6,16,0,13,false,false⟩) (by decide +kernel)
  | ⟨2,_⟩ => exact @quick_sound (.marked ⟨111,81,6,16,0,14,false,false⟩) (by decide +kernel)
  | ⟨3,_⟩ => exact @quick_sound (.marked ⟨112,82,3,27,3,27,false,false⟩) (by decide +kernel)
  | ⟨4,_⟩ => exact @quick_sound (.marked ⟨113,83,3,28,0,28,false,false⟩) (by decide +kernel)
  | ⟨5,_⟩ => exact @quick_sound (.marked ⟨114,84,3,28,1,28,false,false⟩) (by decide +kernel)
  | ⟨6,_⟩ => exact @quick_sound (.marked ⟨115,85,3,28,2,28,false,false⟩) (by decide +kernel)
  | ⟨7,_⟩ => exact @quick_sound (.marked ⟨116,86,3,29,0,28,false,false⟩) (by decide +kernel)
  | ⟨8,_⟩ => exact @quick_sound (.marked ⟨117,87,3,29,0,29,false,false⟩) (by decide +kernel)
  | ⟨9,_⟩ => exact @quick_sound (.marked ⟨118,88,3,29,1,29,true,false⟩) (by decide +kernel)
  | ⟨10,_⟩ => exact @quick_sound (.marked ⟨119,89,4,29,1,1,true,false⟩) (by decide +kernel)
  | ⟨11,_⟩ => exact @quick_sound (.hom ⟨75,39,3,9,1,1,2,2,2⟩) (by decide +kernel)
  | ⟨12,_⟩ => exact @quick_sound (.hom ⟨76,40,2,10,0,0,2,2,2⟩) (by decide +kernel)
  | ⟨13,_⟩ => exact @quick_sound (.marked ⟨77,41,6,10,6,10,false,false⟩) (by decide +kernel)
  | ⟨14,_⟩ => exact @quick_sound (.marked ⟨82,46,7,10,1,10,true,false⟩) (by decide +kernel)
  | ⟨15,_⟩ => exact @quick_sound (.marked ⟨83,47,8,10,1,1,true,true⟩) (by decide +kernel)
  | ⟨n+16,h⟩ => omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem good_b12 (j : Fin 16) : good ((b12)[j.val]!) = true := by
  match j with
  | ⟨0,_⟩ => exact @quick_sound (.hom ⟨84,48,2,13,1,2,2,1,1⟩) (by decide +kernel)
  | ⟨1,_⟩ => exact @quick_sound (.marked ⟨85,49,4,16,4,16,false,false⟩) (by decide +kernel)
  | ⟨2,_⟩ => exact @quick_sound (.hom ⟨92,56,5,9,1,0,2,2,2⟩) (by decide +kernel)
  | ⟨3,_⟩ => exact @quick_sound (.marked ⟨93,57,4,18,3,17,false,false⟩) (by decide +kernel)
  | ⟨4,_⟩ => exact @quick_sound (.marked ⟨94,58,4,19,0,17,false,false⟩) (by decide +kernel)
  | ⟨5,_⟩ => exact @quick_sound (.marked ⟨95,59,4,19,0,18,false,false⟩) (by decide +kernel)
  | ⟨6,_⟩ => exact @quick_sound (.marked ⟨102,66,6,14,3,14,false,false⟩) (by decide +kernel)
  | ⟨7,_⟩ => exact @quick_sound (.marked ⟨103,67,6,14,4,14,false,false⟩) (by decide +kernel)
  | ⟨8,_⟩ => exact @quick_sound (.marked ⟨104,68,6,15,0,13,false,false⟩) (by decide +kernel)
  | ⟨9,_⟩ => exact @quick_sound (.marked ⟨105,69,4,20,4,20,false,false⟩) (by decide +kernel)
  | ⟨10,_⟩ => exact @quick_sound (.marked ⟨106,70,4,21,0,21,false,false⟩) (by decide +kernel)
  | ⟨11,_⟩ => exact @quick_sound (.marked ⟨107,71,4,21,1,21,false,false⟩) (by decide +kernel)
  | ⟨12,_⟩ => exact @quick_sound (.marked ⟨108,72,4,21,2,21,false,false⟩) (by decide +kernel)
  | ⟨13,_⟩ => exact @quick_sound (.marked ⟨109,73,4,21,3,21,false,false⟩) (by decide +kernel)
  | ⟨14,_⟩ => exact @quick_sound (.marked ⟨110,74,4,22,0,21,false,false⟩) (by decide +kernel)
  | ⟨15,_⟩ => exact @quick_sound (.marked ⟨111,75,4,22,0,22,false,false⟩) (by decide +kernel)
  | ⟨n+16,h⟩ => omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem good_b13 (j : Fin 16) : good ((b13)[j.val]!) = true := by
  match j with
  | ⟨0,_⟩ => exact @quick_sound (.marked ⟨112,76,4,22,1,22,false,false⟩) (by decide +kernel)
  | ⟨1,_⟩ => exact @quick_sound (.marked ⟨113,77,4,22,2,22,false,false⟩) (by decide +kernel)
  | ⟨2,_⟩ => exact @quick_sound (.marked ⟨114,78,4,23,0,21,false,false⟩) (by decide +kernel)
  | ⟨3,_⟩ => exact @quick_sound (.marked ⟨115,79,4,23,0,22,false,false⟩) (by decide +kernel)
  | ⟨4,_⟩ => exact @quick_sound (.marked ⟨140,104,6,20,0,19,false,false⟩) (by decide +kernel)
  | ⟨5,_⟩ => exact @quick_sound (.marked ⟨141,105,6,20,0,20,false,false⟩) (by decide +kernel)
  | ⟨6,_⟩ => exact @quick_sound (.marked ⟨142,106,6,20,1,20,false,false⟩) (by decide +kernel)
  | ⟨7,_⟩ => exact @quick_sound (.marked ⟨143,107,6,20,2,20,false,false⟩) (by decide +kernel)
  | ⟨8,_⟩ => exact @quick_sound (.marked ⟨166,130,4,33,0,33,false,false⟩) (by decide +kernel)
  | ⟨9,_⟩ => exact @quick_sound (.marked ⟨167,131,4,33,1,33,false,false⟩) (by decide +kernel)
  | ⟨10,_⟩ => exact @quick_sound (.marked ⟨168,132,4,34,0,31,false,false⟩) (by decide +kernel)
  | ⟨11,_⟩ => exact @quick_sound (.marked ⟨169,133,4,34,0,32,false,false⟩) (by decide +kernel)
  | ⟨12,_⟩ => exact @quick_sound (.marked ⟨170,134,4,34,0,33,false,false⟩) (by decide +kernel)
  | ⟨13,_⟩ => exact @quick_sound (.marked ⟨171,135,4,34,0,34,false,false⟩) (by decide +kernel)
  | ⟨14,_⟩ => exact @quick_sound (.marked ⟨172,136,4,34,1,34,false,false⟩) (by decide +kernel)
  | ⟨15,_⟩ => exact @quick_sound (.marked ⟨173,137,4,35,0,32,false,false⟩) (by decide +kernel)
  | ⟨n+16,h⟩ => omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem good_b14 (j : Fin 16) : good ((b14)[j.val]!) = true := by
  match j with
  | ⟨0,_⟩ => exact @quick_sound (.marked ⟨174,138,4,35,0,33,false,false⟩) (by decide +kernel)
  | ⟨1,_⟩ => exact @quick_sound (.marked ⟨175,139,4,35,0,34,false,false⟩) (by decide +kernel)
  | ⟨2,_⟩ => exact @quick_sound (.marked ⟨92,50,3,23,0,22,false,false⟩) (by decide +kernel)
  | ⟨3,_⟩ => exact @quick_sound (.marked ⟨93,51,3,23,0,23,false,false⟩) (by decide +kernel)
  | ⟨4,_⟩ => exact @quick_sound (.marked ⟨94,52,3,23,1,23,true,false⟩) (by decide +kernel)
  | ⟨5,_⟩ => exact @quick_sound (.marked ⟨95,53,4,23,1,1,true,true⟩) (by decide +kernel)
  | ⟨6,_⟩ => exact @quick_sound (.marked ⟨102,60,3,25,1,25,false,false⟩) (by decide +kernel)
  | ⟨7,_⟩ => exact @quick_sound (.marked ⟨103,61,3,25,2,25,false,false⟩) (by decide +kernel)
  | ⟨8,_⟩ => exact @quick_sound (.marked ⟨104,62,3,26,0,25,false,false⟩) (by decide +kernel)
  | ⟨9,_⟩ => exact @quick_sound (.marked ⟨105,63,3,26,0,26,false,false⟩) (by decide +kernel)
  | ⟨10,_⟩ => exact @quick_sound (.marked ⟨106,64,3,26,1,26,true,false⟩) (by decide +kernel)
  | ⟨11,_⟩ => exact @quick_sound (.marked ⟨107,65,4,26,1,1,true,true⟩) (by decide +kernel)
  | ⟨12,_⟩ => exact @quick_sound (.marked ⟨108,66,9,11,0,8,false,false⟩) (by decide +kernel)
  | ⟨13,_⟩ => exact @quick_sound (.marked ⟨109,67,9,11,0,9,false,false⟩) (by decide +kernel)
  | ⟨14,_⟩ => exact @quick_sound (.marked ⟨110,68,9,11,0,10,false,false⟩) (by decide +kernel)
  | ⟨15,_⟩ => exact @quick_sound (.marked ⟨111,69,9,11,0,11,false,false⟩) (by decide +kernel)
  | ⟨n+16,h⟩ => omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem good_b15 (j : Fin 16) : good ((b15)[j.val]!) = true := by
  match j with
  | ⟨0,_⟩ => exact @quick_sound (.marked ⟨112,70,3,27,3,27,false,false⟩) (by decide +kernel)
  | ⟨1,_⟩ => exact @quick_sound (.marked ⟨113,71,3,28,0,28,false,false⟩) (by decide +kernel)
  | ⟨2,_⟩ => exact @quick_sound (.marked ⟨114,72,3,28,1,28,false,false⟩) (by decide +kernel)
  | ⟨3,_⟩ => exact @quick_sound (.marked ⟨115,73,3,28,2,28,false,false⟩) (by decide +kernel)
  | ⟨4,_⟩ => exact @quick_sound (.marked ⟨134,92,7,16,5,16,false,false⟩) (by decide +kernel)
  | ⟨5,_⟩ => exact @quick_sound (.marked ⟨135,93,4,26,4,26,false,false⟩) (by decide +kernel)
  | ⟨6,_⟩ => exact @quick_sound (.marked ⟨136,94,3,33,3,33,false,false⟩) (by decide +kernel)
  | ⟨7,_⟩ => exact @quick_sound (.marked ⟨137,95,3,34,0,34,false,false⟩) (by decide +kernel)
  | ⟨8,_⟩ => exact @quick_sound (.marked ⟨138,96,3,34,1,34,false,false⟩) (by decide +kernel)
  | ⟨9,_⟩ => exact @quick_sound (.marked ⟨139,97,3,34,2,34,false,false⟩) (by decide +kernel)
  | ⟨10,_⟩ => exact @quick_sound (.marked ⟨140,98,3,35,0,34,false,false⟩) (by decide +kernel)
  | ⟨11,_⟩ => exact @quick_sound (.marked ⟨141,99,3,35,0,35,false,false⟩) (by decide +kernel)
  | ⟨12,_⟩ => exact @quick_sound (.marked ⟨142,100,3,35,1,35,true,false⟩) (by decide +kernel)
  | ⟨13,_⟩ => exact @quick_sound (.marked ⟨143,101,4,35,1,1,true,true⟩) (by decide +kernel)
  | ⟨14,_⟩ => exact @quick_sound (.marked ⟨166,124,3,41,1,41,true,false⟩) (by decide +kernel)
  | ⟨15,_⟩ => exact @quick_sound (.marked ⟨167,125,4,41,1,1,true,false⟩) (by decide +kernel)
  | ⟨n+16,h⟩ => omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem good_b16 (j : Fin 16) : good ((b16)[j.val]!) = true := by
  match j with
  | ⟨0,_⟩ => exact @quick_sound (.marked ⟨168,126,5,33,1,1,true,true⟩) (by decide +kernel)
  | ⟨1,_⟩ => exact @quick_sound (.marked ⟨169,127,10,15,3,15,false,false⟩) (by decide +kernel)
  | ⟨2,_⟩ => exact @quick_sound (.marked ⟨102,54,8,11,2,11,false,false⟩) (by decide +kernel)
  | ⟨3,_⟩ => exact @quick_sound (.marked ⟨103,55,9,11,1,2,true,false⟩) (by decide +kernel)
  | ⟨4,_⟩ => exact @quick_sound (.hom ⟨104,56,4,14,2,2,2,1,1⟩) (by decide +kernel)
  | ⟨5,_⟩ => exact @quick_sound (.marked ⟨105,57,6,14,6,14,false,false⟩) (by decide +kernel)
  | ⟨6,_⟩ => exact @quick_sound (.marked ⟨106,58,6,15,0,15,false,false⟩) (by decide +kernel)
  | ⟨7,_⟩ => exact @quick_sound (.marked ⟨107,59,6,15,1,15,false,false⟩) (by decide +kernel)
  | ⟨8,_⟩ => exact @quick_sound (.marked ⟨108,60,6,15,2,15,false,false⟩) (by decide +kernel)
  | ⟨9,_⟩ => exact @quick_sound (.marked ⟨109,61,4,21,3,21,false,false⟩) (by decide +kernel)
  | ⟨10,_⟩ => exact @quick_sound (.marked ⟨110,62,4,22,0,21,false,false⟩) (by decide +kernel)
  | ⟨11,_⟩ => exact @quick_sound (.marked ⟨111,63,4,22,0,22,false,false⟩) (by decide +kernel)
  | ⟨12,_⟩ => exact @quick_sound (.marked ⟨112,64,4,22,1,22,true,false⟩) (by decide +kernel)
  | ⟨13,_⟩ => exact @quick_sound (.marked ⟨113,65,5,22,1,1,true,true⟩) (by decide +kernel)
  | ⟨14,_⟩ => exact @quick_sound (.marked ⟨114,66,8,13,0,9,false,false⟩) (by decide +kernel)
  | ⟨15,_⟩ => exact @quick_sound (.marked ⟨115,67,4,22,4,22,false,false⟩) (by decide +kernel)
  | ⟨n+16,h⟩ => omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem good_b17 (j : Fin 16) : good ((b17)[j.val]!) = true := by
  match j with
  | ⟨0,_⟩ => exact @quick_sound (.marked ⟨134,86,4,26,3,26,false,false⟩) (by decide +kernel)
  | ⟨1,_⟩ => exact @quick_sound (.marked ⟨135,87,4,27,0,26,false,false⟩) (by decide +kernel)
  | ⟨2,_⟩ => exact @quick_sound (.marked ⟨136,88,4,27,0,27,false,false⟩) (by decide +kernel)
  | ⟨3,_⟩ => exact @quick_sound (.marked ⟨137,89,4,27,1,27,true,false⟩) (by decide +kernel)
  | ⟨4,_⟩ => exact @quick_sound (.marked ⟨138,90,5,27,1,1,true,true⟩) (by decide +kernel)
  | ⟨5,_⟩ => exact @quick_sound (.marked ⟨139,91,6,19,5,19,false,false⟩) (by decide +kernel)
  | ⟨6,_⟩ => exact @quick_sound (.marked ⟨140,92,6,19,6,19,false,false⟩) (by decide +kernel)
  | ⟨7,_⟩ => exact @quick_sound (.marked ⟨141,93,6,20,0,20,false,false⟩) (by decide +kernel)
  | ⟨8,_⟩ => exact @quick_sound (.marked ⟨142,94,6,20,1,20,false,false⟩) (by decide +kernel)
  | ⟨9,_⟩ => exact @quick_sound (.marked ⟨143,95,6,20,2,20,false,false⟩) (by decide +kernel)
  | ⟨10,_⟩ => exact @quick_sound (.marked ⟨144,96,6,20,3,20,false,false⟩) (by decide +kernel)
  | ⟨11,_⟩ => exact @quick_sound (.marked ⟨145,97,4,28,4,28,false,false⟩) (by decide +kernel)
  | ⟨12,_⟩ => exact @quick_sound (.marked ⟨170,122,4,34,0,33,false,false⟩) (by decide +kernel)
  | ⟨13,_⟩ => exact @quick_sound (.marked ⟨171,123,4,34,0,34,false,false⟩) (by decide +kernel)
  | ⟨14,_⟩ => exact @quick_sound (.marked ⟨172,124,4,34,1,34,false,false⟩) (by decide +kernel)
  | ⟨15,_⟩ => exact @quick_sound (.marked ⟨173,125,4,34,2,34,false,false⟩) (by decide +kernel)
  | ⟨n+16,h⟩ => omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem good_b18 (j : Fin 16) : good ((b18)[j.val]!) = true := by
  match j with
  | ⟨0,_⟩ => exact @quick_sound (.marked ⟨174,126,4,34,3,34,false,false⟩) (by decide +kernel)
  | ⟨1,_⟩ => exact @quick_sound (.marked ⟨175,127,4,35,0,34,false,false⟩) (by decide +kernel)
  | ⟨2,_⟩ => exact @quick_sound (.marked ⟨198,150,5,39,1,1,true,true⟩) (by decide +kernel)
  | ⟨3,_⟩ => exact @quick_sound (.marked ⟨199,151,6,28,2,28,false,false⟩) (by decide +kernel)
  | ⟨4,_⟩ => exact @quick_sound (.marked ⟨200,152,6,28,3,28,false,false⟩) (by decide +kernel)
  | ⟨5,_⟩ => exact @quick_sound (.marked ⟨201,153,6,28,4,28,false,false⟩) (by decide +kernel)
  | ⟨6,_⟩ => exact @quick_sound (.marked ⟨202,154,6,28,5,28,false,false⟩) (by decide +kernel)
  | ⟨7,_⟩ => exact @quick_sound (.marked ⟨203,155,6,28,6,28,false,false⟩) (by decide +kernel)
  | ⟨8,_⟩ => exact @quick_sound (.marked ⟨204,156,6,29,0,29,false,false⟩) (by decide +kernel)
  | ⟨9,_⟩ => exact @quick_sound (.marked ⟨205,157,4,40,4,40,false,false⟩) (by decide +kernel)
  | ⟨10,_⟩ => exact @quick_sound (.marked ⟨230,182,4,46,0,45,false,false⟩) (by decide +kernel)
  | ⟨11,_⟩ => exact @quick_sound (.marked ⟨231,183,4,46,0,46,false,false⟩) (by decide +kernel)
  | ⟨12,_⟩ => exact @quick_sound (.marked ⟨232,184,4,46,1,46,false,false⟩) (by decide +kernel)
  | ⟨13,_⟩ => exact @quick_sound (.marked ⟨233,185,4,46,2,46,false,false⟩) (by decide +kernel)
  | ⟨14,_⟩ => exact @quick_sound (.marked ⟨234,186,4,46,3,46,false,false⟩) (by decide +kernel)
  | ⟨15,_⟩ => exact @quick_sound (.marked ⟨235,187,4,47,0,46,false,false⟩) (by decide +kernel)
  | ⟨n+16,h⟩ => omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem good_b19 (j : Fin 16) : good ((b19)[j.val]!) = true := by
  match j with
  | ⟨0,_⟩ => exact @quick_sound (.marked ⟨111,57,6,15,5,15,false,false⟩) (by decide +kernel)
  | ⟨1,_⟩ => exact @quick_sound (.marked ⟨112,58,3,27,3,27,false,false⟩) (by decide +kernel)
  | ⟨2,_⟩ => exact @quick_sound (.marked ⟨113,59,3,28,0,28,false,false⟩) (by decide +kernel)
  | ⟨3,_⟩ => exact @quick_sound (.marked ⟨114,60,3,28,1,28,false,false⟩) (by decide +kernel)
  | ⟨4,_⟩ => exact @quick_sound (.marked ⟨115,61,3,28,2,28,false,false⟩) (by decide +kernel)
  | ⟨5,_⟩ => exact @quick_sound (.marked ⟨140,86,3,35,0,34,false,false⟩) (by decide +kernel)
  | ⟨6,_⟩ => exact @quick_sound (.marked ⟨141,87,3,35,0,35,false,false⟩) (by decide +kernel)
  | ⟨7,_⟩ => exact @quick_sound (.marked ⟨142,88,3,35,1,35,true,false⟩) (by decide +kernel)
  | ⟨8,_⟩ => exact @quick_sound (.marked ⟨143,89,4,35,1,1,true,true⟩) (by decide +kernel)
  | ⟨9,_⟩ => exact @quick_sound (.marked ⟨170,116,9,17,0,16,false,false⟩) (by decide +kernel)
  | ⟨10,_⟩ => exact @quick_sound (.marked ⟨171,117,9,17,0,17,false,false⟩) (by decide +kernel)
  | ⟨11,_⟩ => exact @quick_sound (.marked ⟨172,118,3,42,3,42,false,false⟩) (by decide +kernel)
  | ⟨12,_⟩ => exact @quick_sound (.marked ⟨173,119,3,43,0,43,false,false⟩) (by decide +kernel)
  | ⟨13,_⟩ => exact @quick_sound (.marked ⟨174,120,3,43,1,43,false,false⟩) (by decide +kernel)
  | ⟨14,_⟩ => exact @quick_sound (.marked ⟨175,121,3,43,2,43,false,false⟩) (by decide +kernel)
  | ⟨15,_⟩ => exact @quick_sound (.marked ⟨198,144,3,49,1,49,false,false⟩) (by decide +kernel)
  | ⟨n+16,h⟩ => omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem good_b20 (j : Fin 16) : good ((b20)[j.val]!) = true := by
  match j with
  | ⟨0,_⟩ => exact @quick_sound (.marked ⟨199,145,3,49,2,49,false,false⟩) (by decide +kernel)
  | ⟨1,_⟩ => exact @quick_sound (.marked ⟨200,146,3,50,0,49,false,false⟩) (by decide +kernel)
  | ⟨2,_⟩ => exact @quick_sound (.marked ⟨201,147,3,50,0,50,false,false⟩) (by decide +kernel)
  | ⟨3,_⟩ => exact @quick_sound (.marked ⟨202,148,3,50,1,50,true,false⟩) (by decide +kernel)
  | ⟨4,_⟩ => exact @quick_sound (.marked ⟨203,149,4,50,1,1,true,true⟩) (by decide +kernel)
  | ⟨5,_⟩ => exact @quick_sound (.hom ⟨126,66,4,12,2,2,2,1,2⟩) (by decide +kernel)
  | ⟨6,_⟩ => exact @quick_sound (.marked ⟨127,67,7,15,6,15,false,false⟩) (by decide +kernel)
  | ⟨7,_⟩ => exact @quick_sound (.marked ⟨128,68,7,16,0,15,false,false⟩) (by decide +kernel)
  | ⟨8,_⟩ => exact @quick_sound (.marked ⟨129,69,7,16,0,16,false,false⟩) (by decide +kernel)
  | ⟨9,_⟩ => exact @quick_sound (.marked ⟨130,70,7,16,1,16,false,false⟩) (by decide +kernel)
  | ⟨10,_⟩ => exact @quick_sound (.marked ⟨131,71,8,16,1,1,false,true⟩) (by decide +kernel)
  | ⟨11,_⟩ => exact @quick_sound (.hom ⟨132,72,3,13,0,1,2,2,2⟩) (by decide +kernel)
  | ⟨12,_⟩ => exact @quick_sound (.marked ⟨133,73,6,18,6,18,false,false⟩) (by decide +kernel)
  | ⟨13,_⟩ => exact @quick_sound (.hom ⟨140,80,5,12,0,1,2,2,2⟩) (by decide +kernel)
  | ⟨14,_⟩ => exact @quick_sound (.hom ⟨141,81,5,12,1,1,2,2,2⟩) (by decide +kernel)
  | ⟨15,_⟩ => exact @quick_sound (.marked ⟨142,82,10,12,9,12,false,false⟩) (by decide +kernel)
  | ⟨n+16,h⟩ => omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem good_b21 (j : Fin 16) : good ((b21)[j.val]!) = true := by
  match j with
  | ⟨0,_⟩ => exact @quick_sound (.marked ⟨143,83,10,13,0,12,false,false⟩) (by decide +kernel)
  | ⟨1,_⟩ => exact @quick_sound (.marked ⟨148,88,6,21,0,21,false,false⟩) (by decide +kernel)
  | ⟨2,_⟩ => exact @quick_sound (.marked ⟨149,89,6,21,1,21,false,false⟩) (by decide +kernel)
  | ⟨3,_⟩ => exact @quick_sound (.marked ⟨150,90,6,21,2,21,false,false⟩) (by decide +kernel)
  | ⟨4,_⟩ => exact @quick_sound (.marked ⟨151,91,6,21,3,21,false,false⟩) (by decide +kernel)
  | ⟨5,_⟩ => exact @quick_sound (.marked ⟨152,92,6,21,4,21,false,false⟩) (by decide +kernel)
  | ⟨6,_⟩ => exact @quick_sound (.marked ⟨153,93,6,22,0,20,false,false⟩) (by decide +kernel)
  | ⟨7,_⟩ => exact @quick_sound (.marked ⟨154,94,6,22,0,21,false,false⟩) (by decide +kernel)
  | ⟨8,_⟩ => exact @quick_sound (.marked ⟨155,95,6,22,0,22,false,false⟩) (by decide +kernel)
  | ⟨9,_⟩ => exact @quick_sound (.marked ⟨156,96,6,22,1,22,true,false⟩) (by decide +kernel)
  | ⟨10,_⟩ => exact @quick_sound (.marked ⟨157,97,7,22,1,1,true,true⟩) (by decide +kernel)
  | ⟨11,_⟩ => exact @quick_sound (.hom ⟨158,98,3,15,2,2,2,1,2⟩) (by decide +kernel)
  | ⟨12,_⟩ => exact @quick_sound (.hom ⟨159,99,4,14,2,2,2,1,2⟩) (by decide +kernel)
  | ⟨13,_⟩ => exact @quick_sound (.hom ⟨160,100,5,13,2,2,2,1,2⟩) (by decide +kernel)
  | ⟨14,_⟩ => exact @quick_sound (.marked ⟨161,101,6,22,6,22,false,false⟩) (by decide +kernel)
  | ⟨15,_⟩ => exact @quick_sound (.marked ⟨174,114,9,19,1,1,true,true⟩) (by decide +kernel)
  | ⟨n+16,h⟩ => omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem good_b22 (j : Fin 16) : good ((b22)[j.val]!) = true := by
  match j with
  | ⟨0,_⟩ => exact @quick_sound (.marked ⟨175,115,7,21,6,21,false,false⟩) (by decide +kernel)
  | ⟨1,_⟩ => exact @quick_sound (.marked ⟨176,116,7,22,0,21,false,false⟩) (by decide +kernel)
  | ⟨2,_⟩ => exact @quick_sound (.marked ⟨177,117,7,22,0,22,false,false⟩) (by decide +kernel)
  | ⟨3,_⟩ => exact @quick_sound (.marked ⟨178,118,7,22,1,22,false,false⟩) (by decide +kernel)
  | ⟨4,_⟩ => exact @quick_sound (.marked ⟨179,119,7,22,2,22,false,false⟩) (by decide +kernel)
  | ⟨5,_⟩ => exact @quick_sound (.marked ⟨180,120,7,22,3,22,false,false⟩) (by decide +kernel)
  | ⟨6,_⟩ => exact @quick_sound (.marked ⟨181,121,6,25,5,25,false,false⟩) (by decide +kernel)
  | ⟨7,_⟩ => exact @quick_sound (.marked ⟨182,122,6,26,0,25,false,false⟩) (by decide +kernel)
  | ⟨8,_⟩ => exact @quick_sound (.marked ⟨183,123,6,26,0,26,false,false⟩) (by decide +kernel)
  | ⟨9,_⟩ => exact @quick_sound (.marked ⟨184,124,6,26,1,26,false,false⟩) (by decide +kernel)
  | ⟨10,_⟩ => exact @quick_sound (.marked ⟨185,125,6,26,2,26,false,false⟩) (by decide +kernel)
  | ⟨11,_⟩ => exact @quick_sound (.marked ⟨186,126,6,26,3,26,false,false⟩) (by decide +kernel)
  | ⟨12,_⟩ => exact @quick_sound (.marked ⟨187,127,6,26,4,26,false,false⟩) (by decide +kernel)
  | ⟨13,_⟩ => exact @quick_sound (.marked ⟨194,134,8,21,4,21,false,false⟩) (by decide +kernel)
  | ⟨14,_⟩ => exact @quick_sound (.marked ⟨195,135,8,21,5,21,false,false⟩) (by decide +kernel)
  | ⟨15,_⟩ => exact @quick_sound (.marked ⟨196,136,6,27,6,27,false,false⟩) (by decide +kernel)
  | ⟨n+16,h⟩ => omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem good_b23 (j : Fin 16) : good ((b23)[j.val]!) = true := by
  match j with
  | ⟨0,_⟩ => exact @quick_sound (.marked ⟨197,137,6,28,0,28,false,false⟩) (by decide +kernel)
  | ⟨1,_⟩ => exact @quick_sound (.marked ⟨198,138,6,28,1,28,false,false⟩) (by decide +kernel)
  | ⟨2,_⟩ => exact @quick_sound (.marked ⟨199,139,6,28,2,28,false,false⟩) (by decide +kernel)
  | ⟨3,_⟩ => exact @quick_sound (.marked ⟨200,140,6,28,3,28,false,false⟩) (by decide +kernel)
  | ⟨4,_⟩ => exact @quick_sound (.marked ⟨201,141,6,28,4,28,false,false⟩) (by decide +kernel)
  | ⟨5,_⟩ => exact @quick_sound (.marked ⟨202,142,6,29,0,27,false,false⟩) (by decide +kernel)
  | ⟨6,_⟩ => exact @quick_sound (.marked ⟨203,143,6,29,0,28,false,false⟩) (by decide +kernel)
  | ⟨7,_⟩ => exact @quick_sound (.marked ⟨216,156,8,24,0,23,false,false⟩) (by decide +kernel)
  | ⟨8,_⟩ => exact @quick_sound (.marked ⟨217,157,6,30,6,30,false,false⟩) (by decide +kernel)
  | ⟨9,_⟩ => exact @quick_sound (.marked ⟨228,168,6,32,3,32,false,false⟩) (by decide +kernel)
  | ⟨10,_⟩ => exact @quick_sound (.marked ⟨229,169,6,32,4,32,false,false⟩) (by decide +kernel)
  | ⟨11,_⟩ => exact @quick_sound (.marked ⟨230,170,6,33,0,31,false,false⟩) (by decide +kernel)
  | ⟨12,_⟩ => exact @quick_sound (.marked ⟨231,171,6,33,0,32,false,false⟩) (by decide +kernel)
  | ⟨13,_⟩ => exact @quick_sound (.marked ⟨232,172,6,33,0,33,false,false⟩) (by decide +kernel)
  | ⟨14,_⟩ => exact @quick_sound (.marked ⟨233,173,6,33,1,33,false,false⟩) (by decide +kernel)
  | ⟨15,_⟩ => exact @quick_sound (.marked ⟨234,174,6,33,2,33,false,false⟩) (by decide +kernel)
  | ⟨n+16,h⟩ => omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem good_b24 (j : Fin 16) : good ((b24)[j.val]!) = true := by
  match j with
  | ⟨0,_⟩ => exact @quick_sound (.marked ⟨235,175,6,33,3,33,false,false⟩) (by decide +kernel)
  | ⟨1,_⟩ => exact @quick_sound (.marked ⟨236,176,6,33,4,33,false,false⟩) (by decide +kernel)
  | ⟨2,_⟩ => exact @quick_sound (.marked ⟨237,177,6,34,0,32,false,false⟩) (by decide +kernel)
  | ⟨3,_⟩ => exact @quick_sound (.marked ⟨238,178,6,34,0,33,false,false⟩) (by decide +kernel)
  | ⟨4,_⟩ => exact @quick_sound (.marked ⟨239,179,6,34,0,34,false,false⟩) (by decide +kernel)
  | ⟨5,_⟩ => exact @quick_sound (.marked ⟨240,180,6,34,1,34,false,false⟩) (by decide +kernel)
  | ⟨6,_⟩ => exact @quick_sound (.marked ⟨241,181,6,34,2,34,false,false⟩) (by decide +kernel)
  | ⟨7,_⟩ => exact @quick_sound (.marked ⟨242,182,6,34,3,34,false,false⟩) (by decide +kernel)
  | ⟨8,_⟩ => exact @quick_sound (.marked ⟨243,183,6,34,4,34,false,false⟩) (by decide +kernel)
  | ⟨9,_⟩ => exact @quick_sound (.marked ⟨244,184,6,35,0,33,false,false⟩) (by decide +kernel)
  | ⟨10,_⟩ => exact @quick_sound (.marked ⟨245,185,6,35,0,34,false,false⟩) (by decide +kernel)
  | ⟨11,_⟩ => exact @quick_sound (.marked ⟨246,186,6,35,0,35,false,false⟩) (by decide +kernel)
  | ⟨12,_⟩ => exact @quick_sound (.marked ⟨247,187,6,35,1,35,true,false⟩) (by decide +kernel)
  | ⟨13,_⟩ => exact @quick_sound (.marked ⟨248,188,7,35,1,1,true,true⟩) (by decide +kernel)
  | ⟨14,_⟩ => exact @quick_sound (.marked ⟨249,189,7,31,0,31,false,false⟩) (by decide +kernel)
  | ⟨15,_⟩ => exact @quick_sound (.marked ⟨250,190,7,31,1,31,true,false⟩) (by decide +kernel)
  | ⟨n+16,h⟩ => omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem good_b25 (j : Fin 16) : good ((b25)[j.val]!) = true := by
  match j with
  | ⟨0,_⟩ => exact @quick_sound (.marked ⟨251,191,8,31,1,1,true,true⟩) (by decide +kernel)
  | ⟨1,_⟩ => exact @quick_sound (.marked ⟨252,192,10,23,0,21,false,false⟩) (by decide +kernel)
  | ⟨2,_⟩ => exact @quick_sound (.marked ⟨253,193,10,23,0,22,false,false⟩) (by decide +kernel)
  | ⟨3,_⟩ => exact @quick_sound (.marked ⟨272,212,6,39,0,37,false,false⟩) (by decide +kernel)
  | ⟨4,_⟩ => exact @quick_sound (.marked ⟨273,213,6,39,0,38,false,false⟩) (by decide +kernel)
  | ⟨5,_⟩ => exact @quick_sound (.marked ⟨274,214,6,39,0,39,false,false⟩) (by decide +kernel)
  | ⟨6,_⟩ => exact @quick_sound (.marked ⟨275,215,6,39,1,39,false,false⟩) (by decide +kernel)
  | ⟨7,_⟩ => exact @quick_sound (.marked ⟨276,216,6,39,2,39,false,false⟩) (by decide +kernel)
  | ⟨8,_⟩ => exact @quick_sound (.marked ⟨277,217,6,39,3,39,false,false⟩) (by decide +kernel)
  | ⟨9,_⟩ => exact @quick_sound (.marked ⟨278,218,6,39,4,39,false,false⟩) (by decide +kernel)
  | ⟨10,_⟩ => exact @quick_sound (.marked ⟨279,219,6,40,0,38,false,false⟩) (by decide +kernel)
  | ⟨11,_⟩ => exact @quick_sound (.marked ⟨280,220,6,40,0,39,false,false⟩) (by decide +kernel)
  | ⟨12,_⟩ => exact @quick_sound (.marked ⟨281,221,6,40,0,40,false,false⟩) (by decide +kernel)
  | ⟨13,_⟩ => exact @quick_sound (.marked ⟨282,222,6,40,1,40,false,false⟩) (by decide +kernel)
  | ⟨14,_⟩ => exact @quick_sound (.marked ⟨283,223,6,40,2,40,false,false⟩) (by decide +kernel)
  | ⟨15,_⟩ => exact @quick_sound (.marked ⟨284,224,6,40,3,40,false,false⟩) (by decide +kernel)
  | ⟨n+16,h⟩ => omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem good_b26 (j : Fin 16) : good ((b26)[j.val]!) = true := by
  match j with
  | ⟨0,_⟩ => exact @quick_sound (.marked ⟨285,225,6,40,4,40,false,false⟩) (by decide +kernel)
  | ⟨1,_⟩ => exact @quick_sound (.marked ⟨286,226,6,41,0,39,false,false⟩) (by decide +kernel)
  | ⟨2,_⟩ => exact @quick_sound (.marked ⟨287,227,6,41,0,40,false,false⟩) (by decide +kernel)
  | ⟨3,_⟩ => exact @quick_sound (.marked ⟨316,256,6,45,0,45,false,false⟩) (by decide +kernel)
  | ⟨4,_⟩ => exact @quick_sound (.marked ⟨317,257,6,45,1,45,false,false⟩) (by decide +kernel)
  | ⟨5,_⟩ => exact @quick_sound (.marked ⟨318,258,6,45,2,45,false,false⟩) (by decide +kernel)
  | ⟨6,_⟩ => exact @quick_sound (.marked ⟨319,259,6,45,3,45,false,false⟩) (by decide +kernel)
  | ⟨7,_⟩ => exact @quick_sound (.marked ⟨320,260,6,45,4,45,false,false⟩) (by decide +kernel)
  | ⟨8,_⟩ => exact @quick_sound (.marked ⟨321,261,6,46,0,44,false,false⟩) (by decide +kernel)
  | ⟨9,_⟩ => exact @quick_sound (.marked ⟨322,262,6,46,0,45,false,false⟩) (by decide +kernel)
  | ⟨10,_⟩ => exact @quick_sound (.marked ⟨323,263,6,46,0,46,false,false⟩) (by decide +kernel)
  | ⟨11,_⟩ => exact @quick_sound (.marked ⟨360,300,6,51,2,51,false,false⟩) (by decide +kernel)
  | ⟨12,_⟩ => exact @quick_sound (.marked ⟨361,301,6,51,3,51,false,false⟩) (by decide +kernel)
  | ⟨13,_⟩ => exact @quick_sound (.marked ⟨362,302,6,51,4,51,false,false⟩) (by decide +kernel)
  | ⟨14,_⟩ => exact @quick_sound (.marked ⟨363,303,6,52,0,50,false,false⟩) (by decide +kernel)
  | ⟨15,_⟩ => exact @quick_sound (.marked ⟨364,304,6,52,0,51,false,false⟩) (by decide +kernel)
  | ⟨n+16,h⟩ => omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem good_b27 (j : Fin 16) : good ((b27)[j.val]!) = true := by
  match j with
  | ⟨0,_⟩ => exact @quick_sound (.marked ⟨365,305,6,52,0,52,false,false⟩) (by decide +kernel)
  | ⟨1,_⟩ => exact @quick_sound (.marked ⟨366,306,6,52,1,52,false,false⟩) (by decide +kernel)
  | ⟨2,_⟩ => exact @quick_sound (.marked ⟨367,307,6,52,2,52,false,false⟩) (by decide +kernel)
  | ⟨3,_⟩ => exact @quick_sound (.marked ⟨368,308,6,52,3,52,false,false⟩) (by decide +kernel)
  | ⟨4,_⟩ => exact @quick_sound (.marked ⟨369,309,6,52,4,52,false,false⟩) (by decide +kernel)
  | ⟨5,_⟩ => exact @quick_sound (.marked ⟨370,310,6,53,0,51,false,false⟩) (by decide +kernel)
  | ⟨6,_⟩ => exact @quick_sound (.marked ⟨371,311,6,53,0,52,false,false⟩) (by decide +kernel)
  | ⟨7,_⟩ => exact @quick_sound (.marked ⟨390,330,6,55,4,55,false,false⟩) (by decide +kernel)
  | ⟨8,_⟩ => exact @quick_sound (.marked ⟨391,331,6,56,0,54,false,false⟩) (by decide +kernel)
  | ⟨9,_⟩ => exact @quick_sound (.marked ⟨400,340,6,57,0,57,false,false⟩) (by decide +kernel)
  | ⟨10,_⟩ => exact @quick_sound (.marked ⟨401,341,6,57,1,57,false,false⟩) (by decide +kernel)
  | ⟨11,_⟩ => exact @quick_sound (.marked ⟨402,342,6,57,2,57,false,false⟩) (by decide +kernel)
  | ⟨12,_⟩ => exact @quick_sound (.marked ⟨403,343,6,57,3,57,false,false⟩) (by decide +kernel)
  | ⟨13,_⟩ => exact @quick_sound (.marked ⟨404,344,6,57,4,57,false,false⟩) (by decide +kernel)
  | ⟨14,_⟩ => exact @quick_sound (.marked ⟨405,345,6,58,0,56,false,false⟩) (by decide +kernel)
  | ⟨15,_⟩ => exact @quick_sound (.marked ⟨406,346,6,58,0,57,false,false⟩) (by decide +kernel)
  | ⟨n+16,h⟩ => omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem good_b28 (j : Fin 16) : good ((b28)[j.val]!) = true := by
  match j with
  | ⟨0,_⟩ => exact @quick_sound (.marked ⟨407,347,6,58,0,58,false,false⟩) (by decide +kernel)
  | ⟨1,_⟩ => exact @quick_sound (.marked ⟨140,74,3,35,0,34,false,false⟩) (by decide +kernel)
  | ⟨2,_⟩ => exact @quick_sound (.marked ⟨141,75,3,35,0,35,false,false⟩) (by decide +kernel)
  | ⟨3,_⟩ => exact @quick_sound (.marked ⟨142,76,3,35,1,35,true,false⟩) (by decide +kernel)
  | ⟨4,_⟩ => exact @quick_sound (.marked ⟨143,77,4,35,1,1,true,true⟩) (by decide +kernel)
  | ⟨5,_⟩ => exact @quick_sound (.marked ⟨144,78,10,14,1,2,true,false⟩) (by decide +kernel)
  | ⟨6,_⟩ => exact @quick_sound (.marked ⟨145,79,4,28,4,28,false,false⟩) (by decide +kernel)
  | ⟨7,_⟩ => exact @quick_sound (.marked ⟨166,100,3,41,1,41,true,false⟩) (by decide +kernel)
  | ⟨8,_⟩ => exact @quick_sound (.marked ⟨167,101,4,41,1,1,true,true⟩) (by decide +kernel)
  | ⟨9,_⟩ => exact @quick_sound (.marked ⟨168,102,11,14,0,13,false,false⟩) (by decide +kernel)
  | ⟨10,_⟩ => exact @quick_sound (.marked ⟨169,103,11,14,0,14,false,false⟩) (by decide +kernel)
  | ⟨11,_⟩ => exact @quick_sound (.marked ⟨174,108,3,43,1,43,false,false⟩) (by decide +kernel)
  | ⟨12,_⟩ => exact @quick_sound (.marked ⟨175,109,3,43,2,43,false,false⟩) (by decide +kernel)
  | ⟨13,_⟩ => exact @quick_sound (.marked ⟨198,132,3,49,1,49,false,false⟩) (by decide +kernel)
  | ⟨14,_⟩ => exact @quick_sound (.marked ⟨199,133,3,49,2,49,false,false⟩) (by decide +kernel)
  | ⟨15,_⟩ => exact @quick_sound (.marked ⟨200,134,3,50,0,49,false,false⟩) (by decide +kernel)
  | ⟨n+16,h⟩ => omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem good_b29 (j : Fin 16) : good ((b29)[j.val]!) = true := by
  match j with
  | ⟨0,_⟩ => exact @quick_sound (.marked ⟨201,135,3,50,0,50,false,false⟩) (by decide +kernel)
  | ⟨1,_⟩ => exact @quick_sound (.marked ⟨202,136,3,50,1,50,true,false⟩) (by decide +kernel)
  | ⟨2,_⟩ => exact @quick_sound (.marked ⟨203,137,4,50,1,1,true,true⟩) (by decide +kernel)
  | ⟨3,_⟩ => exact @quick_sound (.marked ⟨230,164,7,29,0,26,false,false⟩) (by decide +kernel)
  | ⟨4,_⟩ => exact @quick_sound (.marked ⟨231,165,7,29,0,27,false,false⟩) (by decide +kernel)
  | ⟨5,_⟩ => exact @quick_sound (.marked ⟨232,166,3,57,3,57,false,false⟩) (by decide +kernel)
  | ⟨6,_⟩ => exact @quick_sound (.marked ⟨233,167,3,58,0,58,false,false⟩) (by decide +kernel)
  | ⟨7,_⟩ => exact @quick_sound (.marked ⟨234,168,3,58,1,58,false,false⟩) (by decide +kernel)
  | ⟨8,_⟩ => exact @quick_sound (.marked ⟨235,169,3,58,2,58,false,false⟩) (by decide +kernel)
  | ⟨9,_⟩ => exact @quick_sound (.hom ⟨174,102,1,18,0,1,2,1,2⟩) (by decide +kernel)
  | ⟨10,_⟩ => exact @quick_sound (.marked ⟨175,103,4,34,4,34,false,false⟩) (by decide +kernel)
  | ⟨11,_⟩ => exact @quick_sound (.marked ⟨198,126,5,39,1,1,true,true⟩) (by decide +kernel)
  | ⟨12,_⟩ => exact @quick_sound (.marked ⟨199,127,7,28,1,1,true,true⟩) (by decide +kernel)
  | ⟨13,_⟩ => exact @quick_sound (.marked ⟨200,128,13,15,0,4,false,false⟩) (by decide +kernel)
  | ⟨14,_⟩ => exact @quick_sound (.marked ⟨201,129,13,15,0,5,false,false⟩) (by decide +kernel)
  | ⟨15,_⟩ => exact @quick_sound (.marked ⟨202,130,13,15,0,6,false,false⟩) (by decide +kernel)
  | ⟨n+16,h⟩ => omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem good_b30 (j : Fin 16) : good ((b30)[j.val]!) = true := by
  match j with
  | ⟨0,_⟩ => exact @quick_sound (.marked ⟨203,131,6,28,6,28,false,false⟩) (by decide +kernel)
  | ⟨1,_⟩ => exact @quick_sound (.marked ⟨230,158,4,46,0,45,false,false⟩) (by decide +kernel)
  | ⟨2,_⟩ => exact @quick_sound (.marked ⟨231,159,4,46,0,46,false,false⟩) (by decide +kernel)
  | ⟨3,_⟩ => exact @quick_sound (.marked ⟨232,160,4,46,1,46,false,false⟩) (by decide +kernel)
  | ⟨4,_⟩ => exact @quick_sound (.marked ⟨233,161,4,46,2,46,false,false⟩) (by decide +kernel)
  | ⟨5,_⟩ => exact @quick_sound (.marked ⟨234,162,4,47,0,45,false,false⟩) (by decide +kernel)
  | ⟨6,_⟩ => exact @quick_sound (.marked ⟨235,163,4,47,0,46,false,false⟩) (by decide +kernel)
  | ⟨7,_⟩ => exact @quick_sound (.marked ⟨294,222,4,59,0,57,false,false⟩) (by decide +kernel)
  | ⟨8,_⟩ => exact @quick_sound (.marked ⟨295,223,4,59,0,58,false,false⟩) (by decide +kernel)
  | ⟨9,_⟩ => exact @quick_sound (.marked ⟨170,92,8,18,7,18,false,false⟩) (by decide +kernel)
  | ⟨10,_⟩ => exact @quick_sound (.marked ⟨171,93,8,19,0,18,false,false⟩) (by decide +kernel)
  | ⟨11,_⟩ => exact @quick_sound (.marked ⟨172,94,3,42,3,42,false,false⟩) (by decide +kernel)
  | ⟨12,_⟩ => exact @quick_sound (.marked ⟨173,95,3,43,0,43,false,false⟩) (by decide +kernel)
  | ⟨13,_⟩ => exact @quick_sound (.marked ⟨174,96,3,43,1,43,false,false⟩) (by decide +kernel)
  | ⟨14,_⟩ => exact @quick_sound (.marked ⟨175,97,3,43,2,43,false,false⟩) (by decide +kernel)
  | ⟨15,_⟩ => exact @quick_sound (.marked ⟨198,120,3,49,1,49,false,false⟩) (by decide +kernel)
  | ⟨n+16,h⟩ => omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem good_b31 (j : Fin 16) : good ((b31)[j.val]!) = true := by
  match j with
  | ⟨0,_⟩ => exact @quick_sound (.marked ⟨199,121,3,49,2,49,false,false⟩) (by decide +kernel)
  | ⟨1,_⟩ => exact @quick_sound (.marked ⟨200,122,3,50,0,49,false,false⟩) (by decide +kernel)
  | ⟨2,_⟩ => exact @quick_sound (.marked ⟨201,123,3,50,0,50,false,false⟩) (by decide +kernel)
  | ⟨3,_⟩ => exact @quick_sound (.marked ⟨202,124,3,50,1,50,true,false⟩) (by decide +kernel)
  | ⟨4,_⟩ => exact @quick_sound (.marked ⟨203,125,4,50,1,1,true,true⟩) (by decide +kernel)
  | ⟨5,_⟩ => exact @quick_sound (.marked ⟨204,126,4,40,3,40,false,false⟩) (by decide +kernel)
  | ⟨6,_⟩ => exact @quick_sound (.marked ⟨205,127,4,41,0,40,false,false⟩) (by decide +kernel)
  | ⟨7,_⟩ => exact @quick_sound (.marked ⟨230,152,6,33,0,31,false,false⟩) (by decide +kernel)
  | ⟨8,_⟩ => exact @quick_sound (.marked ⟨231,153,6,33,0,32,false,false⟩) (by decide +kernel)
  | ⟨9,_⟩ => exact @quick_sound (.marked ⟨232,154,3,57,3,57,false,false⟩) (by decide +kernel)
  | ⟨10,_⟩ => exact @quick_sound (.marked ⟨233,155,3,58,0,58,false,false⟩) (by decide +kernel)
  | ⟨11,_⟩ => exact @quick_sound (.marked ⟨234,156,3,58,1,58,false,false⟩) (by decide +kernel)
  | ⟨12,_⟩ => exact @quick_sound (.marked ⟨235,157,3,58,2,58,false,false⟩) (by decide +kernel)
  | ⟨13,_⟩ => exact @quick_sound (.marked ⟨171,87,4,34,0,34,false,false⟩) (by decide +kernel)
  | ⟨14,_⟩ => exact @quick_sound (.marked ⟨172,88,4,34,1,34,true,false⟩) (by decide +kernel)
  | ⟨15,_⟩ => exact @quick_sound (.marked ⟨173,89,5,34,1,1,true,true⟩) (by decide +kernel)
  | ⟨n+16,h⟩ => omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem good_b32 (j : Fin 16) : good ((b32)[j.val]!) = true := by
  match j with
  | ⟨0,_⟩ => exact @quick_sound (.marked ⟨174,90,9,19,1,1,true,true⟩) (by decide +kernel)
  | ⟨1,_⟩ => exact @quick_sound (.marked ⟨175,91,4,34,4,34,false,false⟩) (by decide +kernel)
  | ⟨2,_⟩ => exact @quick_sound (.marked ⟨198,114,9,20,0,17,false,false⟩) (by decide +kernel)
  | ⟨3,_⟩ => exact @quick_sound (.marked ⟨199,115,9,20,0,18,false,false⟩) (by decide +kernel)
  | ⟨4,_⟩ => exact @quick_sound (.marked ⟨200,116,7,24,7,24,false,false⟩) (by decide +kernel)
  | ⟨5,_⟩ => exact @quick_sound (.marked ⟨201,117,7,25,0,25,false,false⟩) (by decide +kernel)
  | ⟨6,_⟩ => exact @quick_sound (.marked ⟨202,118,7,25,1,25,false,false⟩) (by decide +kernel)
  | ⟨7,_⟩ => exact @quick_sound (.marked ⟨203,119,7,25,2,25,false,false⟩) (by decide +kernel)
  | ⟨8,_⟩ => exact @quick_sound (.marked ⟨204,120,7,25,3,25,false,false⟩) (by decide +kernel)
  | ⟨9,_⟩ => exact @quick_sound (.marked ⟨205,121,4,40,4,40,false,false⟩) (by decide +kernel)
  | ⟨10,_⟩ => exact @quick_sound (.marked ⟨230,146,4,45,4,45,false,false⟩) (by decide +kernel)
  | ⟨11,_⟩ => exact @quick_sound (.marked ⟨231,147,4,46,0,46,false,false⟩) (by decide +kernel)
  | ⟨12,_⟩ => exact @quick_sound (.marked ⟨232,148,4,46,1,46,false,false⟩) (by decide +kernel)
  | ⟨13,_⟩ => exact @quick_sound (.marked ⟨233,149,4,46,2,46,false,false⟩) (by decide +kernel)
  | ⟨14,_⟩ => exact @quick_sound (.marked ⟨234,150,4,46,3,46,false,false⟩) (by decide +kernel)
  | ⟨15,_⟩ => exact @quick_sound (.marked ⟨235,151,4,46,4,46,false,false⟩) (by decide +kernel)
  | ⟨n+16,h⟩ => omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem good_b33 (j : Fin 16) : good ((b33)[j.val]!) = true := by
  match j with
  | ⟨0,_⟩ => exact @quick_sound (.marked ⟨262,178,8,29,0,29,false,false⟩) (by decide +kernel)
  | ⟨1,_⟩ => exact @quick_sound (.marked ⟨263,179,8,29,1,29,false,false⟩) (by decide +kernel)
  | ⟨2,_⟩ => exact @quick_sound (.marked ⟨264,180,8,29,2,29,false,false⟩) (by decide +kernel)
  | ⟨3,_⟩ => exact @quick_sound (.marked ⟨265,181,4,52,4,52,false,false⟩) (by decide +kernel)
  | ⟨4,_⟩ => exact @quick_sound (.marked ⟨294,210,4,58,3,58,false,false⟩) (by decide +kernel)
  | ⟨5,_⟩ => exact @quick_sound (.marked ⟨295,211,4,58,4,58,false,false⟩) (by decide +kernel)
  | ⟨6,_⟩ => exact @quick_sound (.marked ⟨183,93,7,23,0,21,false,false⟩) (by decide +kernel)
  | ⟨7,_⟩ => exact @quick_sound (.marked ⟨184,94,3,45,3,45,false,false⟩) (by decide +kernel)
  | ⟨8,_⟩ => exact @quick_sound (.marked ⟨185,95,3,46,0,46,false,false⟩) (by decide +kernel)
  | ⟨9,_⟩ => exact @quick_sound (.marked ⟨186,96,3,46,1,46,false,false⟩) (by decide +kernel)
  | ⟨10,_⟩ => exact @quick_sound (.marked ⟨187,97,3,46,2,46,false,false⟩) (by decide +kernel)
  | ⟨11,_⟩ => exact @quick_sound (.marked ⟨194,104,11,16,1,16,false,false⟩) (by decide +kernel)
  | ⟨12,_⟩ => exact @quick_sound (.marked ⟨195,105,12,16,1,1,false,true⟩) (by decide +kernel)
  | ⟨13,_⟩ => exact @quick_sound (.marked ⟨196,106,3,48,3,48,false,false⟩) (by decide +kernel)
  | ⟨14,_⟩ => exact @quick_sound (.marked ⟨197,107,3,49,0,49,false,false⟩) (by decide +kernel)
  | ⟨15,_⟩ => exact @quick_sound (.marked ⟨198,108,3,49,1,49,false,false⟩) (by decide +kernel)
  | ⟨n+16,h⟩ => omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem good_b34 (j : Fin 16) : good ((b34)[j.val]!) = true := by
  match j with
  | ⟨0,_⟩ => exact @quick_sound (.marked ⟨199,109,3,49,2,49,false,false⟩) (by decide +kernel)
  | ⟨1,_⟩ => exact @quick_sound (.marked ⟨200,110,3,50,0,49,false,false⟩) (by decide +kernel)
  | ⟨2,_⟩ => exact @quick_sound (.marked ⟨201,111,3,50,0,50,false,false⟩) (by decide +kernel)
  | ⟨3,_⟩ => exact @quick_sound (.marked ⟨202,112,3,50,1,50,true,false⟩) (by decide +kernel)
  | ⟨4,_⟩ => exact @quick_sound (.marked ⟨203,113,4,50,1,1,true,true⟩) (by decide +kernel)
  | ⟨5,_⟩ => exact @quick_sound (.marked ⟨214,124,3,53,1,53,true,false⟩) (by decide +kernel)
  | ⟨6,_⟩ => exact @quick_sound (.marked ⟨215,125,4,53,1,1,true,true⟩) (by decide +kernel)
  | ⟨7,_⟩ => exact @quick_sound (.hom ⟨216,126,12,16,2,2,2,2,1⟩) (by decide +kernel)
  | ⟨8,_⟩ => exact @quick_sound (.marked ⟨217,127,6,30,6,30,false,false⟩) (by decide +kernel)
  | ⟨9,_⟩ => exact @quick_sound (.marked ⟨228,138,11,19,0,18,false,false⟩) (by decide +kernel)
  | ⟨10,_⟩ => exact @quick_sound (.marked ⟨229,139,11,19,0,19,false,false⟩) (by decide +kernel)
  | ⟨11,_⟩ => exact @quick_sound (.marked ⟨230,140,11,19,1,19,false,false⟩) (by decide +kernel)
  | ⟨12,_⟩ => exact @quick_sound (.marked ⟨231,141,6,32,6,32,false,false⟩) (by decide +kernel)
  | ⟨13,_⟩ => exact @quick_sound (.marked ⟨232,142,3,57,3,57,false,false⟩) (by decide +kernel)
  | ⟨14,_⟩ => exact @quick_sound (.marked ⟨233,143,3,58,0,58,false,false⟩) (by decide +kernel)
  | ⟨15,_⟩ => exact @quick_sound (.marked ⟨234,144,3,58,1,58,false,false⟩) (by decide +kernel)
  | ⟨n+16,h⟩ => omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem good_b35 (j : Fin 16) : good ((b35)[j.val]!) = true := by
  match j with
  | ⟨0,_⟩ => exact @quick_sound (.marked ⟨235,145,3,58,2,58,false,false⟩) (by decide +kernel)
  | ⟨1,_⟩ => exact @quick_sound (.marked ⟨236,146,3,59,0,58,false,false⟩) (by decide +kernel)
  | ⟨2,_⟩ => exact @quick_sound (.marked ⟨237,147,3,59,0,59,false,false⟩) (by decide +kernel)
  | ⟨3,_⟩ => exact @quick_sound (.marked ⟨238,148,3,59,1,59,true,false⟩) (by decide +kernel)
  | ⟨4,_⟩ => exact @quick_sound (.marked ⟨239,149,4,59,1,1,true,true⟩) (by decide +kernel)
  | ⟨5,_⟩ => exact @quick_sound (.marked ⟨240,150,6,34,1,34,false,false⟩) (by decide +kernel)
  | ⟨6,_⟩ => exact @quick_sound (.marked ⟨241,151,7,34,1,1,false,true⟩) (by decide +kernel)
  | ⟨7,_⟩ => exact @quick_sound (.hom ⟨242,152,9,13,2,2,2,1,2⟩) (by decide +kernel)
  | ⟨8,_⟩ => exact @quick_sound (.hom ⟨243,153,10,12,2,2,2,1,2⟩) (by decide +kernel)
  | ⟨9,_⟩ => exact @quick_sound (.marked ⟨244,154,3,60,3,60,false,false⟩) (by decide +kernel)
  | ⟨10,_⟩ => exact @quick_sound (.marked ⟨245,155,3,61,0,61,false,false⟩) (by decide +kernel)
  | ⟨11,_⟩ => exact @quick_sound (.marked ⟨246,156,3,61,1,61,false,false⟩) (by decide +kernel)
  | ⟨12,_⟩ => exact @quick_sound (.marked ⟨247,157,3,61,2,61,false,false⟩) (by decide +kernel)
  | ⟨13,_⟩ => exact @quick_sound (.marked ⟨272,182,3,68,0,67,false,false⟩) (by decide +kernel)
  | ⟨14,_⟩ => exact @quick_sound (.marked ⟨273,183,3,68,0,68,false,false⟩) (by decide +kernel)
  | ⟨15,_⟩ => exact @quick_sound (.marked ⟨274,184,3,68,1,68,true,false⟩) (by decide +kernel)
  | ⟨n+16,h⟩ => omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem good_b36 (j : Fin 16) : good ((b36)[j.val]!) = true := by
  match j with
  | ⟨0,_⟩ => exact @quick_sound (.marked ⟨275,185,4,68,1,1,true,true⟩) (by decide +kernel)
  | ⟨1,_⟩ => exact @quick_sound (.marked ⟨276,186,7,39,1,1,false,true⟩) (by decide +kernel)
  | ⟨2,_⟩ => exact @quick_sound (.marked ⟨277,187,10,25,1,25,false,false⟩) (by decide +kernel)
  | ⟨3,_⟩ => exact @quick_sound (.marked ⟨278,188,10,25,2,25,false,false⟩) (by decide +kernel)
  | ⟨4,_⟩ => exact @quick_sound (.marked ⟨279,189,10,25,3,25,false,false⟩) (by decide +kernel)
  | ⟨5,_⟩ => exact @quick_sound (.marked ⟨280,190,3,69,3,69,false,false⟩) (by decide +kernel)
  | ⟨6,_⟩ => exact @quick_sound (.marked ⟨281,191,3,70,0,70,false,false⟩) (by decide +kernel)
  | ⟨7,_⟩ => exact @quick_sound (.marked ⟨282,192,3,70,1,70,false,false⟩) (by decide +kernel)
  | ⟨8,_⟩ => exact @quick_sound (.marked ⟨283,193,3,70,2,70,false,false⟩) (by decide +kernel)
  | ⟨9,_⟩ => exact @quick_sound (.marked ⟨284,194,3,71,0,70,false,false⟩) (by decide +kernel)
  | ⟨10,_⟩ => exact @quick_sound (.marked ⟨285,195,3,71,0,71,false,false⟩) (by decide +kernel)
  | ⟨11,_⟩ => exact @quick_sound (.marked ⟨286,196,3,71,1,71,true,false⟩) (by decide +kernel)
  | ⟨12,_⟩ => exact @quick_sound (.marked ⟨287,197,4,71,1,1,true,true⟩) (by decide +kernel)
  | ⟨13,_⟩ => exact @quick_sound (.marked ⟨316,226,3,78,3,78,false,false⟩) (by decide +kernel)
  | ⟨14,_⟩ => exact @quick_sound (.marked ⟨317,227,3,79,0,79,false,false⟩) (by decide +kernel)
  | ⟨15,_⟩ => exact @quick_sound (.marked ⟨318,228,3,79,1,79,false,false⟩) (by decide +kernel)
  | ⟨n+16,h⟩ => omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem good_b37 (j : Fin 16) : good ((b37)[j.val]!) = true := by
  match j with
  | ⟨0,_⟩ => exact @quick_sound (.marked ⟨319,229,3,79,2,79,false,false⟩) (by decide +kernel)
  | ⟨1,_⟩ => exact @quick_sound (.marked ⟨360,270,6,51,2,51,false,false⟩) (by decide +kernel)
  | ⟨2,_⟩ => exact @quick_sound (.marked ⟨361,271,6,51,3,51,false,false⟩) (by decide +kernel)
  | ⟨3,_⟩ => exact @quick_sound (.hom ⟨198,102,6,14,2,2,2,1,2⟩) (by decide +kernel)
  | ⟨4,_⟩ => exact @quick_sound (.hom ⟨199,103,7,13,2,2,2,1,2⟩) (by decide +kernel)
  | ⟨5,_⟩ => exact @quick_sound (.hom ⟨200,104,8,12,2,2,2,1,2⟩) (by decide +kernel)
  | ⟨6,_⟩ => exact @quick_sound (.hom ⟨201,105,9,11,2,2,2,1,2⟩) (by decide +kernel)
  | ⟨7,_⟩ => exact @quick_sound (.marked ⟨202,106,6,28,5,28,false,false⟩) (by decide +kernel)
  | ⟨8,_⟩ => exact @quick_sound (.marked ⟨203,107,6,29,0,28,false,false⟩) (by decide +kernel)
  | ⟨9,_⟩ => exact @quick_sound (.marked ⟨230,134,4,46,0,45,false,false⟩) (by decide +kernel)
  | ⟨10,_⟩ => exact @quick_sound (.marked ⟨231,135,4,46,0,46,false,false⟩) (by decide +kernel)
  | ⟨11,_⟩ => exact @quick_sound (.marked ⟨232,136,4,46,1,46,true,false⟩) (by decide +kernel)
  | ⟨12,_⟩ => exact @quick_sound (.marked ⟨233,137,5,46,1,1,true,true⟩) (by decide +kernel)
  | ⟨13,_⟩ => exact @quick_sound (.marked ⟨234,138,12,18,0,17,false,false⟩) (by decide +kernel)
  | ⟨14,_⟩ => exact @quick_sound (.marked ⟨235,139,4,46,4,46,false,false⟩) (by decide +kernel)
  | ⟨15,_⟩ => exact @quick_sound (.hom ⟨230,128,2,19,0,1,2,2,2⟩) (by decide +kernel)
  | ⟨n+16,h⟩ => omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem good_b38 (j : Fin 16) : good ((b38)[j.val]!) = true := by
  match j with
  | ⟨0,_⟩ => exact @quick_sound (.marked ⟨231,129,6,32,6,32,false,false⟩) (by decide +kernel)
  | ⟨1,_⟩ => exact @quick_sound (.marked ⟨232,130,3,57,3,57,false,false⟩) (by decide +kernel)
  | ⟨2,_⟩ => exact @quick_sound (.marked ⟨233,131,3,58,0,58,false,false⟩) (by decide +kernel)
  | ⟨3,_⟩ => exact @quick_sound (.marked ⟨234,132,3,58,1,58,false,false⟩) (by decide +kernel)
  | ⟨4,_⟩ => exact @quick_sound (.marked ⟨235,133,3,58,2,58,false,false⟩) (by decide +kernel)
  | ⟨5,_⟩ => exact @quick_sound (.marked ⟨294,192,3,73,1,73,false,false⟩) (by decide +kernel)
  | ⟨6,_⟩ => exact @quick_sound (.marked ⟨295,193,3,73,2,73,false,false⟩) (by decide +kernel)
  | ⟨7,_⟩ => exact @quick_sound (.marked ⟨230,122,4,46,0,45,false,false⟩) (by decide +kernel)
  | ⟨8,_⟩ => exact @quick_sound (.marked ⟨231,123,4,46,0,46,false,false⟩) (by decide +kernel)
  | ⟨9,_⟩ => exact @quick_sound (.marked ⟨232,124,4,46,1,46,true,false⟩) (by decide +kernel)
  | ⟨10,_⟩ => exact @quick_sound (.marked ⟨233,125,5,46,1,1,true,true⟩) (by decide +kernel)
  | ⟨11,_⟩ => exact @quick_sound (.marked ⟨234,126,7,33,1,1,true,true⟩) (by decide +kernel)
  | ⟨12,_⟩ => exact @quick_sound (.marked ⟨235,127,4,46,4,46,false,false⟩) (by decide +kernel)
  | ⟨13,_⟩ => exact @quick_sound (.marked ⟨231,117,6,32,6,32,false,false⟩) (by decide +kernel)
  | ⟨14,_⟩ => exact @quick_sound (.marked ⟨232,118,3,57,3,57,false,false⟩) (by decide +kernel)
  | ⟨15,_⟩ => exact @quick_sound (.marked ⟨233,119,3,58,0,58,false,false⟩) (by decide +kernel)
  | ⟨n+16,h⟩ => omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem good_b39 (j : Fin 16) : good ((b39)[j.val]!) = true := by
  match j with
  | ⟨0,_⟩ => exact @quick_sound (.marked ⟨234,120,3,58,1,58,false,false⟩) (by decide +kernel)
  | ⟨1,_⟩ => exact @quick_sound (.marked ⟨235,121,3,58,2,58,false,false⟩) (by decide +kernel)
  | ⟨2,_⟩ => exact @quick_sound (.marked ⟨262,148,3,65,1,65,true,false⟩) (by decide +kernel)
  | ⟨3,_⟩ => exact @quick_sound (.marked ⟨263,149,4,65,1,1,true,true⟩) (by decide +kernel)
  | ⟨4,_⟩ => exact @quick_sound (.marked ⟨264,150,12,20,3,20,false,false⟩) (by decide +kernel)
  | ⟨5,_⟩ => exact @quick_sound (.marked ⟨265,151,4,52,4,52,false,false⟩) (by decide +kernel)
  | ⟨6,_⟩ => exact @quick_sound (.marked ⟨243,123,8,27,0,26,false,false⟩) (by decide +kernel)
  | ⟨7,_⟩ => exact @quick_sound (.marked ⟨244,124,8,27,0,27,false,false⟩) (by decide +kernel)
  | ⟨8,_⟩ => exact @quick_sound (.marked ⟨245,125,8,27,1,27,false,false⟩) (by decide +kernel)
  | ⟨9,_⟩ => exact @quick_sound (.marked ⟨246,126,9,27,1,1,false,true⟩) (by decide +kernel)
  | ⟨10,_⟩ => exact @quick_sound (.marked ⟨247,127,11,22,1,3,true,false⟩) (by decide +kernel)
  | ⟨11,_⟩ => exact @quick_sound (.hom ⟨254,134,0,22,0,0,2,2,0⟩) (by decide +kernel)
  | ⟨12,_⟩ => exact @quick_sound (.hom ⟨255,135,0,23,0,0,2,1,0⟩) (by decide +kernel)
  | ⟨13,_⟩ => exact @quick_sound (.marked ⟨256,136,15,15,15,15,false,false⟩) (by decide +kernel)
  | ⟨14,_⟩ => exact @quick_sound (.marked ⟨257,137,15,16,0,16,false,false⟩) (by decide +kernel)
  | ⟨15,_⟩ => exact @quick_sound (.marked ⟨258,138,15,16,1,16,false,false⟩) (by decide +kernel)
  | ⟨n+16,h⟩ => omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem good_b40 (j : Fin 16) : good ((b40)[j.val]!) = true := by
  match j with
  | ⟨0,_⟩ => exact @quick_sound (.marked ⟨259,139,6,36,6,36,false,false⟩) (by decide +kernel)
  | ⟨1,_⟩ => exact @quick_sound (.marked ⟨272,152,15,17,0,16,false,false⟩) (by decide +kernel)
  | ⟨2,_⟩ => exact @quick_sound (.marked ⟨273,153,6,38,6,38,false,false⟩) (by decide +kernel)
  | ⟨3,_⟩ => exact @quick_sound (.marked ⟨274,154,6,39,0,39,false,false⟩) (by decide +kernel)
  | ⟨4,_⟩ => exact @quick_sound (.marked ⟨275,155,6,39,1,39,false,false⟩) (by decide +kernel)
  | ⟨5,_⟩ => exact @quick_sound (.marked ⟨276,156,7,39,1,1,false,true⟩) (by decide +kernel)
  | ⟨6,_⟩ => exact @quick_sound (.marked ⟨277,157,8,30,6,30,false,false⟩) (by decide +kernel)
  | ⟨7,_⟩ => exact @quick_sound (.marked ⟨278,158,8,31,0,29,false,false⟩) (by decide +kernel)
  | ⟨8,_⟩ => exact @quick_sound (.marked ⟨279,159,8,31,0,30,false,false⟩) (by decide +kernel)
  | ⟨9,_⟩ => exact @quick_sound (.marked ⟨280,160,8,31,0,31,false,false⟩) (by decide +kernel)
  | ⟨10,_⟩ => exact @quick_sound (.marked ⟨281,161,8,31,1,31,true,false⟩) (by decide +kernel)
  | ⟨11,_⟩ => exact @quick_sound (.marked ⟨282,162,9,31,1,1,true,true⟩) (by decide +kernel)
  | ⟨12,_⟩ => exact @quick_sound (.marked ⟨283,163,10,25,7,25,false,false⟩) (by decide +kernel)
  | ⟨13,_⟩ => exact @quick_sound (.marked ⟨284,164,10,25,8,25,false,false⟩) (by decide +kernel)
  | ⟨14,_⟩ => exact @quick_sound (.marked ⟨285,165,10,25,9,25,false,false⟩) (by decide +kernel)
  | ⟨15,_⟩ => exact @quick_sound (.marked ⟨286,166,6,40,5,40,false,false⟩) (by decide +kernel)
  | ⟨n+16,h⟩ => omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem good_b41 (j : Fin 16) : good ((b41)[j.val]!) = true := by
  match j with
  | ⟨0,_⟩ => exact @quick_sound (.marked ⟨287,167,6,41,0,40,false,false⟩) (by decide +kernel)
  | ⟨1,_⟩ => exact @quick_sound (.marked ⟨316,196,8,35,0,35,false,false⟩) (by decide +kernel)
  | ⟨2,_⟩ => exact @quick_sound (.marked ⟨317,197,8,35,1,35,true,false⟩) (by decide +kernel)
  | ⟨3,_⟩ => exact @quick_sound (.marked ⟨318,198,9,35,1,1,true,true⟩) (by decide +kernel)
  | ⟨4,_⟩ => exact @quick_sound (.marked ⟨319,199,10,28,10,28,false,false⟩) (by decide +kernel)
  | ⟨5,_⟩ => exact @quick_sound (.marked ⟨360,240,6,51,2,51,false,false⟩) (by decide +kernel)
  | ⟨6,_⟩ => exact @quick_sound (.marked ⟨361,241,6,51,3,51,false,false⟩) (by decide +kernel)
  | ⟨7,_⟩ => exact @quick_sound (.marked ⟨368,248,12,28,3,28,false,false⟩) (by decide +kernel)
  | ⟨8,_⟩ => exact @quick_sound (.marked ⟨369,249,8,40,8,40,false,false⟩) (by decide +kernel)
  | ⟨9,_⟩ => exact @quick_sound (.marked ⟨370,250,8,41,0,41,false,false⟩) (by decide +kernel)
  | ⟨10,_⟩ => exact @quick_sound (.marked ⟨371,251,6,52,6,52,false,false⟩) (by decide +kernel)
  | ⟨11,_⟩ => exact @quick_sound (.marked ⟨390,270,8,43,2,43,false,false⟩) (by decide +kernel)
  | ⟨12,_⟩ => exact @quick_sound (.marked ⟨391,271,6,55,5,55,false,false⟩) (by decide +kernel)
  | ⟨13,_⟩ => exact @quick_sound (.marked ⟨400,280,6,57,0,57,false,false⟩) (by decide +kernel)
  | ⟨14,_⟩ => exact @quick_sound (.marked ⟨401,281,6,57,1,57,true,false⟩) (by decide +kernel)
  | ⟨15,_⟩ => exact @quick_sound (.marked ⟨402,282,7,57,1,1,true,true⟩) (by decide +kernel)
  | ⟨n+16,h⟩ => omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem good_b42 (j : Fin 16) : good ((b42)[j.val]!) = true := by
  match j with
  | ⟨0,_⟩ => exact @quick_sound (.marked ⟨403,283,8,45,0,42,false,false⟩) (by decide +kernel)
  | ⟨1,_⟩ => exact @quick_sound (.marked ⟨448,328,6,64,0,63,false,false⟩) (by decide +kernel)
  | ⟨2,_⟩ => exact @quick_sound (.marked ⟨449,329,6,64,0,64,false,false⟩) (by decide +kernel)
  | ⟨3,_⟩ => exact @quick_sound (.marked ⟨450,330,6,64,1,64,false,false⟩) (by decide +kernel)
  | ⟨4,_⟩ => exact @quick_sound (.marked ⟨451,331,6,64,2,64,false,false⟩) (by decide +kernel)
  | ⟨5,_⟩ => exact @quick_sound (.marked ⟨466,346,8,52,0,49,false,false⟩) (by decide +kernel)
  | ⟨6,_⟩ => exact @quick_sound (.marked ⟨467,347,8,52,0,50,false,false⟩) (by decide +kernel)
  | ⟨7,_⟩ => exact @quick_sound (.marked ⟨468,348,8,52,0,51,false,false⟩) (by decide +kernel)
  | ⟨8,_⟩ => exact @quick_sound (.marked ⟨469,349,6,66,6,66,false,false⟩) (by decide +kernel)
  | ⟨9,_⟩ => exact @quick_sound (.marked ⟨538,418,6,77,0,75,false,false⟩) (by decide +kernel)
  | ⟨10,_⟩ => exact @quick_sound (.marked ⟨539,419,6,77,0,76,false,false⟩) (by decide +kernel)
  | ⟨11,_⟩ => exact @quick_sound (.marked ⟨580,460,6,83,0,81,false,false⟩) (by decide +kernel)
  | ⟨12,_⟩ => exact @quick_sound (.marked ⟨581,461,6,83,0,82,false,false⟩) (by decide +kernel)
  | ⟨13,_⟩ => exact @quick_sound (.marked ⟨610,490,6,87,0,87,false,false⟩) (by decide +kernel)
  | ⟨14,_⟩ => exact @quick_sound (.marked ⟨611,491,6,87,1,87,false,false⟩) (by decide +kernel)
  | ⟨15,_⟩ => exact @quick_sound (.marked ⟨830,710,6,119,0,115,false,false⟩) (by decide +kernel)
  | ⟨n+16,h⟩ => omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem good_b43 (j : Fin 16) : good ((b43)[j.val]!) = true := by
  match j with
  | ⟨0,_⟩ => exact @quick_sound (.marked ⟨831,711,6,119,0,116,false,false⟩) (by decide +kernel)
  | ⟨1,_⟩ => exact @quick_sound (.marked ⟨832,712,6,119,0,117,false,false⟩) (by decide +kernel)
  | ⟨2,_⟩ => exact @quick_sound (.marked ⟨833,713,6,119,0,118,false,false⟩) (by decide +kernel)
  | ⟨3,_⟩ => exact @quick_sound (.marked ⟨262,136,3,65,1,65,true,false⟩) (by decide +kernel)
  | ⟨4,_⟩ => exact @quick_sound (.marked ⟨263,137,4,65,1,1,true,true⟩) (by decide +kernel)
  | ⟨5,_⟩ => exact @quick_sound (.marked ⟨264,138,11,22,0,21,false,false⟩) (by decide +kernel)
  | ⟨6,_⟩ => exact @quick_sound (.marked ⟨265,139,4,52,4,52,false,false⟩) (by decide +kernel)
  | ⟨7,_⟩ => exact @quick_sound (.marked ⟨316,166,3,78,3,78,false,false⟩) (by decide +kernel)
  | ⟨8,_⟩ => exact @quick_sound (.marked ⟨317,167,3,79,0,79,false,false⟩) (by decide +kernel)
  | ⟨9,_⟩ => exact @quick_sound (.marked ⟨318,168,3,79,1,79,false,false⟩) (by decide +kernel)
  | ⟨10,_⟩ => exact @quick_sound (.marked ⟨319,169,3,79,2,79,false,false⟩) (by decide +kernel)
  | ⟨11,_⟩ => exact @quick_sound (.marked ⟨360,210,6,51,2,51,false,false⟩) (by decide +kernel)
  | ⟨12,_⟩ => exact @quick_sound (.marked ⟨361,211,6,51,3,51,false,false⟩) (by decide +kernel)
  | ⟨13,_⟩ => exact @quick_sound (.marked ⟨368,218,3,92,0,91,false,false⟩) (by decide +kernel)
  | ⟨14,_⟩ => exact @quick_sound (.marked ⟨369,219,3,92,0,92,false,false⟩) (by decide +kernel)
  | ⟨15,_⟩ => exact @quick_sound (.marked ⟨370,220,3,92,1,92,true,false⟩) (by decide +kernel)
  | ⟨n+16,h⟩ => omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem good_b44 (j : Fin 16) : good ((b44)[j.val]!) = true := by
  match j with
  | ⟨0,_⟩ => exact @quick_sound (.marked ⟨371,221,4,92,1,1,true,true⟩) (by decide +kernel)
  | ⟨1,_⟩ => exact @quick_sound (.marked ⟨390,240,3,97,1,97,false,false⟩) (by decide +kernel)
  | ⟨2,_⟩ => exact @quick_sound (.marked ⟨391,241,3,97,2,97,false,false⟩) (by decide +kernel)
  | ⟨3,_⟩ => exact @quick_sound (.marked ⟨400,250,3,99,3,99,false,false⟩) (by decide +kernel)
  | ⟨4,_⟩ => exact @quick_sound (.marked ⟨401,251,3,100,0,100,false,false⟩) (by decide +kernel)
  | ⟨5,_⟩ => exact @quick_sound (.marked ⟨402,252,3,100,1,100,false,false⟩) (by decide +kernel)
  | ⟨6,_⟩ => exact @quick_sound (.marked ⟨403,253,3,100,2,100,false,false⟩) (by decide +kernel)
  | ⟨7,_⟩ => exact @quick_sound (.marked ⟨404,254,3,101,0,100,false,false⟩) (by decide +kernel)
  | ⟨8,_⟩ => exact @quick_sound (.marked ⟨405,255,3,101,0,101,false,false⟩) (by decide +kernel)
  | ⟨9,_⟩ => exact @quick_sound (.marked ⟨406,256,3,101,1,101,true,false⟩) (by decide +kernel)
  | ⟨10,_⟩ => exact @quick_sound (.marked ⟨407,257,4,101,1,1,true,true⟩) (by decide +kernel)
  | ⟨11,_⟩ => exact @quick_sound (.marked ⟨448,298,3,111,3,111,false,false⟩) (by decide +kernel)
  | ⟨12,_⟩ => exact @quick_sound (.marked ⟨449,299,3,112,0,112,false,false⟩) (by decide +kernel)
  | ⟨13,_⟩ => exact @quick_sound (.marked ⟨450,300,3,112,1,112,false,false⟩) (by decide +kernel)
  | ⟨14,_⟩ => exact @quick_sound (.marked ⟨451,301,3,112,2,112,false,false⟩) (by decide +kernel)
  | ⟨15,_⟩ => exact @quick_sound (.marked ⟨452,302,3,113,0,112,false,false⟩) (by decide +kernel)
  | ⟨n+16,h⟩ => omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem good_b45 (j : Fin 16) : good ((b45)[j.val]!) = true := by
  match j with
  | ⟨0,_⟩ => exact @quick_sound (.marked ⟨453,303,3,113,0,113,false,false⟩) (by decide +kernel)
  | ⟨1,_⟩ => exact @quick_sound (.marked ⟨454,304,3,113,1,113,true,false⟩) (by decide +kernel)
  | ⟨2,_⟩ => exact @quick_sound (.marked ⟨455,305,4,113,1,1,true,true⟩) (by decide +kernel)
  | ⟨3,_⟩ => exact @quick_sound (.marked ⟨456,306,12,35,0,35,false,false⟩) (by decide +kernel)
  | ⟨4,_⟩ => exact @quick_sound (.marked ⟨457,307,12,35,1,35,true,false⟩) (by decide +kernel)
  | ⟨5,_⟩ => exact @quick_sound (.marked ⟨458,308,13,35,1,1,true,true⟩) (by decide +kernel)
  | ⟨6,_⟩ => exact @quick_sound (.marked ⟨459,309,8,50,8,50,false,false⟩) (by decide +kernel)
  | ⟨7,_⟩ => exact @quick_sound (.marked ⟨460,310,3,114,3,114,false,false⟩) (by decide +kernel)
  | ⟨8,_⟩ => exact @quick_sound (.marked ⟨461,311,3,115,0,115,false,false⟩) (by decide +kernel)
  | ⟨9,_⟩ => exact @quick_sound (.marked ⟨462,312,3,115,1,115,false,false⟩) (by decide +kernel)
  | ⟨10,_⟩ => exact @quick_sound (.marked ⟨463,313,3,115,2,115,false,false⟩) (by decide +kernel)
  | ⟨11,_⟩ => exact @quick_sound (.marked ⟨464,314,3,116,0,115,false,false⟩) (by decide +kernel)
  | ⟨12,_⟩ => exact @quick_sound (.marked ⟨465,315,3,116,0,116,false,false⟩) (by decide +kernel)
  | ⟨13,_⟩ => exact @quick_sound (.marked ⟨466,316,3,116,1,116,true,false⟩) (by decide +kernel)
  | ⟨14,_⟩ => exact @quick_sound (.marked ⟨467,317,4,116,1,1,true,true⟩) (by decide +kernel)
  | ⟨15,_⟩ => exact @quick_sound (.marked ⟨468,318,8,52,0,51,false,false⟩) (by decide +kernel)
  | ⟨n+16,h⟩ => omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem good_b46 (j : Fin 16) : good ((b46)[j.val]!) = true := by
  match j with
  | ⟨0,_⟩ => exact @quick_sound (.marked ⟨469,319,6,66,6,66,false,false⟩) (by decide +kernel)
  | ⟨1,_⟩ => exact @quick_sound (.marked ⟨494,344,7,61,5,61,false,false⟩) (by decide +kernel)
  | ⟨2,_⟩ => exact @quick_sound (.marked ⟨495,345,7,61,6,61,false,false⟩) (by decide +kernel)
  | ⟨3,_⟩ => exact @quick_sound (.marked ⟨496,346,3,123,3,123,false,false⟩) (by decide +kernel)
  | ⟨4,_⟩ => exact @quick_sound (.marked ⟨497,347,3,124,0,124,false,false⟩) (by decide +kernel)
  | ⟨5,_⟩ => exact @quick_sound (.marked ⟨580,430,3,144,3,144,false,false⟩) (by decide +kernel)
  | ⟨6,_⟩ => exact @quick_sound (.marked ⟨581,431,3,145,0,145,false,false⟩) (by decide +kernel)
  | ⟨7,_⟩ => exact @quick_sound (.marked ⟨368,188,7,46,0,45,false,false⟩) (by decide +kernel)
  | ⟨8,_⟩ => exact @quick_sound (.marked ⟨369,189,7,46,0,46,false,false⟩) (by decide +kernel)
  | ⟨9,_⟩ => exact @quick_sound (.marked ⟨370,190,7,46,1,46,true,false⟩) (by decide +kernel)
  | ⟨10,_⟩ => exact @quick_sound (.marked ⟨371,191,6,52,6,52,false,false⟩) (by decide +kernel)
  | ⟨11,_⟩ => exact @quick_sound (.hom ⟨390,210,10,18,2,2,2,1,2⟩) (by decide +kernel)
  | ⟨12,_⟩ => exact @quick_sound (.marked ⟨391,211,7,48,6,48,false,false⟩) (by decide +kernel)
  | ⟨13,_⟩ => exact @quick_sound (.marked ⟨400,220,6,57,0,57,false,false⟩) (by decide +kernel)
  | ⟨14,_⟩ => exact @quick_sound (.marked ⟨401,221,6,57,1,57,true,false⟩) (by decide +kernel)
  | ⟨15,_⟩ => exact @quick_sound (.marked ⟨402,222,7,57,1,1,true,true⟩) (by decide +kernel)
  | ⟨n+16,h⟩ => omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem good_b47 (j : Fin 16) : good ((b47)[j.val]!) = true := by
  match j with
  | ⟨0,_⟩ => exact @quick_sound (.marked ⟨403,223,12,31,0,30,false,false⟩) (by decide +kernel)
  | ⟨1,_⟩ => exact @quick_sound (.marked ⟨448,268,6,64,0,63,false,false⟩) (by decide +kernel)
  | ⟨2,_⟩ => exact @quick_sound (.marked ⟨449,269,6,64,0,64,false,false⟩) (by decide +kernel)
  | ⟨3,_⟩ => exact @quick_sound (.marked ⟨450,270,6,64,1,64,false,false⟩) (by decide +kernel)
  | ⟨4,_⟩ => exact @quick_sound (.marked ⟨451,271,7,64,1,1,false,true⟩) (by decide +kernel)
  | ⟨5,_⟩ => exact @quick_sound (.marked ⟨466,286,7,58,1,58,true,false⟩) (by decide +kernel)
  | ⟨6,_⟩ => exact @quick_sound (.marked ⟨467,287,8,58,1,1,true,true⟩) (by decide +kernel)
  | ⟨7,_⟩ => exact @quick_sound (.marked ⟨468,288,10,42,5,42,false,false⟩) (by decide +kernel)
  | ⟨8,_⟩ => exact @quick_sound (.marked ⟨469,289,6,66,6,66,false,false⟩) (by decide +kernel)
  | ⟨9,_⟩ => exact @quick_sound (.marked ⟨492,312,12,37,10,37,false,false⟩) (by decide +kernel)
  | ⟨10,_⟩ => exact @quick_sound (.marked ⟨493,313,12,37,11,37,false,false⟩) (by decide +kernel)
  | ⟨11,_⟩ => exact @quick_sound (.marked ⟨580,400,16,34,1,34,false,false⟩) (by decide +kernel)
  | ⟨12,_⟩ => exact @quick_sound (.marked ⟨581,401,6,82,6,82,false,false⟩) (by decide +kernel)
  | ⟨13,_⟩ => exact @quick_sound (.marked ⟨610,430,6,87,0,87,false,false⟩) (by decide +kernel)
  | ⟨14,_⟩ => exact @quick_sound (.marked ⟨611,431,6,87,1,87,true,false⟩) (by decide +kernel)
  | ⟨15,_⟩ => exact @quick_sound (.marked ⟨830,650,6,118,3,118,false,false⟩) (by decide +kernel)
  | ⟨n+16,h⟩ => omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem good_b48 (j : Fin 16) : good ((b48)[j.val]!) = true := by
  match j with
  | ⟨0,_⟩ => exact @quick_sound (.marked ⟨831,651,6,118,4,118,false,false⟩) (by decide +kernel)
  | ⟨1,_⟩ => exact @quick_sound (.marked ⟨832,652,6,118,5,118,false,false⟩) (by decide +kernel)
  | ⟨2,_⟩ => exact @quick_sound (.marked ⟨833,653,6,119,0,118,false,false⟩) (by decide +kernel)
  | ⟨3,_⟩ => exact @quick_sound (.marked ⟨423,213,7,53,0,51,false,false⟩) (by decide +kernel)
  | ⟨4,_⟩ => exact @quick_sound (.marked ⟨424,214,3,105,3,105,false,false⟩) (by decide +kernel)
  | ⟨5,_⟩ => exact @quick_sound (.marked ⟨425,215,3,106,0,106,false,false⟩) (by decide +kernel)
  | ⟨6,_⟩ => exact @quick_sound (.marked ⟨426,216,3,106,1,106,false,false⟩) (by decide +kernel)
  | ⟨7,_⟩ => exact @quick_sound (.marked ⟨427,217,3,106,2,106,false,false⟩) (by decide +kernel)
  | ⟨8,_⟩ => exact @quick_sound (.marked ⟨428,218,3,107,0,106,false,false⟩) (by decide +kernel)
  | ⟨9,_⟩ => exact @quick_sound (.marked ⟨429,219,3,107,0,107,false,false⟩) (by decide +kernel)
  | ⟨10,_⟩ => exact @quick_sound (.marked ⟨430,220,3,107,1,107,true,false⟩) (by decide +kernel)
  | ⟨11,_⟩ => exact @quick_sound (.marked ⟨431,221,4,107,1,1,true,true⟩) (by decide +kernel)
  | ⟨12,_⟩ => exact @quick_sound (.marked ⟨432,222,11,39,1,1,true,true⟩) (by decide +kernel)
  | ⟨13,_⟩ => exact @quick_sound (.marked ⟨433,223,11,36,0,36,false,false⟩) (by decide +kernel)
  | ⟨14,_⟩ => exact @quick_sound (.marked ⟨434,224,11,36,1,36,false,false⟩) (by decide +kernel)
  | ⟨15,_⟩ => exact @quick_sound (.marked ⟨435,225,12,36,1,1,false,true⟩) (by decide +kernel)
  | ⟨n+16,h⟩ => omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem good_b49 (j : Fin 16) : good ((b49)[j.val]!) = true := by
  match j with
  | ⟨0,_⟩ => exact @quick_sound (.marked ⟨436,226,3,108,3,108,false,false⟩) (by decide +kernel)
  | ⟨1,_⟩ => exact @quick_sound (.marked ⟨437,227,3,109,0,109,false,false⟩) (by decide +kernel)
  | ⟨2,_⟩ => exact @quick_sound (.hom ⟨446,236,6,24,0,1,2,2,2⟩) (by decide +kernel)
  | ⟨3,_⟩ => exact @quick_sound (.hom ⟨447,237,6,24,1,1,2,2,2⟩) (by decide +kernel)
  | ⟨4,_⟩ => exact @quick_sound (.marked ⟨448,238,3,111,3,111,false,false⟩) (by decide +kernel)
  | ⟨5,_⟩ => exact @quick_sound (.marked ⟨449,239,3,112,0,112,false,false⟩) (by decide +kernel)
  | ⟨6,_⟩ => exact @quick_sound (.marked ⟨450,240,3,112,1,112,false,false⟩) (by decide +kernel)
  | ⟨7,_⟩ => exact @quick_sound (.marked ⟨451,241,3,112,2,112,false,false⟩) (by decide +kernel)
  | ⟨8,_⟩ => exact @quick_sound (.marked ⟨466,256,3,116,1,116,true,false⟩) (by decide +kernel)
  | ⟨9,_⟩ => exact @quick_sound (.marked ⟨467,257,4,116,1,1,true,true⟩) (by decide +kernel)
  | ⟨10,_⟩ => exact @quick_sound (.marked ⟨468,258,11,39,0,38,false,false⟩) (by decide +kernel)
  | ⟨11,_⟩ => exact @quick_sound (.marked ⟨469,259,11,39,0,39,false,false⟩) (by decide +kernel)
  | ⟨12,_⟩ => exact @quick_sound (.marked ⟨470,260,11,39,1,39,true,false⟩) (by decide +kernel)
  | ⟨13,_⟩ => exact @quick_sound (.marked ⟨471,261,7,58,6,58,false,false⟩) (by decide +kernel)
  | ⟨14,_⟩ => exact @quick_sound (.marked ⟨472,262,3,117,3,117,false,false⟩) (by decide +kernel)
  | ⟨15,_⟩ => exact @quick_sound (.marked ⟨473,263,3,118,0,118,false,false⟩) (by decide +kernel)
  | ⟨n+16,h⟩ => omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem good_b50 (j : Fin 16) : good ((b50)[j.val]!) = true := by
  match j with
  | ⟨0,_⟩ => exact @quick_sound (.marked ⟨504,294,19,25,3,25,false,false⟩) (by decide +kernel)
  | ⟨1,_⟩ => exact @quick_sound (.marked ⟨505,295,20,25,1,3,true,false⟩) (by decide +kernel)
  | ⟨2,_⟩ => exact @quick_sound (.marked ⟨506,296,21,23,0,22,false,false⟩) (by decide +kernel)
  | ⟨3,_⟩ => exact @quick_sound (.marked ⟨507,297,21,23,0,23,false,false⟩) (by decide +kernel)
  | ⟨4,_⟩ => exact @quick_sound (.marked ⟨508,298,3,126,3,126,false,false⟩) (by decide +kernel)
  | ⟨5,_⟩ => exact @quick_sound (.marked ⟨509,299,3,127,0,127,false,false⟩) (by decide +kernel)
  | ⟨6,_⟩ => exact @quick_sound (.marked ⟨510,300,3,127,1,127,false,false⟩) (by decide +kernel)
  | ⟨7,_⟩ => exact @quick_sound (.marked ⟨511,301,3,127,2,127,false,false⟩) (by decide +kernel)
  | ⟨8,_⟩ => exact @quick_sound (.marked ⟨512,302,3,128,0,127,false,false⟩) (by decide +kernel)
  | ⟨9,_⟩ => exact @quick_sound (.marked ⟨513,303,3,128,0,128,false,false⟩) (by decide +kernel)
  | ⟨10,_⟩ => exact @quick_sound (.marked ⟨514,304,3,128,1,128,true,false⟩) (by decide +kernel)
  | ⟨11,_⟩ => exact @quick_sound (.marked ⟨515,305,4,128,1,1,true,true⟩) (by decide +kernel)
  | ⟨12,_⟩ => exact @quick_sound (.marked ⟨516,306,8,64,2,1,false,true⟩) (by decide +kernel)
  | ⟨13,_⟩ => exact @quick_sound (.marked ⟨517,307,10,46,10,46,false,false⟩) (by decide +kernel)
  | ⟨14,_⟩ => exact @quick_sound (.marked ⟨548,338,3,137,0,136,false,false⟩) (by decide +kernel)
  | ⟨15,_⟩ => exact @quick_sound (.marked ⟨549,339,3,137,0,137,false,false⟩) (by decide +kernel)
  | ⟨n+16,h⟩ => omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem good_b51 (j : Fin 16) : good ((b51)[j.val]!) = true := by
  match j with
  | ⟨0,_⟩ => exact @quick_sound (.marked ⟨550,340,3,137,1,137,true,false⟩) (by decide +kernel)
  | ⟨1,_⟩ => exact @quick_sound (.marked ⟨551,341,4,137,1,1,true,true⟩) (by decide +kernel)
  | ⟨2,_⟩ => exact @quick_sound (.marked ⟨552,342,8,61,2,61,false,false⟩) (by decide +kernel)
  | ⟨3,_⟩ => exact @quick_sound (.marked ⟨553,343,9,61,1,2,true,false⟩) (by decide +kernel)
  | ⟨4,_⟩ => exact @quick_sound (.marked ⟨554,344,19,29,1,1,true,true⟩) (by decide +kernel)
  | ⟨5,_⟩ => exact @quick_sound (.hom ⟨555,345,18,21,2,1,1,2,2⟩) (by decide +kernel)
  | ⟨6,_⟩ => exact @quick_sound (.marked ⟨556,346,3,138,3,138,false,false⟩) (by decide +kernel)
  | ⟨7,_⟩ => exact @quick_sound (.marked ⟨557,347,3,139,0,139,false,false⟩) (by decide +kernel)
  | ⟨8,_⟩ => exact @quick_sound (.marked ⟨558,348,3,139,1,139,false,false⟩) (by decide +kernel)
  | ⟨9,_⟩ => exact @quick_sound (.marked ⟨559,349,3,139,2,139,false,false⟩) (by decide +kernel)
  | ⟨10,_⟩ => exact @quick_sound (.marked ⟨574,364,3,143,1,143,true,false⟩) (by decide +kernel)
  | ⟨11,_⟩ => exact @quick_sound (.marked ⟨575,365,4,143,1,1,true,true⟩) (by decide +kernel)
  | ⟨12,_⟩ => exact @quick_sound (.marked ⟨576,366,11,48,0,47,false,false⟩) (by decide +kernel)
  | ⟨13,_⟩ => exact @quick_sound (.marked ⟨577,367,11,48,0,48,false,false⟩) (by decide +kernel)
  | ⟨14,_⟩ => exact @quick_sound (.marked ⟨578,368,11,48,1,48,false,false⟩) (by decide +kernel)
  | ⟨15,_⟩ => exact @quick_sound (.marked ⟨579,369,12,48,1,1,false,true⟩) (by decide +kernel)
  | ⟨n+16,h⟩ => omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem good_b52 (j : Fin 16) : good ((b52)[j.val]!) = true := by
  match j with
  | ⟨0,_⟩ => exact @quick_sound (.marked ⟨580,370,3,144,3,144,false,false⟩) (by decide +kernel)
  | ⟨1,_⟩ => exact @quick_sound (.marked ⟨581,371,3,145,0,145,false,false⟩) (by decide +kernel)
  | ⟨2,_⟩ => exact @quick_sound (.marked ⟨582,372,3,145,1,145,false,false⟩) (by decide +kernel)
  | ⟨3,_⟩ => exact @quick_sound (.marked ⟨583,373,3,145,2,145,false,false⟩) (by decide +kernel)
  | ⟨4,_⟩ => exact @quick_sound (.marked ⟨602,392,18,31,12,31,false,false⟩) (by decide +kernel)
  | ⟨5,_⟩ => exact @quick_sound (.marked ⟨603,393,8,66,8,66,false,false⟩) (by decide +kernel)
  | ⟨6,_⟩ => exact @quick_sound (.marked ⟨604,394,3,150,3,150,false,false⟩) (by decide +kernel)
  | ⟨7,_⟩ => exact @quick_sound (.marked ⟨605,395,3,151,0,151,false,false⟩) (by decide +kernel)
  | ⟨8,_⟩ => exact @quick_sound (.marked ⟨606,396,3,151,1,151,false,false⟩) (by decide +kernel)
  | ⟨9,_⟩ => exact @quick_sound (.marked ⟨607,397,3,151,2,151,false,false⟩) (by decide +kernel)
  | ⟨10,_⟩ => exact @quick_sound (.marked ⟨608,398,3,152,0,151,false,false⟩) (by decide +kernel)
  | ⟨11,_⟩ => exact @quick_sound (.marked ⟨609,399,3,152,0,152,false,false⟩) (by decide +kernel)
  | ⟨12,_⟩ => exact @quick_sound (.marked ⟨610,400,3,152,1,152,true,false⟩) (by decide +kernel)
  | ⟨13,_⟩ => exact @quick_sound (.marked ⟨611,401,4,152,1,1,true,true⟩) (by decide +kernel)
  | ⟨14,_⟩ => exact @quick_sound (.marked ⟨628,418,3,156,3,156,false,false⟩) (by decide +kernel)
  | ⟨15,_⟩ => exact @quick_sound (.marked ⟨629,419,3,157,0,157,false,false⟩) (by decide +kernel)
  | ⟨n+16,h⟩ => omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem good_b53 (j : Fin 16) : good ((b53)[j.val]!) = true := by
  match j with
  | ⟨0,_⟩ => exact @quick_sound (.marked ⟨642,432,3,160,1,160,false,false⟩) (by decide +kernel)
  | ⟨1,_⟩ => exact @quick_sound (.marked ⟨643,433,3,160,2,160,false,false⟩) (by decide +kernel)
  | ⟨2,_⟩ => exact @quick_sound (.marked ⟨644,434,3,161,0,160,false,false⟩) (by decide +kernel)
  | ⟨3,_⟩ => exact @quick_sound (.marked ⟨645,435,3,161,0,161,false,false⟩) (by decide +kernel)
  | ⟨4,_⟩ => exact @quick_sound (.marked ⟨646,436,3,161,1,161,true,false⟩) (by decide +kernel)
  | ⟨5,_⟩ => exact @quick_sound (.marked ⟨647,437,4,161,1,1,true,true⟩) (by decide +kernel)
  | ⟨6,_⟩ => exact @quick_sound (.marked ⟨648,438,8,72,0,71,false,false⟩) (by decide +kernel)
  | ⟨7,_⟩ => exact @quick_sound (.marked ⟨649,439,8,72,0,72,false,false⟩) (by decide +kernel)
  | ⟨8,_⟩ => exact @quick_sound (.marked ⟨712,502,3,177,3,177,false,false⟩) (by decide +kernel)
  | ⟨9,_⟩ => exact @quick_sound (.marked ⟨713,503,3,178,0,178,false,false⟩) (by decide +kernel)
  | ⟨10,_⟩ => exact @quick_sound (.marked ⟨724,514,3,180,3,180,false,false⟩) (by decide +kernel)
  | ⟨11,_⟩ => exact @quick_sound (.marked ⟨725,515,3,181,0,181,false,false⟩) (by decide +kernel)
  | ⟨12,_⟩ => exact @quick_sound (.marked ⟨726,516,3,181,1,181,false,false⟩) (by decide +kernel)
  | ⟨13,_⟩ => exact @quick_sound (.marked ⟨727,517,3,181,2,181,false,false⟩) (by decide +kernel)
  | ⟨14,_⟩ => exact @quick_sound (.marked ⟨728,518,3,182,0,181,false,false⟩) (by decide +kernel)
  | ⟨15,_⟩ => exact @quick_sound (.marked ⟨729,519,3,182,0,182,false,false⟩) (by decide +kernel)
  | ⟨n+16,h⟩ => omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem good_b54 (j : Fin 16) : good ((b54)[j.val]!) = true := by
  match j with
  | ⟨0,_⟩ => exact @quick_sound (.marked ⟨730,520,3,182,1,182,true,false⟩) (by decide +kernel)
  | ⟨1,_⟩ => exact @quick_sound (.marked ⟨731,521,4,182,1,1,true,true⟩) (by decide +kernel)
  | ⟨2,_⟩ => exact @quick_sound (.marked ⟨760,550,3,189,3,189,false,false⟩) (by decide +kernel)
  | ⟨3,_⟩ => exact @quick_sound (.marked ⟨761,551,3,190,0,190,false,false⟩) (by decide +kernel)
  | ⟨4,_⟩ => exact @quick_sound (.marked ⟨762,552,3,190,1,190,false,false⟩) (by decide +kernel)
  | ⟨5,_⟩ => exact @quick_sound (.marked ⟨763,553,3,190,2,190,false,false⟩) (by decide +kernel)
  | ⟨6,_⟩ => exact @quick_sound (.marked ⟨764,554,3,191,0,190,false,false⟩) (by decide +kernel)
  | ⟨7,_⟩ => exact @quick_sound (.marked ⟨765,555,3,191,0,191,false,false⟩) (by decide +kernel)
  | ⟨8,_⟩ => exact @quick_sound (.marked ⟨766,556,3,191,1,191,true,false⟩) (by decide +kernel)
  | ⟨9,_⟩ => exact @quick_sound (.marked ⟨767,557,4,191,1,1,true,true⟩) (by decide +kernel)
  | ⟨10,_⟩ => exact @quick_sound (.marked ⟨832,622,3,207,3,207,false,false⟩) (by decide +kernel)
  | ⟨11,_⟩ => exact @quick_sound (.marked ⟨833,623,3,208,0,208,false,false⟩) (by decide +kernel)
  | ⟨12,_⟩ => exact @quick_sound (.marked ⟨834,624,3,208,1,208,false,false⟩) (by decide +kernel)
  | ⟨13,_⟩ => exact @quick_sound (.marked ⟨835,625,3,208,2,208,false,false⟩) (by decide +kernel)
  | ⟨14,_⟩ => exact @quick_sound (.marked ⟨836,626,3,209,0,208,false,false⟩) (by decide +kernel)
  | ⟨15,_⟩ => exact @quick_sound (.marked ⟨837,627,3,209,0,209,false,false⟩) (by decide +kernel)
  | ⟨n+16,h⟩ => omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem good_b55 (j : Fin 16) : good ((b55)[j.val]!) = true := by
  match j with
  | ⟨0,_⟩ => exact @quick_sound (.marked ⟨838,628,3,209,1,209,true,false⟩) (by decide +kernel)
  | ⟨1,_⟩ => exact @quick_sound (.marked ⟨839,629,4,209,1,1,true,false⟩) (by decide +kernel)
  | ⟨2,_⟩ => exact @quick_sound (.marked ⟨840,630,8,93,2,93,false,false⟩) (by decide +kernel)
  | ⟨3,_⟩ => exact @quick_sound (.marked ⟨841,631,8,93,3,93,false,false⟩) (by decide +kernel)
  | ⟨4,_⟩ => exact @quick_sound (.marked ⟨494,254,10,44,9,44,false,false⟩) (by decide +kernel)
  | ⟨5,_⟩ => exact @quick_sound (.marked ⟨495,255,10,45,0,44,false,false⟩) (by decide +kernel)
  | ⟨6,_⟩ => exact @quick_sound (.marked ⟨496,256,10,45,0,45,false,false⟩) (by decide +kernel)
  | ⟨7,_⟩ => exact @quick_sound (.marked ⟨497,257,6,70,6,70,false,false⟩) (by decide +kernel)
  | ⟨8,_⟩ => exact @quick_sound (.hom ⟨580,340,6,34,2,1,2,1,1⟩) (by decide +kernel)
  | ⟨9,_⟩ => exact @quick_sound (.marked ⟨581,341,6,82,6,82,false,false⟩) (by decide +kernel)
  | ⟨10,_⟩ => exact @quick_sound (.marked ⟨610,370,6,87,0,87,false,false⟩) (by decide +kernel)
  | ⟨11,_⟩ => exact @quick_sound (.marked ⟨611,371,6,87,1,87,true,false⟩) (by decide +kernel)
  | ⟨12,_⟩ => exact @quick_sound (.marked ⟨612,372,7,87,1,1,true,true⟩) (by decide +kernel)
  | ⟨13,_⟩ => exact @quick_sound (.marked ⟨613,373,12,47,1,47,true,false⟩) (by decide +kernel)
  | ⟨14,_⟩ => exact @quick_sound (.marked ⟨614,374,13,47,1,1,true,true⟩) (by decide +kernel)
  | ⟨15,_⟩ => exact @quick_sound (.marked ⟨615,375,13,43,12,43,false,false⟩) (by decide +kernel)
  | ⟨n+16,h⟩ => omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem good_b56 (j : Fin 16) : good ((b56)[j.val]!) = true := by
  match j with
  | ⟨0,_⟩ => exact @quick_sound (.marked ⟨616,376,6,87,6,87,false,false⟩) (by decide +kernel)
  | ⟨1,_⟩ => exact @quick_sound (.marked ⟨617,377,6,88,0,88,false,false⟩) (by decide +kernel)
  | ⟨2,_⟩ => exact @quick_sound (.marked ⟨618,378,6,88,1,88,false,false⟩) (by decide +kernel)
  | ⟨3,_⟩ => exact @quick_sound (.marked ⟨619,379,6,88,2,88,false,false⟩) (by decide +kernel)
  | ⟨4,_⟩ => exact @quick_sound (.marked ⟨620,380,6,88,3,88,false,false⟩) (by decide +kernel)
  | ⟨5,_⟩ => exact @quick_sound (.marked ⟨621,381,6,88,4,88,false,false⟩) (by decide +kernel)
  | ⟨6,_⟩ => exact @quick_sound (.marked ⟨622,382,6,89,0,87,false,false⟩) (by decide +kernel)
  | ⟨7,_⟩ => exact @quick_sound (.marked ⟨623,383,6,89,0,88,false,false⟩) (by decide +kernel)
  | ⟨8,_⟩ => exact @quick_sound (.marked ⟨670,430,17,39,5,1,false,false⟩) (by decide +kernel)
  | ⟨9,_⟩ => exact @quick_sound (.marked ⟨671,431,10,60,10,60,false,false⟩) (by decide +kernel)
  | ⟨10,_⟩ => exact @quick_sound (.marked ⟨832,592,6,119,0,117,false,false⟩) (by decide +kernel)
  | ⟨11,_⟩ => exact @quick_sound (.marked ⟨833,593,6,119,0,118,false,false⟩) (by decide +kernel)
  | ⟨12,_⟩ => exact @quick_sound (.marked ⟨580,310,3,144,3,144,false,false⟩) (by decide +kernel)
  | ⟨13,_⟩ => exact @quick_sound (.marked ⟨581,311,3,145,0,145,false,false⟩) (by decide +kernel)
  | ⟨14,_⟩ => exact @quick_sound (.marked ⟨610,340,3,152,1,152,true,false⟩) (by decide +kernel)
  | ⟨15,_⟩ => exact @quick_sound (.marked ⟨611,341,4,152,1,1,true,true⟩) (by decide +kernel)
  | ⟨n+16,h⟩ => omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem good_b57 (j : Fin 16) : good ((b57)[j.val]!) = true := by
  match j with
  | ⟨0,_⟩ => exact @quick_sound (.marked ⟨612,342,7,87,1,1,true,true⟩) (by decide +kernel)
  | ⟨1,_⟩ => exact @quick_sound (.marked ⟨613,343,13,43,13,40,false,false⟩) (by decide +kernel)
  | ⟨2,_⟩ => exact @quick_sound (.marked ⟨614,344,13,44,0,41,false,false⟩) (by decide +kernel)
  | ⟨3,_⟩ => exact @quick_sound (.marked ⟨615,345,10,55,9,55,false,false⟩) (by decide +kernel)
  | ⟨4,_⟩ => exact @quick_sound (.marked ⟨616,346,3,153,3,153,false,false⟩) (by decide +kernel)
  | ⟨5,_⟩ => exact @quick_sound (.marked ⟨617,347,3,154,0,154,false,false⟩) (by decide +kernel)
  | ⟨6,_⟩ => exact @quick_sound (.marked ⟨618,348,3,154,1,154,false,false⟩) (by decide +kernel)
  | ⟨7,_⟩ => exact @quick_sound (.marked ⟨619,349,3,154,2,154,false,false⟩) (by decide +kernel)
  | ⟨8,_⟩ => exact @quick_sound (.marked ⟨620,350,3,155,0,154,false,false⟩) (by decide +kernel)
  | ⟨9,_⟩ => exact @quick_sound (.marked ⟨621,351,3,155,0,155,false,false⟩) (by decide +kernel)
  | ⟨10,_⟩ => exact @quick_sound (.marked ⟨622,352,3,155,1,155,true,false⟩) (by decide +kernel)
  | ⟨11,_⟩ => exact @quick_sound (.marked ⟨623,353,4,155,1,1,true,true⟩) (by decide +kernel)
  | ⟨12,_⟩ => exact @quick_sound (.marked ⟨832,562,3,207,3,207,false,false⟩) (by decide +kernel)
  | ⟨13,_⟩ => exact @quick_sound (.marked ⟨833,563,3,208,0,208,false,false⟩) (by decide +kernel)
  | ⟨14,_⟩ => exact @quick_sound (.marked ⟨610,310,6,87,0,87,false,false⟩) (by decide +kernel)
  | ⟨15,_⟩ => exact @quick_sound (.marked ⟨611,311,6,87,1,87,true,false⟩) (by decide +kernel)
  | ⟨n+16,h⟩ => omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem good_b58 (j : Fin 16) : good ((b58)[j.val]!) = true := by
  match j with
  | ⟨0,_⟩ => exact @quick_sound (.marked ⟨678,378,25,26,1,26,false,false⟩) (by decide +kernel)
  | ⟨1,_⟩ => exact @quick_sound (.marked ⟨679,379,6,96,6,96,false,false⟩) (by decide +kernel)
  | ⟨2,_⟩ => exact @quick_sound (.marked ⟨830,530,6,118,3,118,false,false⟩) (by decide +kernel)
  | ⟨3,_⟩ => exact @quick_sound (.marked ⟨831,531,6,118,4,118,false,false⟩) (by decide +kernel)
  | ⟨4,_⟩ => exact @quick_sound (.marked ⟨832,532,6,118,5,118,false,false⟩) (by decide +kernel)
  | ⟨5,_⟩ => exact @quick_sound (.marked ⟨833,533,6,118,6,118,false,false⟩) (by decide +kernel)
  | ⟨6,_⟩ => exact @quick_sound (.marked ⟨678,348,3,169,1,169,false,false⟩) (by decide +kernel)
  | ⟨7,_⟩ => exact @quick_sound (.marked ⟨679,349,3,169,2,169,false,false⟩) (by decide +kernel)
  | ⟨8,_⟩ => exact @quick_sound (.marked ⟨832,502,3,207,3,207,false,false⟩) (by decide +kernel)
  | ⟨9,_⟩ => exact @quick_sound (.marked ⟨833,503,3,208,0,208,false,false⟩) (by decide +kernel)
  | ⟨10,_⟩ => exact @quick_sound (.marked ⟨832,472,15,52,0,51,false,false⟩) (by decide +kernel)
  | ⟨11,_⟩ => exact @quick_sound (.marked ⟨833,473,6,118,6,118,false,false⟩) (by decide +kernel)
  | ⟨12,_⟩ => exact @quick_sound (.marked ⟨830,440,11,75,0,4,false,false⟩) (by decide +kernel)
  | ⟨13,_⟩ => exact @quick_sound (.marked ⟨831,441,6,118,4,118,false,false⟩) (by decide +kernel)
  | ⟨14,_⟩ => exact @quick_sound (.marked ⟨832,442,3,207,3,207,false,false⟩) (by decide +kernel)
  | ⟨15,_⟩ => exact @quick_sound (.marked ⟨833,443,3,208,0,208,false,false⟩) (by decide +kernel)
  | ⟨n+16,h⟩ => omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem good_b59 (j : Fin 16) : good ((b59)[j.val]!) = true := by
  match j with
  | ⟨0,_⟩ => exact @quick_sound (.marked ⟨864,444,23,36,0,35,false,false⟩) (by decide +kernel)
  | ⟨1,_⟩ => exact @quick_sound (.marked ⟨865,445,16,50,14,50,false,false⟩) (by decide +kernel)
  | ⟨2,_⟩ => exact @quick_sound (.marked ⟨866,446,16,51,0,49,false,false⟩) (by decide +kernel)
  | ⟨3,_⟩ => exact @quick_sound (.marked ⟨867,447,16,51,0,50,false,false⟩) (by decide +kernel)
  | ⟨4,_⟩ => exact @quick_sound (.marked ⟨868,448,16,51,0,51,false,false⟩) (by decide +kernel)
  | ⟨5,_⟩ => exact @quick_sound (.marked ⟨869,449,10,78,10,78,false,false⟩) (by decide +kernel)
  | ⟨6,_⟩ => exact @quick_sound (.marked ⟨896,476,27,33,1,3,true,false⟩) (by decide +kernel)
  | ⟨7,_⟩ => exact @quick_sound (.marked ⟨897,477,22,38,22,38,false,false⟩) (by decide +kernel)
  | ⟨8,_⟩ => exact @quick_sound (.marked ⟨898,478,22,39,0,39,false,false⟩) (by decide +kernel)
  | ⟨9,_⟩ => exact @quick_sound (.marked ⟨899,479,22,39,1,39,false,false⟩) (by decide +kernel)
  | ⟨10,_⟩ => exact @quick_sound (.marked ⟨910,490,8,101,0,101,false,false⟩) (by decide +kernel)
  | ⟨11,_⟩ => exact @quick_sound (.marked ⟨911,491,8,101,1,101,true,false⟩) (by decide +kernel)
  | ⟨12,_⟩ => exact @quick_sound (.marked ⟨912,492,9,101,1,1,true,true⟩) (by decide +kernel)
  | ⟨13,_⟩ => exact @quick_sound (.marked ⟨913,493,10,82,10,82,false,false⟩) (by decide +kernel)
  | ⟨14,_⟩ => exact @quick_sound (.marked ⟨974,554,12,75,0,73,false,false⟩) (by decide +kernel)
  | ⟨15,_⟩ => exact @quick_sound (.marked ⟨975,555,12,75,0,74,false,false⟩) (by decide +kernel)
  | ⟨n+16,h⟩ => omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem good_b60 (j : Fin 16) : good ((b60)[j.val]!) = true := by
  match j with
  | ⟨0,_⟩ => exact @quick_sound (.marked ⟨976,556,7,121,7,121,false,false⟩) (by decide +kernel)
  | ⟨1,_⟩ => exact @quick_sound (.marked ⟨977,557,7,122,0,122,false,false⟩) (by decide +kernel)
  | ⟨2,_⟩ => exact @quick_sound (.marked ⟨978,558,7,122,1,122,false,false⟩) (by decide +kernel)
  | ⟨3,_⟩ => exact @quick_sound (.marked ⟨979,559,8,122,1,1,false,true⟩) (by decide +kernel)
  | ⟨4,_⟩ => exact @quick_sound (.marked ⟨1026,606,7,128,1,128,true,false⟩) (by decide +kernel)
  | ⟨5,_⟩ => exact @quick_sound (.marked ⟨1027,607,8,128,1,1,true,true⟩) (by decide +kernel)
  | ⟨6,_⟩ => exact @quick_sound (.marked ⟨1058,638,10,96,1,96,true,false⟩) (by decide +kernel)
  | ⟨7,_⟩ => exact @quick_sound (.marked ⟨1059,639,11,96,1,1,true,true⟩) (by decide +kernel)
  | ⟨8,_⟩ => exact @quick_sound (.marked ⟨1060,640,12,81,6,81,false,false⟩) (by decide +kernel)
  | ⟨9,_⟩ => exact @quick_sound (.marked ⟨1061,641,12,81,7,81,false,false⟩) (by decide +kernel)
  | ⟨10,_⟩ => exact @quick_sound (.marked ⟨1062,642,12,82,0,77,false,false⟩) (by decide +kernel)
  | ⟨11,_⟩ => exact @quick_sound (.marked ⟨1063,643,12,82,0,78,false,false⟩) (by decide +kernel)
  | ⟨12,_⟩ => exact @quick_sound (.marked ⟨1064,644,12,82,0,79,false,false⟩) (by decide +kernel)
  | ⟨13,_⟩ => exact @quick_sound (.marked ⟨1065,645,10,96,8,96,false,false⟩) (by decide +kernel)
  | ⟨14,_⟩ => exact @quick_sound (.marked ⟨1066,646,10,97,0,95,false,false⟩) (by decide +kernel)
  | ⟨15,_⟩ => exact @quick_sound (.marked ⟨1067,647,10,97,0,96,false,false⟩) (by decide +kernel)
  | ⟨n+16,h⟩ => omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem good_b61 (j : Fin 16) : good ((b61)[j.val]!) = true := by
  match j with
  | ⟨0,_⟩ => exact @quick_sound (.marked ⟨1108,688,8,123,0,123,false,false⟩) (by decide +kernel)
  | ⟨1,_⟩ => exact @quick_sound (.marked ⟨1109,689,8,123,1,123,true,false⟩) (by decide +kernel)
  | ⟨2,_⟩ => exact @quick_sound (.marked ⟨1110,690,9,123,1,1,true,true⟩) (by decide +kernel)
  | ⟨3,_⟩ => exact @quick_sound (.marked ⟨1111,691,7,138,6,138,false,false⟩) (by decide +kernel)
  | ⟨4,_⟩ => exact @quick_sound (.marked ⟨1236,816,8,137,2,137,false,false⟩) (by decide +kernel)
  | ⟨5,_⟩ => exact @quick_sound (.marked ⟨1237,817,9,137,1,2,true,false⟩) (by decide +kernel)
  | ⟨6,_⟩ => exact @quick_sound (.marked ⟨1238,818,10,112,5,112,false,false⟩) (by decide +kernel)
  | ⟨7,_⟩ => exact @quick_sound (.marked ⟨1239,819,10,112,6,112,false,false⟩) (by decide +kernel)
  | ⟨8,_⟩ => exact @quick_sound (.marked ⟨1240,820,7,154,7,154,false,false⟩) (by decide +kernel)
  | ⟨9,_⟩ => exact @quick_sound (.marked ⟨1241,821,7,155,0,155,false,false⟩) (by decide +kernel)
  | ⟨10,_⟩ => exact @quick_sound (.marked ⟨1296,876,8,143,8,143,false,false⟩) (by decide +kernel)
  | ⟨11,_⟩ => exact @quick_sound (.marked ⟨1297,877,8,144,0,144,false,false⟩) (by decide +kernel)
  | ⟨12,_⟩ => exact @quick_sound (.marked ⟨1298,878,8,144,1,144,false,false⟩) (by decide +kernel)
  | ⟨13,_⟩ => exact @quick_sound (.marked ⟨1299,879,8,144,2,144,false,false⟩) (by decide +kernel)
  | ⟨14,_⟩ => exact @quick_sound (.marked ⟨1300,880,8,144,3,144,false,false⟩) (by decide +kernel)
  | ⟨15,_⟩ => exact @quick_sound (.marked ⟨1301,881,8,144,4,144,false,false⟩) (by decide +kernel)
  | ⟨n+16,h⟩ => omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem good_b62 (j : Fin 16) : good ((b62)[j.val]!) = true := by
  match j with
  | ⟨0,_⟩ => exact @quick_sound (.marked ⟨1302,882,8,144,5,144,false,false⟩) (by decide +kernel)
  | ⟨1,_⟩ => exact @quick_sound (.marked ⟨1303,883,7,162,6,162,false,false⟩) (by decide +kernel)
  | ⟨2,_⟩ => exact @quick_sound (.marked ⟨1304,884,7,163,0,162,false,false⟩) (by decide +kernel)
  | ⟨3,_⟩ => exact @quick_sound (.marked ⟨1305,885,7,163,0,163,false,false⟩) (by decide +kernel)
  | ⟨4,_⟩ => exact @quick_sound (.marked ⟨1306,886,7,163,1,163,false,false⟩) (by decide +kernel)
  | ⟨5,_⟩ => exact @quick_sound (.marked ⟨1307,887,7,163,2,163,false,false⟩) (by decide +kernel)
  | ⟨6,_⟩ => exact @quick_sound (.marked ⟨1308,888,7,163,3,163,false,false⟩) (by decide +kernel)
  | ⟨7,_⟩ => exact @quick_sound (.marked ⟨1309,889,7,163,4,163,false,false⟩) (by decide +kernel)
  | ⟨8,_⟩ => exact @quick_sound (.marked ⟨1310,890,7,163,5,163,false,false⟩) (by decide +kernel)
  | ⟨9,_⟩ => exact @quick_sound (.marked ⟨1311,891,7,164,0,162,false,false⟩) (by decide +kernel)
  | ⟨10,_⟩ => exact @quick_sound (.marked ⟨1312,892,7,164,0,163,false,false⟩) (by decide +kernel)
  | ⟨11,_⟩ => exact @quick_sound (.marked ⟨1313,893,7,164,0,164,false,false⟩) (by decide +kernel)
  | ⟨12,_⟩ => exact @quick_sound (.marked ⟨1378,958,7,172,1,172,false,false⟩) (by decide +kernel)
  | ⟨13,_⟩ => exact @quick_sound (.marked ⟨1379,959,7,172,2,172,false,false⟩) (by decide +kernel)
  | ⟨14,_⟩ => exact @quick_sound (.marked ⟨1380,960,7,172,3,172,false,false⟩) (by decide +kernel)
  | ⟨15,_⟩ => exact @quick_sound (.marked ⟨1381,961,7,172,4,172,false,false⟩) (by decide +kernel)
  | ⟨n+16,h⟩ => omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem good_b63 (j : Fin 16) : good ((b63)[j.val]!) = true := by
  match j with
  | ⟨0,_⟩ => exact @quick_sound (.marked ⟨1382,962,7,173,0,170,false,false⟩) (by decide +kernel)
  | ⟨1,_⟩ => exact @quick_sound (.marked ⟨1383,963,7,173,0,171,false,false⟩) (by decide +kernel)
  | ⟨2,_⟩ => exact @quick_sound (.marked ⟨1384,964,7,173,0,172,false,false⟩) (by decide +kernel)
  | ⟨3,_⟩ => exact @quick_sound (.marked ⟨1385,965,7,173,0,173,false,false⟩) (by decide +kernel)
  | ⟨4,_⟩ => exact @quick_sound (.marked ⟨1386,966,7,173,1,173,false,false⟩) (by decide +kernel)
  | ⟨5,_⟩ => exact @quick_sound (.marked ⟨1387,967,8,173,1,1,false,true⟩) (by decide +kernel)
  | ⟨6,_⟩ => exact @quick_sound (.marked ⟨1622,1202,12,125,0,121,false,false⟩) (by decide +kernel)
  | ⟨7,_⟩ => exact @quick_sound (.marked ⟨1623,1203,12,125,0,122,false,false⟩) (by decide +kernel)
  | ⟨8,_⟩ => exact @quick_sound (.marked ⟨1624,1204,12,125,0,123,false,false⟩) (by decide +kernel)
  | ⟨9,_⟩ => exact @quick_sound (.marked ⟨1625,1205,12,125,0,124,false,false⟩) (by decide +kernel)
  | ⟨10,_⟩ => exact @quick_sound (.marked ⟨1626,1206,12,125,0,125,false,false⟩) (by decide +kernel)
  | ⟨11,_⟩ => exact @quick_sound (.marked ⟨1627,1207,10,147,9,147,false,false⟩) (by decide +kernel)
  | ⟨12,_⟩ => exact @quick_sound (.marked ⟨1628,1208,10,148,0,147,false,false⟩) (by decide +kernel)
  | ⟨13,_⟩ => exact @quick_sound (.marked ⟨1629,1209,8,180,8,180,false,false⟩) (by decide +kernel)
  | ⟨14,_⟩ => exact @quick_sound (.marked ⟨1630,1210,8,181,0,181,false,false⟩) (by decide +kernel)
  | ⟨15,_⟩ => exact @quick_sound (.marked ⟨1631,1211,8,181,1,181,false,false⟩) (by decide +kernel)
  | ⟨n+16,h⟩ => omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem good_b64 (j : Fin 16) : good ((b64)[j.val]!) = true := by
  match j with
  | ⟨0,_⟩ => exact @quick_sound (.marked ⟨1632,1212,9,181,1,1,false,true⟩) (by decide +kernel)
  | ⟨1,_⟩ => exact @quick_sound (.marked ⟨1633,1213,10,148,4,148,false,false⟩) (by decide +kernel)
  | ⟨2,_⟩ => exact @quick_sound (.marked ⟨1780,1360,7,222,3,222,false,false⟩) (by decide +kernel)
  | ⟨3,_⟩ => exact @quick_sound (.marked ⟨1781,1361,7,222,4,222,false,false⟩) (by decide +kernel)
  | ⟨4,_⟩ => exact @quick_sound (.marked ⟨1296,666,19,64,15,64,false,false⟩) (by decide +kernel)
  | ⟨5,_⟩ => exact @quick_sound (.marked ⟨1297,667,10,117,9,117,false,false⟩) (by decide +kernel)
  | ⟨6,_⟩ => exact @quick_sound (.marked ⟨1298,668,10,118,0,117,false,false⟩) (by decide +kernel)
  | ⟨7,_⟩ => exact @quick_sound (.marked ⟨1299,669,10,118,0,118,false,false⟩) (by decide +kernel)
  | ⟨8,_⟩ => exact @quick_sound (.marked ⟨1300,670,3,324,3,324,false,false⟩) (by decide +kernel)
  | ⟨9,_⟩ => exact @quick_sound (.marked ⟨1301,671,3,325,0,325,false,false⟩) (by decide +kernel)
  | ⟨10,_⟩ => exact @quick_sound (.marked ⟨1302,672,3,325,1,325,false,false⟩) (by decide +kernel)
  | ⟨11,_⟩ => exact @quick_sound (.marked ⟨1303,673,3,325,2,325,false,false⟩) (by decide +kernel)
  | ⟨12,_⟩ => exact @quick_sound (.marked ⟨1304,674,3,326,0,325,false,false⟩) (by decide +kernel)
  | ⟨13,_⟩ => exact @quick_sound (.marked ⟨1305,675,3,326,0,326,false,false⟩) (by decide +kernel)
  | ⟨14,_⟩ => exact @quick_sound (.marked ⟨1306,676,3,326,1,326,true,false⟩) (by decide +kernel)
  | ⟨15,_⟩ => exact @quick_sound (.marked ⟨1307,677,4,326,1,1,true,true⟩) (by decide +kernel)
  | ⟨n+16,h⟩ => omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem good_b65 (j : Fin 16) : good ((b65)[j.val]!) = true := by
  match j with
  | ⟨0,_⟩ => exact @quick_sound (.marked ⟨1308,678,11,109,0,108,false,false⟩) (by decide +kernel)
  | ⟨1,_⟩ => exact @quick_sound (.marked ⟨1309,679,11,109,0,109,false,false⟩) (by decide +kernel)
  | ⟨2,_⟩ => exact @quick_sound (.marked ⟨1310,680,11,109,1,109,true,false⟩) (by decide +kernel)
  | ⟨3,_⟩ => exact @quick_sound (.marked ⟨1311,681,7,163,6,163,false,false⟩) (by decide +kernel)
  | ⟨4,_⟩ => exact @quick_sound (.marked ⟨1312,682,3,327,3,327,false,false⟩) (by decide +kernel)
  | ⟨5,_⟩ => exact @quick_sound (.marked ⟨1313,683,3,328,0,328,false,false⟩) (by decide +kernel)
  | ⟨6,_⟩ => exact @quick_sound (.marked ⟨1382,752,7,172,5,172,false,false⟩) (by decide +kernel)
  | ⟨7,_⟩ => exact @quick_sound (.marked ⟨1383,753,7,172,6,172,false,false⟩) (by decide +kernel)
  | ⟨8,_⟩ => exact @quick_sound (.marked ⟨1384,754,3,345,3,345,false,false⟩) (by decide +kernel)
  | ⟨9,_⟩ => exact @quick_sound (.marked ⟨1385,755,3,346,0,346,false,false⟩) (by decide +kernel)
  | ⟨10,_⟩ => exact @quick_sound (.marked ⟨1386,756,3,346,1,346,false,false⟩) (by decide +kernel)
  | ⟨11,_⟩ => exact @quick_sound (.marked ⟨1387,757,3,346,2,346,false,false⟩) (by decide +kernel)
  | ⟨12,_⟩ => exact @quick_sound (.marked ⟨1622,992,12,125,0,121,false,false⟩) (by decide +kernel)
  | ⟨13,_⟩ => exact @quick_sound (.marked ⟨1623,993,12,125,0,122,false,false⟩) (by decide +kernel)
  | ⟨14,_⟩ => exact @quick_sound (.marked ⟨1624,994,3,405,3,405,false,false⟩) (by decide +kernel)
  | ⟨15,_⟩ => exact @quick_sound (.marked ⟨1625,995,3,406,0,406,false,false⟩) (by decide +kernel)
  | ⟨n+16,h⟩ => omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem good_b66 (j : Fin 16) : good ((b66)[j.val]!) = true := by
  match j with
  | ⟨0,_⟩ => exact @quick_sound (.marked ⟨1626,996,3,406,1,406,false,false⟩) (by decide +kernel)
  | ⟨1,_⟩ => exact @quick_sound (.marked ⟨1627,997,3,406,2,406,false,false⟩) (by decide +kernel)
  | ⟨2,_⟩ => exact @quick_sound (.marked ⟨1628,998,3,407,0,406,false,false⟩) (by decide +kernel)
  | ⟨3,_⟩ => exact @quick_sound (.marked ⟨1629,999,3,407,0,407,false,false⟩) (by decide +kernel)
  | ⟨4,_⟩ => exact @quick_sound (.marked ⟨1630,1000,3,407,1,407,true,false⟩) (by decide +kernel)
  | ⟨5,_⟩ => exact @quick_sound (.marked ⟨1631,1001,4,407,1,1,true,true⟩) (by decide +kernel)
  | ⟨6,_⟩ => exact @quick_sound (.marked ⟨1632,1002,11,135,11,135,false,false⟩) (by decide +kernel)
  | ⟨7,_⟩ => exact @quick_sound (.marked ⟨1633,1003,11,136,0,136,false,false⟩) (by decide +kernel)
  | ⟨8,_⟩ => exact @quick_sound (.marked ⟨1634,1004,11,136,1,136,false,false⟩) (by decide +kernel)
  | ⟨9,_⟩ => exact @quick_sound (.marked ⟨1635,1005,11,136,2,136,false,false⟩) (by decide +kernel)
  | ⟨10,_⟩ => exact @quick_sound (.marked ⟨1636,1006,3,408,3,408,false,false⟩) (by decide +kernel)
  | ⟨11,_⟩ => exact @quick_sound (.marked ⟨1637,1007,3,409,0,409,false,false⟩) (by decide +kernel)
  | ⟨12,_⟩ => exact @quick_sound (.marked ⟨1638,1008,3,409,1,409,false,false⟩) (by decide +kernel)
  | ⟨13,_⟩ => exact @quick_sound (.marked ⟨1639,1009,3,409,2,409,false,false⟩) (by decide +kernel)
  | ⟨14,_⟩ => exact @quick_sound (.marked ⟨2298,1248,3,574,1,574,false,false⟩) (by decide +kernel)
  | ⟨15,_⟩ => exact @quick_sound (.marked ⟨2299,1249,3,574,2,574,false,false⟩) (by decide +kernel)
  | ⟨n+16,h⟩ => omega

theorem good_block (k : Nat) (hk : k<67) (j : Fin 16) : good ((block k)[j.val]!) = true := by
  by_cases h33 : k<33
  · by_cases h16 : k<16
    · by_cases h8 : k<8
      · by_cases h4 : k<4
        · by_cases h2 : k<2
          · by_cases h1 : k<1
            · have eq : k=0 := by omega
              subst k
              exact good_b0 j
            · have eq : k=1 := by omega
              subst k
              exact good_b1 j
          · by_cases h3 : k<3
            · have eq : k=2 := by omega
              subst k
              exact good_b2 j
            · have eq : k=3 := by omega
              subst k
              exact good_b3 j
        · by_cases h6 : k<6
          · by_cases h5 : k<5
            · have eq : k=4 := by omega
              subst k
              exact good_b4 j
            · have eq : k=5 := by omega
              subst k
              exact good_b5 j
          · by_cases h7 : k<7
            · have eq : k=6 := by omega
              subst k
              exact good_b6 j
            · have eq : k=7 := by omega
              subst k
              exact good_b7 j
      · by_cases h12 : k<12
        · by_cases h10 : k<10
          · by_cases h9 : k<9
            · have eq : k=8 := by omega
              subst k
              exact good_b8 j
            · have eq : k=9 := by omega
              subst k
              exact good_b9 j
          · by_cases h11 : k<11
            · have eq : k=10 := by omega
              subst k
              exact good_b10 j
            · have eq : k=11 := by omega
              subst k
              exact good_b11 j
        · by_cases h14 : k<14
          · by_cases h13 : k<13
            · have eq : k=12 := by omega
              subst k
              exact good_b12 j
            · have eq : k=13 := by omega
              subst k
              exact good_b13 j
          · by_cases h15 : k<15
            · have eq : k=14 := by omega
              subst k
              exact good_b14 j
            · have eq : k=15 := by omega
              subst k
              exact good_b15 j
    · by_cases h24 : k<24
      · by_cases h20 : k<20
        · by_cases h18 : k<18
          · by_cases h17 : k<17
            · have eq : k=16 := by omega
              subst k
              exact good_b16 j
            · have eq : k=17 := by omega
              subst k
              exact good_b17 j
          · by_cases h19 : k<19
            · have eq : k=18 := by omega
              subst k
              exact good_b18 j
            · have eq : k=19 := by omega
              subst k
              exact good_b19 j
        · by_cases h22 : k<22
          · by_cases h21 : k<21
            · have eq : k=20 := by omega
              subst k
              exact good_b20 j
            · have eq : k=21 := by omega
              subst k
              exact good_b21 j
          · by_cases h23 : k<23
            · have eq : k=22 := by omega
              subst k
              exact good_b22 j
            · have eq : k=23 := by omega
              subst k
              exact good_b23 j
      · by_cases h28 : k<28
        · by_cases h26 : k<26
          · by_cases h25 : k<25
            · have eq : k=24 := by omega
              subst k
              exact good_b24 j
            · have eq : k=25 := by omega
              subst k
              exact good_b25 j
          · by_cases h27 : k<27
            · have eq : k=26 := by omega
              subst k
              exact good_b26 j
            · have eq : k=27 := by omega
              subst k
              exact good_b27 j
        · by_cases h30 : k<30
          · by_cases h29 : k<29
            · have eq : k=28 := by omega
              subst k
              exact good_b28 j
            · have eq : k=29 := by omega
              subst k
              exact good_b29 j
          · by_cases h31 : k<31
            · have eq : k=30 := by omega
              subst k
              exact good_b30 j
            · by_cases h32 : k<32
              · have eq : k=31 := by omega
                subst k
                exact good_b31 j
              · have eq : k=32 := by omega
                subst k
                exact good_b32 j
  · by_cases h50 : k<50
    · by_cases h41 : k<41
      · by_cases h37 : k<37
        · by_cases h35 : k<35
          · by_cases h34 : k<34
            · have eq : k=33 := by omega
              subst k
              exact good_b33 j
            · have eq : k=34 := by omega
              subst k
              exact good_b34 j
          · by_cases h36 : k<36
            · have eq : k=35 := by omega
              subst k
              exact good_b35 j
            · have eq : k=36 := by omega
              subst k
              exact good_b36 j
        · by_cases h39 : k<39
          · by_cases h38 : k<38
            · have eq : k=37 := by omega
              subst k
              exact good_b37 j
            · have eq : k=38 := by omega
              subst k
              exact good_b38 j
          · by_cases h40 : k<40
            · have eq : k=39 := by omega
              subst k
              exact good_b39 j
            · have eq : k=40 := by omega
              subst k
              exact good_b40 j
      · by_cases h45 : k<45
        · by_cases h43 : k<43
          · by_cases h42 : k<42
            · have eq : k=41 := by omega
              subst k
              exact good_b41 j
            · have eq : k=42 := by omega
              subst k
              exact good_b42 j
          · by_cases h44 : k<44
            · have eq : k=43 := by omega
              subst k
              exact good_b43 j
            · have eq : k=44 := by omega
              subst k
              exact good_b44 j
        · by_cases h47 : k<47
          · by_cases h46 : k<46
            · have eq : k=45 := by omega
              subst k
              exact good_b45 j
            · have eq : k=46 := by omega
              subst k
              exact good_b46 j
          · by_cases h48 : k<48
            · have eq : k=47 := by omega
              subst k
              exact good_b47 j
            · by_cases h49 : k<49
              · have eq : k=48 := by omega
                subst k
                exact good_b48 j
              · have eq : k=49 := by omega
                subst k
                exact good_b49 j
    · by_cases h58 : k<58
      · by_cases h54 : k<54
        · by_cases h52 : k<52
          · by_cases h51 : k<51
            · have eq : k=50 := by omega
              subst k
              exact good_b50 j
            · have eq : k=51 := by omega
              subst k
              exact good_b51 j
          · by_cases h53 : k<53
            · have eq : k=52 := by omega
              subst k
              exact good_b52 j
            · have eq : k=53 := by omega
              subst k
              exact good_b53 j
        · by_cases h56 : k<56
          · by_cases h55 : k<55
            · have eq : k=54 := by omega
              subst k
              exact good_b54 j
            · have eq : k=55 := by omega
              subst k
              exact good_b55 j
          · by_cases h57 : k<57
            · have eq : k=56 := by omega
              subst k
              exact good_b56 j
            · have eq : k=57 := by omega
              subst k
              exact good_b57 j
      · by_cases h62 : k<62
        · by_cases h60 : k<60
          · by_cases h59 : k<59
            · have eq : k=58 := by omega
              subst k
              exact good_b58 j
            · have eq : k=59 := by omega
              subst k
              exact good_b59 j
          · by_cases h61 : k<61
            · have eq : k=60 := by omega
              subst k
              exact good_b60 j
            · have eq : k=61 := by omega
              subst k
              exact good_b61 j
        · by_cases h64 : k<64
          · by_cases h63 : k<63
            · have eq : k=62 := by omega
              subst k
              exact good_b62 j
            · have eq : k=63 := by omega
              subst k
              exact good_b63 j
          · by_cases h65 : k<65
            · have eq : k=64 := by omega
              subst k
              exact good_b64 j
            · by_cases h66 : k<66
              · have eq : k=65 := by omega
                subst k
                exact good_b65 j
              · have eq : k=66 := by omega
                subst k
                exact good_b66 j

theorem good_entry (i : Nat) (hi : i<1072) : good (entryAt i) = true :=
  good_block (i/16) (by omega) ⟨i%16, Nat.mod_lt _ (by decide)⟩

end EricksonInterior.Residual

namespace EricksonInterior
open OMA.EricksonBoundary

theorem indexed_elim {Parent P : Nat → Nat → Prop}
    (rejectMarked : ∀ w : MarkedCase, markedEntry w = true → ¬ Parent w.c w.m)
    (rejectHom : ∀ w : HomogeneousCase, Residual.good (.hom w) = true → ¬ P w.c w.m)
    {g c m : Nat} (sum : c=m+g) (ok : IndexedWitness g c)
    (parent : Parent c m) : ¬P c m := by
  obtain ⟨i,hi,hc,hm⟩ := ok
  have eqm : Residual.avoided (Residual.entryAt i)=m := by omega
  have good := Residual.good_entry i hi
  cases e : Residual.entryAt i with
  | marked w =>
    rw [e] at hc eqm good
    change w.c=c at hc
    change w.m=m at eqm
    exact (rejectMarked w good (by simpa only [hc,eqm] using parent)).elim
  | hom w =>
    rw [e] at hc eqm good
    change w.c=c at hc
    change w.m=m at eqm
    simpa only [hc,eqm] using rejectHom w good

end EricksonInterior

namespace EricksonInterior
open OMA.EricksonBoundary
open OMA.S_opg_exact_colorings_of_graphs
open Erickson.Homogeneous

private def residualMode : Nat → Mode
  | 0 => .off
  | 1 => .shared
  | _ + 2 => .unique

private theorem count_residualMode (k n : Nat) :
    (residualMode k).count n = pickMode k n := by
  cases k with
  | zero => rfl
  | succ k =>
    cases k with
    | zero =>
      change (if 0<n then 1 else 0) = min 1 n
      cases n <;> rfl
    | succ k => simp [residualMode, Mode.count, pickMode]

private def residualModes (w : HomogeneousCase) : Modes :=
  ⟨residualMode w.innerA,residualMode w.tailA,residualMode w.innerB,
    residualMode w.tailB,residualMode w.between⟩

private theorem residual_mass (w : HomogeneousCase) (a b : Nat) :
    (residualModes w).mass a b = homogeneousColors w a b := by
  simp only [residualModes, Modes.mass, Nat.choose_two_right, count_residualMode,
    homogeneousColors]
  omega

private theorem homogeneous_residual (w : HomogeneousCase)
    (h : Residual.good (.hom w) = true) : ¬P w.c w.m := by
  change (decide (w.a+w.b≤2*w.c) && homogeneousEntry w) = true at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨n,cert⟩ := h
  unfold homogeneousEntry at cert
  simp only [Bool.and_eq_true] at cert
  obtain ⟨whole,outside⟩ := cert
  apply homogeneous (residualModes w) (of_decide_eq_true n)
  · rw [residual_mass]
    exact of_decide_eq_true whole
  · intro i j
    rw [residual_mass]
    have at_i := List.all_eq_true.mp outside i.val (List.mem_range.mpr i.isLt)
    exact of_decide_eq_true (List.all_eq_true.mp at_i j.val (List.mem_range.mpr j.isLt))

theorem residual_refutes_of_indexed {g c m : Nat} (sum : c=m+g)
    (ok : IndexedWitness g c) (parent : ParentConstraint c m) : ¬P c m :=
  indexed_elim marked_parent_impossible homogeneous_residual sum ok parent

end EricksonInterior

namespace OMA.EricksonBoundary

private theorem exceptional_gap {g p N : Nat} (least : LeastMissing g p)
    (positive : 0 < g) (even : 2 ∣ g) (below : g < 4*p^2*(N+1))
    (cases : (p=3 ∧ N=2) ∨ (p=5 ∧ N=6) ∨ (p=7 ∧ N=12) ∨ (p=11 ∧ N=18) ∨ (p=13 ∧ N=24) ∨ (p=17 ∧ N=30) ∨ (p=19 ∧ N=150) ∨ (p=23 ∧ N=1050)) :
    ∃ s ∈ EricksonInterior.rows, g ∈ EricksonInterior.gaps s := by
  have miss := least.2.2.1
  have prior := least.2.2.2
  have stride5 (hp : 3 < p) : 3 ∣ g := by
    have curr := prior 3 hp (by decide) (by decide)
    exact curr
  have stride7 (hp : 5 < p) : 15 ∣ g := by
    have curr := prior 5 hp (by decide) (by decide)
    exact (show Nat.Coprime 3 5 by decide).mul_dvd_of_dvd_of_dvd (stride5 (by omega)) curr
  have stride11 (hp : 7 < p) : 105 ∣ g := by
    have curr := prior 7 hp (by decide) (by decide)
    exact (show Nat.Coprime 15 7 by decide).mul_dvd_of_dvd_of_dvd (stride7 (by omega)) curr
  have stride13 (hp : 11 < p) : 1155 ∣ g := by
    have curr := prior 11 hp (by decide) (by decide)
    exact (show Nat.Coprime 105 11 by decide).mul_dvd_of_dvd_of_dvd (stride11 (by omega)) curr
  have stride17 (hp : 13 < p) : 15015 ∣ g := by
    have curr := prior 13 hp (by decide) (by decide)
    exact (show Nat.Coprime 1155 13 by decide).mul_dvd_of_dvd_of_dvd (stride13 (by omega)) curr
  have stride19 (hp : 17 < p) : 255255 ∣ g := by
    have curr := prior 17 hp (by decide) (by decide)
    exact (show Nat.Coprime 15015 17 by decide).mul_dvd_of_dvd_of_dvd (stride17 (by omega)) curr
  have stride23 (hp : 19 < p) : 4849845 ∣ g := by
    have curr := prior 19 hp (by decide) (by decide)
    exact (show Nat.Coprime 255255 19 by decide).mul_dvd_of_dvd_of_dvd (stride19 (by omega)) curr
  rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · refine ⟨⟨3,1,108⟩,by decide,?_⟩
    exact EricksonInterior.mem_gaps (by decide) below (one_dvd g) positive even miss
  · refine ⟨⟨5,3,700⟩,by decide,?_⟩
    exact EricksonInterior.mem_gaps (by decide) below (stride5 (by decide)) positive even miss
  · refine ⟨⟨7,15,2548⟩,by decide,?_⟩
    exact EricksonInterior.mem_gaps (by decide) below (stride7 (by decide)) positive even miss
  · refine ⟨⟨11,105,9196⟩,by decide,?_⟩
    exact EricksonInterior.mem_gaps (by decide) below (stride11 (by decide)) positive even miss
  · refine ⟨⟨13,1155,16900⟩,by decide,?_⟩
    exact EricksonInterior.mem_gaps (by decide) below (stride13 (by decide)) positive even miss
  · refine ⟨⟨17,15015,35836⟩,by decide,?_⟩
    exact EricksonInterior.mem_gaps (by decide) below (stride17 (by decide)) positive even miss
  · refine ⟨⟨19,255255,218044⟩,by decide,?_⟩
    exact EricksonInterior.mem_gaps (by decide) below (stride19 (by decide)) positive even miss
  · refine ⟨⟨23,4849845,2223916⟩,by decide,?_⟩
    exact EricksonInterior.mem_gaps (by decide) below (stride23 (by decide)) positive even miss

theorem interior_pairs : OMA.R_opg_exact_colorings_of_graphs_R2_H1_R1.H2 := by
  intro c m hc _hm below interior even square fits parent
  let g := c-m
  have hg : 0 < g := by dsimp [g]; omega
  have cg : c = m+g := by dsimp [g]; omega
  have twice : 2*g ≤ c := by dsimp [g]; omega
  have near : c ≤ 2*m := by omega
  have gm : g ≤ m := by dsimp [g]; omega
  obtain ⟨p,least⟩ := exists_least_missing g hg
  by_cases large_prime : 29 ≤ p
  · obtain ⟨N,cfg,threshold⟩ := large_configuration hg least large_prime
    exact triangle_refutes (triangle_of_sieve least cfg threshold cg twice near gm)
  obtain ⟨N,cfg,cases⟩ := small_configuration least (by omega)
  by_cases threshold : 4*p^2*(N+1) ≤ g
  · exact triangle_refutes (triangle_of_sieve least cfg threshold cg twice near gm)
  obtain ⟨s,hs,gapMember⟩ := exceptional_gap least hg even (by omega) cases
  obtain ⟨lo,hi⟩ := EricksonInterior.registered_color_range (s:=s) (g:=g)
    rfl below hc interior square fits
  rcases EricksonInterior.finite_choice hs gapMember lo hi cg with triangle | residual
  · exact triangle_refutes triangle
  · exact EricksonInterior.residual_refutes_of_indexed cg residual parent

end OMA.EricksonBoundary

theorem opg_exact_colorings_of_graphs_R2_H1_case2Proof : OMA.R_opg_exact_colorings_of_graphs_R2_H1_R1.H2 :=
  OMA.EricksonBoundary.interior_pairs

end OMACombCase2

theorem OMA.solution : OMA.R_opg_exact_colorings_of_graphs_R2.H1 :=
  OMA.R_opg_exact_colorings_of_graphs_R2_H1_R1.main OMACombCase1.opg_exact_colorings_of_graphs_R2_H1_case1Proof OMACombCase2.opg_exact_colorings_of_graphs_R2_H1_case2Proof
