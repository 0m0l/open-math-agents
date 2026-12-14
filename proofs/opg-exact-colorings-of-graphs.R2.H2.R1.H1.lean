import OMAReductions.R_opg_exact_colorings_of_graphs_R2_H2_R1
import Mathlib

section CanonicalTransfer

/-! The marked-graph transport below is reproduced from the canonical near-range
reduction by @i-qedaudit, using @Air-crypto’s finite equivalence. -/

open scoped Sym2
open Finset
open OMA.S_opg_exact_colorings_of_graphs
open OMA.R_opg_exact_colorings_of_graphs_R2
namespace EricksonUpper.CanonicalTransfer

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

/-- The extra colors on one side can be private to selected vertices, or a single
color shared by every vertex. Counts for the private case are hypergeometric bounds. -/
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

end EricksonUpper.CanonicalTransfer
end CanonicalTransfer

/-!
# The next strip in Erickson's exact-edge-coloring problem

For 10 < c, 3 ≤ m and 2m < c ≤ 5m/2, this research theorem gives a
c-coloring of the countable complete graph in which every infinite vertex
set sees a number of colors different from m.

The marked bipartite necessity is due to @i-qedaudit. The two-class
homogeneous construction follows @ordinarybob, who checked c ≤ 512.
The triangular marker and prime sieve are reused from @tharunekam's
boundary proof, motivated by Ranđelović's rainbow bipartition.
The small-gap computation uses triangle intervals, 923 marked rectangles,
179 two-class colorings and five three-class colorings. The result is
independent of either of the two registered near-range cases.
-/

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

/-- Four disjoint prime residue tests permit a five-point pigeonhole sieve. -/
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

/-- Extract the common modulus by dividing g by four distinct prime factors.
All other prime factors of g survive this division. -/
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

/-- No collection of k singleton obstructions covers k+1 possible indices. -/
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

/-- Invert an affine map on the finite residue set, using the surjectivity of a coprime multiplier. -/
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

/-- Distinct indices below q give distinct residues modulo the auxiliary prime. -/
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


/-- Pick a short arithmetic progression representative. Primes already
dividing M are controlled by the shared base congruence. -/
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

/-- A small prime that divides the common modulus cannot exclude a marker
when the common congruence has been shifted by two. -/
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

/-- Once every prime below the side size and the side-size prime itself
have been excluded, a count of i selected small-side vertices cannot work. -/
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

/-- Divide an arbitrary positive gap by four large prime factors and build
the common modulus for a sieve with exactly five candidates. -/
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

/-- Exactly the arithmetic input of the finite-to-infinite triangle transfer. -/
def TriangleGoal (c m : Nat) : Prop :=
  ∃ p L e d : Nat, 0 < p ∧ L%2=1 ∧ d ≤ L ∧ c=p*(3*L+e)+d+1 ∧
    3*L+e+d+1 < m ∧ p*(L+e)+d+1 < m ∧ ∀ i, 2 ≤ i → i ≤ p → ¬i ∣ m-1-d

end OMA.EricksonBoundary

namespace Erickson.TriangleDirections

private theorem fin_ext {L : Nat} {x y : Fin L} (hv : x.val=y.val) : x=y := by
  cases x; cases y; cases hv; rfl

/-- Subtract one residue using its representative between zero and L−1. -/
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

/-- Three cyclic layers and e isolated vertices. -/
abbrev Side (L e : Nat) := Sum (Sum (Fin L) (Sum (Fin L) (Fin L))) (Fin e)

/-- In direction h the three vertices with the same cyclic label form a triangle. -/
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

/-- Distinct vertices share a triangle in at most one direction. -/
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

/-- A nonbackground edge in the cyclic layers has its unique direction as its color. -/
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

/-- The L+e labels force two selected vertices to reveal each marker. -/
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

/-- The palette consists of the background, every selected cross edge, and exactly the
marker colors on the selected right-hand vertices. -/
theorem pal_eq {p L e d : ℕ} (hd : d ≤ L) (U : Finset (Vertex p L e)) :
    pal hd U=(((leftPart U ×ˢ rightPart U).disjSum (markersSeen hd (rightPart U))).insertNone) := by
  classical
  let S := leftPart U
  let T := rightPart U
  let G := ((S ×ˢ T).disjSum (markersSeen hd T)).insertNone
  have left_mem (k : Shade p L e d) : k∈pal hd U ↔
      k=none ∨ ∃ x∈U, ∃ y∈U, x≠y ∧ edge hd x y=k :=
    EricksonUpper.CanonicalTransfer.pal_mem (edge hd) (edge hd none none) k U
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

/-- This finite exact coloring avoids m under an entirely arithmetic exclusion test. -/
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
open EricksonUpper.CanonicalTransfer

/-- Transfer the finite triangle construction to an exact coloring of the countable complete graph. -/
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

/-- A class can give no new color, one shared color, or one color per token. -/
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
open EricksonUpper.CanonicalTransfer

/-- Apply the public marked-graph transfer theorem to an actual five-slot
two-class palette. Colors are restricted to the palette of the full graph. -/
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

theorem triangle_refutes {c m : Nat} (goal : TriangleGoal c m) :
    ¬ OMA.S_opg_exact_colorings_of_graphs.P c m := by
  obtain ⟨p,L,e,d,hp,odd,hd,hc,left,right,reject⟩ := goal
  exact Erickson.TriangleDirections.avoid_by_triangles hp odd hd hc left right reject

theorem small_configuration {g p : Nat} (least : LeastMissing g p)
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

/-! This extends the W253 formalization of @ordinarybob's homogeneous-class palette construction to three anchor classes. -/
namespace Erickson.Homogeneous.Three

open Finset

structure Modes3 where
  edgeA : Mode
  tailA : Mode
  edgeB : Mode
  tailB : Mode
  edgeC : Mode
  tailC : Mode
  crossAB : Mode
  crossAC : Mode
  crossBC : Mode

abbrev V3 (A B C : Type*) := Option (A ⊕ (B ⊕ C))

abbrev Raw3 (A B C : Type*) :=
  (Finset A) ⊕ ((A) ⊕ ((Finset B) ⊕ ((B) ⊕ ((Finset C) ⊕ ((C) ⊕ ((A × B) ⊕ ((A × C) ⊕ ((B × C)))))))))

abbrev Painted3 (A B C : Type*) :=
  (Option (Finset A)) ⊕ ((Option (A)) ⊕ ((Option (Finset B)) ⊕ ((Option (B)) ⊕ ((Option (Finset C)) ⊕ ((Option (C)) ⊕ ((Option (A × B)) ⊕ ((Option (A × C)) ⊕ ((Option (B × C))))))))))

def raw3 {A B C : Type*} [DecidableEq A] [DecidableEq B] [DecidableEq C] (S : Finset A) (T : Finset B) (R : Finset C) : Finset (Raw3 A B C) :=
  (S.powersetCard 2).disjSum ((S).disjSum ((T.powersetCard 2).disjSum ((T).disjSum ((R.powersetCard 2).disjSum ((R).disjSum ((S ×ˢ T).disjSum ((S ×ˢ R).disjSum ((T ×ˢ R)))))))))

def palette3 {A B C : Type*} [DecidableEq A] [DecidableEq B] [DecidableEq C] (g : Modes3) (S : Finset A) (T : Finset B) (R : Finset C) : Finset (Option (Painted3 A B C)) :=
  ((g.edgeA.support (S.powersetCard 2)).disjSum ((g.tailA.support (S)).disjSum ((g.edgeB.support (T.powersetCard 2)).disjSum ((g.tailB.support (T)).disjSum ((g.edgeC.support (R.powersetCard 2)).disjSum ((g.tailC.support (R)).disjSum ((g.crossAB.support (S ×ˢ T)).disjSum ((g.crossAC.support (S ×ˢ R)).disjSum ((g.crossBC.support (T ×ˢ R))))))))))).insertNone

def Modes3.mass (g : Modes3) (a b d : Nat) :=
  (g.edgeA.count (a.choose 2) + (g.tailA.count (a) + (g.edgeB.count (b.choose 2) + (g.tailB.count (b) + (g.edgeC.count (d.choose 2) + (g.tailC.count (d) + (g.crossAB.count (a*b) + (g.crossAC.count (a*d) + (g.crossBC.count (b*d)))))))))) + 1

theorem palette3_card {A B C : Type*} [DecidableEq A] [DecidableEq B] [DecidableEq C] (g : Modes3) (S : Finset A) (T : Finset B) (R : Finset C) :
    (palette3 g S T R).card = g.mass S.card T.card R.card := by
  simp only [palette3,Modes3.mass,Finset.card_insertNone,Finset.card_disjSum,Mode.card_support,Finset.card_powersetCard,Finset.card_product]

def left3 {A B C : Type*} [Fintype A] [DecidableEq A] [DecidableEq B] [DecidableEq C] (U : Finset (V3 A B C)) : Finset A :=
  univ.filter fun i => some (.inl (i)) ∈ U

def middle3 {A B C : Type*} [Fintype B] [DecidableEq A] [DecidableEq B] [DecidableEq C] (U : Finset (V3 A B C)) : Finset B :=
  univ.filter fun i => some (.inr (.inl (i))) ∈ U

def right3 {A B C : Type*} [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C] (U : Finset (V3 A B C)) : Finset C :=
  univ.filter fun i => some (.inr (.inr (i))) ∈ U

def pattern3 {A B C : Type*} [DecidableEq A] [DecidableEq B] [DecidableEq C]  : V3 A B C → V3 A B C → Option (Raw3 A B C)
  | none,none => none
  | some (.inl (i)),some (.inl (j)) => some (.inl ({i,j}))
  | none,some (.inl (i)) | some (.inl (i)),none => some (.inr (.inl (i)))
  | some (.inr (.inl (i))),some (.inr (.inl (j))) => some (.inr (.inr (.inl ({i,j}))))
  | none,some (.inr (.inl (i))) | some (.inr (.inl (i))),none => some (.inr (.inr (.inr (.inl (i)))))
  | some (.inr (.inr (i))),some (.inr (.inr (j))) => some (.inr (.inr (.inr (.inr (.inl ({i,j}))))))
  | none,some (.inr (.inr (i))) | some (.inr (.inr (i))),none => some (.inr (.inr (.inr (.inr (.inr (.inl (i)))))))
  | some (.inl (i)),some (.inr (.inl (j))) | some (.inr (.inl (j))),some (.inl (i)) => some (.inr (.inr (.inr (.inr (.inr (.inr (.inl ((i,j)))))))))
  | some (.inl (i)),some (.inr (.inr (j))) | some (.inr (.inr (j))),some (.inl (i)) => some (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ((i,j))))))))))
  | some (.inr (.inl (i))),some (.inr (.inr (j))) | some (.inr (.inr (j))),some (.inr (.inl (i))) => some (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ((i,j))))))))))

theorem pattern3_symm {A B C : Type*} [DecidableEq A] [DecidableEq B] [DecidableEq C] (u v : V3 A B C) : pattern3 u v = pattern3 v u := by
  rcases u with _ | (i | (j | k)) <;> rcases v with _ | (a | (b | d)) <;> simp [pattern3,Finset.pair_comm]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem raw3_realized {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C] (U : Finset (V3 A B C)) (hu : none ∈ U) (w : Raw3 A B C) :
    w ∈ raw3 (left3 U) (middle3 U) (right3 U) ↔ ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧ pattern3 x y = some w := by
  constructor
  · intro h
    rcases w with q | (i | (q | (i | (q | (i | (⟨i,j⟩ | (⟨i,j⟩ | (⟨i,j⟩))))))))
    · have hq : q ∈ (left3 U).powersetCard 2 := by simpa [raw3] using h
      obtain ⟨i,hi,j,hj,ne,e⟩ := pair_tokens.mp hq
      exact ⟨some (.inl (i)),by simpa [left3] using hi,some (.inl (j)),by simpa [left3] using hj,
        by simpa using ne,congrArg (fun z => some (Sum.inl (z))) e⟩
    · exact ⟨none,hu,some (.inl (i)),by simpa [raw3,left3] using h,by simp,rfl⟩
    · have hq : q ∈ (middle3 U).powersetCard 2 := by simpa [raw3] using h
      obtain ⟨i,hi,j,hj,ne,e⟩ := pair_tokens.mp hq
      exact ⟨some (.inr (.inl (i))),by simpa [middle3] using hi,some (.inr (.inl (j))),by simpa [middle3] using hj,
        by simpa using ne,congrArg (fun z => some (Sum.inr (Sum.inr (Sum.inl (z))))) e⟩
    · exact ⟨none,hu,some (.inr (.inl (i))),by simpa [raw3,middle3] using h,by simp,rfl⟩
    · have hq : q ∈ (right3 U).powersetCard 2 := by simpa [raw3] using h
      obtain ⟨i,hi,j,hj,ne,e⟩ := pair_tokens.mp hq
      exact ⟨some (.inr (.inr (i))),by simpa [right3] using hi,some (.inr (.inr (j))),by simpa [right3] using hj,
        by simpa using ne,congrArg (fun z => some (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (z))))))) e⟩
    · exact ⟨none,hu,some (.inr (.inr (i))),by simpa [raw3,right3] using h,by simp,rfl⟩
    · have mem : some (.inl (i)) ∈ U ∧ some (.inr (.inl (j))) ∈ U := by
        simpa [raw3,left3,middle3] using h
      exact ⟨_,mem.1,_,mem.2,by simp,rfl⟩
    · have mem : some (.inl (i)) ∈ U ∧ some (.inr (.inr (j))) ∈ U := by
        simpa [raw3,left3,right3] using h
      exact ⟨_,mem.1,_,mem.2,by simp,rfl⟩
    · have mem : some (.inr (.inl (i))) ∈ U ∧ some (.inr (.inr (j))) ∈ U := by
        simpa [raw3,middle3,right3] using h
      exact ⟨_,mem.1,_,mem.2,by simp,rfl⟩
  · rintro ⟨x,hx,y,hy,hn,he⟩
    rcases x with _ | (i | (j | k)) <;> rcases y with _ | (a | (b | d))
    · exact (hn rfl).elim
    · simp only [pattern3,Option.some.injEq] at he
      subst w
      simpa [raw3,left3] using hy
    · simp only [pattern3,Option.some.injEq] at he
      subst w
      simpa [raw3,middle3] using hy
    · simp only [pattern3,Option.some.injEq] at he
      subst w
      simpa [raw3,right3] using hy
    · simp only [pattern3,Option.some.injEq] at he
      subst w
      simpa [raw3,left3] using hx
    · simp only [pattern3,Option.some.injEq] at he
      subst w
      simp only [raw3,inl_mem_disjSum,pair_tokens]
      exact ⟨_,by simpa [left3] using hx,_,by simpa [left3] using hy,by simpa using hn,rfl⟩
    · simp only [pattern3,Option.some.injEq] at he
      subst w
      simp [raw3,left3,middle3,hx,hy]
    · simp only [pattern3,Option.some.injEq] at he
      subst w
      simp [raw3,left3,right3,hx,hy]
    · simp only [pattern3,Option.some.injEq] at he
      subst w
      simpa [raw3,middle3] using hx
    · simp only [pattern3,Option.some.injEq] at he
      subst w
      simp [raw3,middle3,left3,hx,hy]
    · simp only [pattern3,Option.some.injEq] at he
      subst w
      simp only [raw3,inr_mem_disjSum,inl_mem_disjSum,pair_tokens]
      exact ⟨_,by simpa [middle3] using hx,_,by simpa [middle3] using hy,by simpa using hn,rfl⟩
    · simp only [pattern3,Option.some.injEq] at he
      subst w
      simp [raw3,middle3,right3,hx,hy]
    · simp only [pattern3,Option.some.injEq] at he
      subst w
      simpa [raw3,right3] using hx
    · simp only [pattern3,Option.some.injEq] at he
      subst w
      simp [raw3,right3,left3,hx,hy]
    · simp only [pattern3,Option.some.injEq] at he
      subst w
      simp [raw3,right3,middle3,hx,hy]
    · simp only [pattern3,Option.some.injEq] at he
      subst w
      simp only [raw3,inr_mem_disjSum,inl_mem_disjSum,pair_tokens]
      exact ⟨_,by simpa [right3] using hx,_,by simpa [right3] using hy,by simpa using hn,rfl⟩

def render3 {A B C : Type*} (g : Modes3) : Raw3 A B C → Option (Painted3 A B C)
  | .inl (x) => (g.edgeA.paint x).map (fun z => .inl (z))
  | .inr (.inl (x)) => (g.tailA.paint x).map (fun z => .inr (.inl (z)))
  | .inr (.inr (.inl (x))) => (g.edgeB.paint x).map (fun z => .inr (.inr (.inl (z))))
  | .inr (.inr (.inr (.inl (x)))) => (g.tailB.paint x).map (fun z => .inr (.inr (.inr (.inl (z)))))
  | .inr (.inr (.inr (.inr (.inl (x))))) => (g.edgeC.paint x).map (fun z => .inr (.inr (.inr (.inr (.inl (z))))))
  | .inr (.inr (.inr (.inr (.inr (.inl (x)))))) => (g.tailC.paint x).map (fun z => .inr (.inr (.inr (.inr (.inr (.inl (z)))))))
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl (x))))))) => (g.crossAB.paint x).map (fun z => .inr (.inr (.inr (.inr (.inr (.inr (.inl (z))))))))
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (x)))))))) => (g.crossAC.paint x).map (fun z => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (z)))))))))
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (x)))))))) => (g.crossBC.paint x).map (fun z => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (z)))))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem rendered3_mem {A B C : Type*} [DecidableEq A] [DecidableEq B] [DecidableEq C] (g : Modes3) (S : Finset A) (T : Finset B) (R : Finset C) (q : Painted3 A B C) :
    some q ∈ palette3 g S T R ↔ ∃ w ∈ raw3 S T R, render3 g w = some q := by
  constructor
  · intro h
    rcases q with z | (z | (z | (z | (z | (z | (z | (z | (z))))))))
    · simp only [palette3,some_mem_insertNone,inl_mem_disjSum,Mode.mem_support] at h
      obtain ⟨x,hx,he⟩ := h
      exact ⟨.inl (x),by simpa [raw3] using hx,by simp [render3,he]⟩
    · simp only [palette3,some_mem_insertNone,inr_mem_disjSum,inl_mem_disjSum,Mode.mem_support] at h
      obtain ⟨x,hx,he⟩ := h
      exact ⟨.inr (.inl (x)),by simpa [raw3] using hx,by simp [render3,he]⟩
    · simp only [palette3,some_mem_insertNone,inr_mem_disjSum,inl_mem_disjSum,Mode.mem_support] at h
      obtain ⟨x,hx,he⟩ := h
      exact ⟨.inr (.inr (.inl (x))),by simpa [raw3] using hx,by simp [render3,he]⟩
    · simp only [palette3,some_mem_insertNone,inr_mem_disjSum,inl_mem_disjSum,Mode.mem_support] at h
      obtain ⟨x,hx,he⟩ := h
      exact ⟨.inr (.inr (.inr (.inl (x)))),by simpa [raw3] using hx,by simp [render3,he]⟩
    · simp only [palette3,some_mem_insertNone,inr_mem_disjSum,inl_mem_disjSum,Mode.mem_support] at h
      obtain ⟨x,hx,he⟩ := h
      exact ⟨.inr (.inr (.inr (.inr (.inl (x))))),by simpa [raw3] using hx,by simp [render3,he]⟩
    · simp only [palette3,some_mem_insertNone,inr_mem_disjSum,inl_mem_disjSum,Mode.mem_support] at h
      obtain ⟨x,hx,he⟩ := h
      exact ⟨.inr (.inr (.inr (.inr (.inr (.inl (x)))))),by simpa [raw3] using hx,by simp [render3,he]⟩
    · simp only [palette3,some_mem_insertNone,inr_mem_disjSum,inl_mem_disjSum,Mode.mem_support] at h
      obtain ⟨x,hx,he⟩ := h
      exact ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inl (x))))))),by simpa [raw3] using hx,by simp [render3,he]⟩
    · simp only [palette3,some_mem_insertNone,inr_mem_disjSum,inl_mem_disjSum,Mode.mem_support] at h
      obtain ⟨x,hx,he⟩ := h
      exact ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (x)))))))),by simpa [raw3] using hx,by simp [render3,he]⟩
    · simp only [palette3,some_mem_insertNone,inr_mem_disjSum,Mode.mem_support] at h
      obtain ⟨x,hx,he⟩ := h
      exact ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (x)))))))),by simpa [raw3] using hx,by simp [render3,he]⟩
  · rintro ⟨w,hw,he⟩
    rcases w with x | (x | (x | (x | (x | (x | (x | (x | (x))))))))
    · cases hx : g.edgeA.paint x with
      | none => simp [render3,hx] at he
      | some z =>
        simp only [render3,hx,Option.map_some,Option.some.injEq] at he
        subst q
        simp only [palette3,some_mem_insertNone,inl_mem_disjSum,Mode.mem_support]
        exact ⟨x,by simpa [raw3] using hw,hx⟩
    · cases hx : g.tailA.paint x with
      | none => simp [render3,hx] at he
      | some z =>
        simp only [render3,hx,Option.map_some,Option.some.injEq] at he
        subst q
        simp only [palette3,some_mem_insertNone,inr_mem_disjSum,inl_mem_disjSum,Mode.mem_support]
        exact ⟨x,by simpa [raw3] using hw,hx⟩
    · cases hx : g.edgeB.paint x with
      | none => simp [render3,hx] at he
      | some z =>
        simp only [render3,hx,Option.map_some,Option.some.injEq] at he
        subst q
        simp only [palette3,some_mem_insertNone,inr_mem_disjSum,inl_mem_disjSum,Mode.mem_support]
        exact ⟨x,by simpa [raw3] using hw,hx⟩
    · cases hx : g.tailB.paint x with
      | none => simp [render3,hx] at he
      | some z =>
        simp only [render3,hx,Option.map_some,Option.some.injEq] at he
        subst q
        simp only [palette3,some_mem_insertNone,inr_mem_disjSum,inl_mem_disjSum,Mode.mem_support]
        exact ⟨x,by simpa [raw3] using hw,hx⟩
    · cases hx : g.edgeC.paint x with
      | none => simp [render3,hx] at he
      | some z =>
        simp only [render3,hx,Option.map_some,Option.some.injEq] at he
        subst q
        simp only [palette3,some_mem_insertNone,inr_mem_disjSum,inl_mem_disjSum,Mode.mem_support]
        exact ⟨x,by simpa [raw3] using hw,hx⟩
    · cases hx : g.tailC.paint x with
      | none => simp [render3,hx] at he
      | some z =>
        simp only [render3,hx,Option.map_some,Option.some.injEq] at he
        subst q
        simp only [palette3,some_mem_insertNone,inr_mem_disjSum,inl_mem_disjSum,Mode.mem_support]
        exact ⟨x,by simpa [raw3] using hw,hx⟩
    · cases hx : g.crossAB.paint x with
      | none => simp [render3,hx] at he
      | some z =>
        simp only [render3,hx,Option.map_some,Option.some.injEq] at he
        subst q
        simp only [palette3,some_mem_insertNone,inr_mem_disjSum,inl_mem_disjSum,Mode.mem_support]
        exact ⟨x,by simpa [raw3] using hw,hx⟩
    · cases hx : g.crossAC.paint x with
      | none => simp [render3,hx] at he
      | some z =>
        simp only [render3,hx,Option.map_some,Option.some.injEq] at he
        subst q
        simp only [palette3,some_mem_insertNone,inr_mem_disjSum,inl_mem_disjSum,Mode.mem_support]
        exact ⟨x,by simpa [raw3] using hw,hx⟩
    · cases hx : g.crossBC.paint x with
      | none => simp [render3,hx] at he
      | some z =>
        simp only [render3,hx,Option.map_some,Option.some.injEq] at he
        subst q
        simp only [palette3,some_mem_insertNone,inr_mem_disjSum,Mode.mem_support]
        exact ⟨x,by simpa [raw3] using hw,hx⟩

def edge3 {A B C : Type*} [DecidableEq A] [DecidableEq B] [DecidableEq C] (g : Modes3) (u v : V3 A B C) : Option (Painted3 A B C) :=
  if u=v then none else (pattern3 u v).bind (render3 g)

theorem edge3_symm {A B C : Type*} [DecidableEq A] [DecidableEq B] [DecidableEq C] (g : Modes3) (u v : V3 A B C) : edge3 g u v = edge3 g v u := by
  by_cases h : u=v
  · subst v
    rfl
  · simp only [edge3,if_neg h,if_neg (Ne.symm h)]
    rw [pattern3_symm u v]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem actual3 {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq (Option (Painted3 A B C))] (g : Modes3) (U : Finset (V3 A B C)) (hu : none ∈ U) :
    realized (edge3 g) none U = palette3 g (left3 U) (middle3 U) (right3 U) := by
  ext q
  cases q with
  | none => simp [realized,palette3]
  | some q =>
    rw [mem_realized,rendered3_mem]
    simp only [Option.some_ne_none,false_or]
    constructor
    · rintro ⟨u,hu2,v,hv,hn,e⟩
      cases h : pattern3 u v with
      | none => simp [edge3,hn,h] at e
      | some w => exact ⟨w,(raw3_realized U hu w).mpr ⟨u,hu2,v,hv,hn,h⟩,by simpa [edge3,hn,h] using e⟩
    · rintro ⟨w,hw,e⟩
      obtain ⟨u,hu2,v,hv,hn,h⟩ := (raw3_realized U hu w).mp hw
      exact ⟨u,hu2,v,hv,hn,by simpa [edge3,hn,h] using e⟩

theorem actual3_card {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq (Option (Painted3 A B C))] (g : Modes3) (U : Finset (V3 A B C)) (hu : none ∈ U) :
    (realized (edge3 g) none U).card = g.mass (left3 U).card (middle3 U).card (right3 U).card := by
  rw [actual3 g U hu,palette3_card]

open OMA.S_opg_exact_colorings_of_graphs
open OMA.R_opg_exact_colorings_of_graphs_R2
open EricksonUpper.CanonicalTransfer

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem homogeneous3 {a b d c m : Nat} (g : Modes3) (hn : a+b+d ≤ 2*c)
    (hc : g.mass a b d = c)
    (ok : ∀ i : Fin (a+1), ∀ j : Fin (b+1), ∀ k : Fin (d+1), g.mass i.val j.val k.val ≠ m) : ¬ P c m := by
  classical
  let W := V3 (Fin a) (Fin b) (Fin d)
  let K : Finset (Option (Painted3 (Fin a) (Fin b) (Fin d))) := realized (edge3 g) none (univ : Finset W)
  have belongs (u v : W) : edge3 g u v ∈ K := by
    change edge3 g u v ∈ realized (edge3 g) none univ
    rw [mem_realized]
    by_cases eq : u=v
    · left
      simp [edge3,eq]
    · exact Or.inr ⟨u,mem_univ _,v,mem_univ _,eq,rfl⟩
  let e (u v : W) : ↥K := ⟨edge3 g u v,belongs u v⟩
  have e_base : (e none none).val = none := by simp [e,edge3]
  have lift_mem (U : Finset W) (q : ↥K) :
      q ∈ realized e (e none none) U ↔ q.val ∈ realized (edge3 g) none U := by
    rw [mem_realized,mem_realized]
    constructor
    · rintro (hq | ⟨u,hu,v,hv,ne,col⟩)
      · exact Or.inl ((congrArg (fun z : ↥K => z.val) hq).trans e_base)
      · exact Or.inr ⟨u,hu,v,hv,ne,congrArg (fun z : ↥K => z.val) col⟩
    · rintro (hq | ⟨u,hu,v,hv,ne,col⟩)
      · exact Or.inl (Subtype.ext (hq.trans e_base.symm))
      · exact Or.inr ⟨u,hu,v,hv,ne,Subtype.ext col⟩
  have incl (U : Finset W) : realized (edge3 g) none U ⊆ K := by
    intro q h
    rw [mem_realized] at h
    rcases h with rfl | ⟨u,_,v,_,_,rfl⟩
    · exact Finset.mem_insert_self _ _
    · exact belongs u v
  have im (U : Finset W) :
      (realized e (e none none) U).image Subtype.val = realized (edge3 g) none U := by
    ext q
    rw [mem_image]
    constructor
    · rintro ⟨q',hq,rfl⟩
      exact (lift_mem U q').mp hq
    · intro hq
      exact ⟨⟨q,incl U hq⟩,(lift_mem U ⟨q,incl U hq⟩).mpr hq,rfl⟩
  have whole : K.card = c := by
    change (realized (edge3 g) none (univ : Finset W)).card = c
    rw [actual3_card g _ (mem_univ none)]
    simpa [W,left3,middle3,right3] using hc
  have cardK : Fintype.card ↥K = c := by simpa using whole
  apply avoid_iff_finite.mpr
  apply transfer (V := Fin a ⊕ (Fin b ⊕ Fin d)) (by simpa [Nat.add_assoc] using hn) cardK e
    (fun u v => Subtype.ext (edge3_symm g u v))
  change realized e (e none none) univ = univ ∧
    ∀ U : Finset W, none ∈ U → (realized e (e none none) U).card ≠ m
  constructor
  · ext q
    exact iff_of_true ((lift_mem univ q).mpr q.property) (mem_univ q)
  · intro U hu
    rw [← card_image_of_injective _ Subtype.val_injective, im, actual3_card g U hu]
    have hl : (left3 U).card ≤ a := by simpa using (Finset.card_le_univ (left3 U))
    have hr : (middle3 U).card ≤ b := by simpa using (Finset.card_le_univ (middle3 U))
    have hd : (right3 U).card ≤ d := by simpa using (Finset.card_le_univ (right3 U))
    exact ok ⟨_,Nat.lt_succ_of_le hl⟩ ⟨_,Nat.lt_succ_of_le hr⟩ ⟨_,Nat.lt_succ_of_le hd⟩

theorem case_15_6 : ¬ P 15 6 :=
  homogeneous3 (a:=1) (b:=2) (d:=3) ⟨.off,.off,.off,.off,.off,.unique,.unique,.unique,.unique⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem case_26_11 : ¬ P 26 11 :=
  homogeneous3 (a:=1) (b:=2) (d:=5) ⟨.off,.shared,.off,.unique,.off,.unique,.unique,.unique,.unique⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem case_108_48 : ¬ P 108 48 :=
  homogeneous3 (a:=1) (b:=6) (d:=8) ⟨.off,.off,.unique,.off,.unique,.unique,.off,.unique,.unique⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem case_106_46 : ¬ P 106 46 :=
  homogeneous3 (a:=1) (b:=6) (d:=8) ⟨.off,.off,.unique,.unique,.unique,.shared,.unique,.shared,.unique⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem case_107_47 : ¬ P 107 47 :=
  homogeneous3 (a:=1) (b:=6) (d:=8) ⟨.off,.shared,.unique,.unique,.unique,.shared,.unique,.shared,.unique⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Erickson.Homogeneous.Three

namespace TriangleStrip

private theorem six_error {p N g : Nat} (hp : 3 ≤ p) (hn : 1 ≤ N)
    (large : 4*p^2*(N+1) ≤ g) (threshold : 145 ≤ g) :
    6*(p*(N+5)) < g := by
  by_cases big : 5 ≤ p
  · have floor := Nat.mul_le_mul_right (N+1) (show 20 ≤ 4*p by omega)
    have small : 6*(N+5) < 4*p*(N+1) := by omega
    have scaled := Nat.mul_lt_mul_of_pos_left small (show 0 < p by omega)
    have l : p*(6*(N+5)) = 6*(p*(N+5)) := by grind
    have r : p*(4*p*(N+1)) = 4*p^2*(N+1) := by grind
    omega
  · have cases : p=3 ∨ p=4 := by omega
    rcases cases with rfl | rfl
    · change 36*(N+1) ≤ g at large
      omega
    · change 64*(N+1) ≤ g at large
      omega

theorem triangle_sizes {c m g p N d b L e : Nat} (hp : 3 ≤ p)
    (large : 4*p^2*(N+1) ≤ g) (threshold : 145 ≤ g) (hd : d < p*N)
    (gap : g = c-m) (ct : c = p*b+d+1) (bt : b = 3*L+e)
    (he : e ≤ 5) (strip : 2*c ≤ 5*m) :
    d ≤ L ∧ b+d+1 < m ∧ p*(L+e)+d+1 < m := by
  have hn : 1 ≤ N := by
    by_cases zero : N=0
    · simp [zero] at hd
    · omega
  let T := p*e+d+1
  have form : c=3*(p*L)+T := by rw [ct,bt]; dsimp [T]; grind
  have tbound : T ≤ p*(N+5) := by
    have ee := Nat.mul_le_mul_left p he
    dsimp [T]
    rw [Nat.mul_add]
    omega
  have triple := Nat.mul_le_mul_right (N+1) hp
  have et := Nat.mul_le_mul_left p (show N+5 ≤ p*(N+1) by omega)
  have nd := Nat.mul_le_mul_left p (show N ≤ N+1 by omega)
  have dd := Nat.mul_le_mul_left (3*p) (show d ≤ p*(N+1) by omega)
  have scale : (3*p)*(p*(N+1))+p*(p*(N+1)) = 4*p^2*(N+1) := by grind
  have gc : g ≤ c := by rw [gap]; exact Nat.sub_le _ _
  have csplit : c = m+g := by omega
  have dc : (3*p)*d+T ≤ c := by omega
  have first : d ≤ L := by
    by_cases ok : d ≤ L
    · exact ok
    · have too := Nat.mul_lt_mul_of_pos_left (show L < d by omega) (show 0 < 3*p by omega)
      have normalize : (3*p)*L = 3*(p*L) := by grind
      omega
  have six := six_error hp hn large threshold
  have small := Nat.mul_le_mul_left 6 tbound
  have gbound : g < 2*(p*L) := by omega
  have expanded : p*(L+e)+d+1 = p*L+T := by dsimp [T]; grind
  have last : p*(L+e)+d+1 < m := by omega
  have classBound := Nat.mul_le_mul_right (L+e) hp
  exact ⟨first,by omega,last⟩

theorem large_prime_cut {p N g : Nat} (hp : 29 ≤ p) (large : 4*p^2*(N+1) ≤ g) : 145 ≤ g := by
  have square : 29*29 ≤ p^2 := by
    simpa only [Nat.pow_two] using Nat.mul_le_mul hp hp
  have grow : 4*p^2*(N+1) = 4*p^2*N+4*p^2 := by grind
  omega

end TriangleStrip

namespace EricksonAdjacent

theorem realize_adjacent_marker {c m g p N h : Nat} (hp : 3 ≤ p)
    (large : 4*p^2*(N+1) ≤ g) (threshold : 145 ≤ g)
    (gap : c=m+g) (strip : 2*c ≤ 5*m) (hN : h < N) :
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
        simp only [Nat.mul_assoc]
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
  obtain ⟨markers,fewL,fewR⟩ := TriangleStrip.triangle_sizes hp large threshold dN (by omega) palette divn extra strip
  exact ⟨b,L,e,by dsimp [L]; omega,odd,extra,markers,dm,⟨b,by omega⟩,divn,palette,fewL,fewR⟩

end EricksonAdjacent

namespace EricksonInterior

/-- This is definitionally the arithmetic target `OMA.EricksonBoundary.TriangleGoal`. -/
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

/-- These constant arithmetic checks apply to every color count in `[lo,hi]`. -/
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

/-- The points of a half-open interval all occur in the list of exceptional cases. -/
def pointsCover (points : List Nat) (first stop : Nat) : Bool :=
  (List.range (stop-first)).all fun i => decide (first+i ∈ points)

private theorem point_listed {points : List Nat} {first stop c : Nat}
    (checked : pointsCover points first stop = true) (low : first ≤ c)
    (high : c < stop) : c ∈ points := by
  have idx : c-first ∈ List.range (stop-first) := List.mem_range.mpr (by omega)
  have hit : first + (c-first) ∈ points :=
    of_decide_eq_true (List.all_eq_true.mp checked (c-first) idx)
  rwa [show first+(c-first)=c by omega] at hit

/-- Scan the triangle intervals. All gaps between them must be present in the
explicit exceptional list, including the gaps before and after the intervals. -/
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

structure IntervalRow where
  lo : Nat
  hi : Nat
  a : Nat
  b : Nat
  deriving DecidableEq


end EricksonInterior

namespace EricksonInterior

/-- The least missing odd prime, the product of earlier odd primes, and the
strict gap threshold in the uniform triangle construction. -/
structure SieveRow where
  prime : Nat
  stride : Nat
  threshold : Nat
deriving DecidableEq

def rows : List SieveRow :=
  [⟨3, 1, 108⟩, ⟨5, 3, 700⟩, ⟨7, 15, 2548⟩, ⟨11, 105, 9196⟩,
   ⟨13, 1155, 16900⟩, ⟨17, 15015, 35836⟩, ⟨19, 255255, 218044⟩,
   ⟨23, 4849845, 2223916⟩]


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


end EricksonInterior.Residual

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

/-- Guess the first right class size whose maximum attainable palette reaches m.
The two explicit boundary checks below are sufficient even if the guess is inexact. -/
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


end EricksonInterior.Residual

namespace EricksonAdjacent

open EricksonInterior

def first (g : Nat) := max 11 (max (g+3) ((5*g+2)/3))

theorem color_range {g c m : Nat} (gap : c = m+g) (large : 10 < c)
    (_m3 : 3 ≤ m) (left : 2*m < c) (right : 2*c ≤ 5*m) :
    first g ≤ c ∧ c ≤ 2*g-1 := by
  exact ⟨Nat.max_le.mpr ⟨by omega,Nat.max_le.mpr ⟨by omega,by omega⟩⟩,by omega⟩

structure StripRow where
  gap : Nat
  triangles : List IntervalRow
  exceptions : List Nat
  valid : (triangles.all fun z => intervalValid gap z.lo z.hi z.a z.b) = true
  complete : checkCover exceptions (2*gap-1) (first gap)
    (triangles.map fun z => (z.lo,z.hi)) = true

theorem row_covered (r : StripRow) {c m : Nat} (gap : c=m+r.gap)
    (low : first r.gap ≤ c) (high : c ≤ 2*r.gap-1) :
    TriangleWitness c m ∨ c ∈ r.exceptions := by
  rcases cover_sound r.complete low high with ⟨v,mem,l,h⟩ | rest
  · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp mem
    exact Or.inl (interval_triangle (List.all_eq_true.mp r.valid z hz) l h gap)
  · exact Or.inr rest

def gaps (s : SieveRow) : List Nat :=
  ((List.range ((max 145 s.threshold - 1) / s.stride + 1)).map (s.stride * ·)).filter
    fun g => decide (0 < g ∧ ¬s.prime ∣ g ∧ first g ≤ 2*g-1)

theorem mem_gaps {s : SieveRow} {g : Nat} (stridePos : 0 < s.stride)
    (below : g < max 145 s.threshold) (multiple : s.stride ∣ g) (positive : 0 < g)
    (miss : ¬s.prime ∣ g) (nonempty : first g ≤ 2*g-1) : g ∈ gaps s := by
  obtain ⟨k,hk⟩ := multiple
  have hkBound : k ≤ (max 145 s.threshold - 1) / s.stride := by
    apply (Nat.le_div_iff_mul_le stridePos).2
    rw [Nat.mul_comm k s.stride, ← hk]
    omega
  apply List.mem_filter.mpr
  exact ⟨List.mem_map.mpr ⟨k,List.mem_range.mpr (by omega),hk.symm⟩,
    decide_eq_true ⟨positive,miss,nonempty⟩⟩

def findCase (entries : List StripRow) (g : Nat) := entries.find? fun r => r.gap == g

def hasCase (entries : List StripRow) (g : Nat) :=
  (findCase entries g).any fun r => r.gap == g

structure Family where
  spec : SieveRow
  entries : List StripRow
  found : ((gaps spec).all (hasCase entries)) = true

def exceptionalFor (f : Family) (g : Nat) : List Nat :=
  ((findCase f.entries g).map StripRow.exceptions).getD []

theorem finite_covered (f : Family) {g c m : Nat} (mem : g ∈ gaps f.spec)
    (gap : c=m+g) (large : 10 < c) (m3 : 3 ≤ m) (left : 2*m < c) (right : 2*c ≤ 5*m) :
    TriangleWitness c m ∨ c ∈ exceptionalFor f g := by
  have has := List.all_eq_true.mp f.found g mem
  obtain ⟨low,high⟩ := color_range gap large m3 left right
  cases hit : findCase f.entries g with
  | none => simp [hasCase,hit] at has
  | some r =>
    have eq : r.gap = g := by simpa [hasCase,hit] using has
    have ans := row_covered r (by simpa only [eq] using gap)
      (by simpa only [eq] using low) (by simpa only [eq] using high)
    simpa [exceptionalFor,hit] using ans

end EricksonAdjacent

namespace EricksonAdjacent

open EricksonInterior

private def gap7 : StripRow :=
  ⟨7,[],[12,13],by decide +kernel,by decide +kernel⟩

private def gap8 : StripRow :=
  ⟨8,[],[14,15],by decide +kernel,by decide +kernel⟩

private def gap10 : StripRow :=
  ⟨10,[],[17,18,19],by decide +kernel,by decide +kernel⟩

private def gap11 : StripRow :=
  ⟨11,[],[19,20,21],by decide +kernel,by decide +kernel⟩

private def gap13 : StripRow :=
  ⟨13,[],[22,23,24,25],by decide +kernel,by decide +kernel⟩

private def gap14 : StripRow :=
  ⟨14,[],[24,25,26,27],by decide +kernel,by decide +kernel⟩

private def gap16 : StripRow :=
  ⟨16,[⟨28,31,3,9⟩],[27],by decide +kernel,by decide +kernel⟩

private def gap17 : StripRow :=
  ⟨17,[⟨31,33,3,10⟩],[29,30],by decide +kernel,by decide +kernel⟩

private def gap19 : StripRow :=
  ⟨19,[],[32,33,34,35,36,37],by decide +kernel,by decide +kernel⟩

private def gap20 : StripRow :=
  ⟨20,[⟨34,35,11,3⟩],[36,37,38,39],by decide +kernel,by decide +kernel⟩

private def gap22 : StripRow :=
  ⟨22,[⟨40,41,13,3⟩],[37,38,39,42,43],by decide +kernel,by decide +kernel⟩

private def gap23 : StripRow :=
  ⟨23,[],[39,40,41,42,43,44,45],by decide +kernel,by decide +kernel⟩

private def gap25 : StripRow :=
  ⟨25,[⟨49,49,3,16⟩],[42,43,44,45,46,47,48],by decide +kernel,by decide +kernel⟩

private def gap26 : StripRow :=
  ⟨26,[⟨46,51,3,15⟩],[44,45],by decide +kernel,by decide +kernel⟩

private def gap28 : StripRow :=
  ⟨28,[⟨47,51,3,15⟩,⟨52,55,3,17⟩],[],by decide +kernel,by decide +kernel⟩

private def gap29 : StripRow :=
  ⟨29,[⟨49,54,3,16⟩,⟨55,57,3,18⟩],[],by decide +kernel,by decide +kernel⟩

private def gap31 : StripRow :=
  ⟨31,[],[52,53,54,55,56,57,58,59,60,61],by decide +kernel,by decide +kernel⟩

private def gap32 : StripRow :=
  ⟨32,[],[54,55,56,57,58,59,60,61,62,63],by decide +kernel,by decide +kernel⟩

private def gap34 : StripRow :=
  ⟨34,[⟨58,59,19,3⟩,⟨64,67,3,21⟩],[57,60,61,62,63],by decide +kernel,by decide +kernel⟩

private def gap35 : StripRow :=
  ⟨35,[⟨67,69,3,22⟩],[59,60,61,62,63,64,65,66],by decide +kernel,by decide +kernel⟩

private def gap37 : StripRow :=
  ⟨37,[⟨67,73,3,22⟩],[62,63,64,65,66],by decide +kernel,by decide +kernel⟩

private def gap38 : StripRow :=
  ⟨38,[⟨64,71,3,21⟩,⟨72,75,3,23⟩],[],by decide +kernel,by decide +kernel⟩

private def gap40 : StripRow :=
  ⟨40,[⟨67,71,3,21⟩,⟨72,77,3,23⟩,⟨78,79,3,25⟩],[],by decide +kernel,by decide +kernel⟩

private def gap41 : StripRow :=
  ⟨41,[⟨69,74,3,22⟩,⟨75,80,3,24⟩,⟨81,81,3,26⟩],[],by decide +kernel,by decide +kernel⟩

private def gap43 : StripRow :=
  ⟨43,[⟨81,85,5,16⟩],[72,73,74,75,76,77,78,79,80],by decide +kernel,by decide +kernel⟩

private def gap44 : StripRow :=
  ⟨44,[⟨76,81,5,15⟩,⟨82,87,3,27⟩],[74,75],by decide +kernel,by decide +kernel⟩

private def gap46 : StripRow :=
  ⟨46,[⟨77,81,5,15⟩,⟨82,91,3,27⟩],[],by decide +kernel,by decide +kernel⟩

private def gap47 : StripRow :=
  ⟨47,[⟨85,93,3,28⟩],[79,80,81,82,83,84],by decide +kernel,by decide +kernel⟩

private def gap49 : StripRow :=
  ⟨49,[⟨82,86,5,16⟩,⟨87,94,3,28⟩,⟨95,97,3,30⟩],[],by decide +kernel,by decide +kernel⟩

private def gap50 : StripRow :=
  ⟨50,[⟨84,91,3,27⟩,⟨92,97,3,29⟩,⟨98,99,3,31⟩],[],by decide +kernel,by decide +kernel⟩

private def gap52 : StripRow :=
  ⟨52,[⟨87,91,3,27⟩,⟨92,97,3,29⟩,⟨98,103,3,31⟩],[],by decide +kernel,by decide +kernel⟩

private def gap53 : StripRow :=
  ⟨53,[⟨89,94,3,28⟩,⟨95,100,3,30⟩,⟨101,105,3,32⟩],[],by decide +kernel,by decide +kernel⟩

private def gap55 : StripRow :=
  ⟨55,[⟨103,109,3,34⟩],[92,93,94,95,96,97,98,99,100,101,102],by decide +kernel,by decide +kernel⟩

private def gap56 : StripRow :=
  ⟨56,[⟨94,95,31,3⟩,⟨100,111,3,33⟩],[96,97,98,99],by decide +kernel,by decide +kernel⟩

private def gap58 : StripRow :=
  ⟨58,[⟨100,111,3,33⟩,⟨112,115,3,37⟩],[97,98,99],by decide +kernel,by decide +kernel⟩

private def gap59 : StripRow :=
  ⟨59,[⟨103,114,3,34⟩,⟨115,117,3,38⟩],[99,100,101,102],by decide +kernel,by decide +kernel⟩

private def gap61 : StripRow :=
  ⟨61,[⟨103,114,3,34⟩,⟨115,121,3,38⟩],[102],by decide +kernel,by decide +kernel⟩

private def gap62 : StripRow :=
  ⟨62,[⟨104,111,3,33⟩,⟨112,123,3,37⟩],[],by decide +kernel,by decide +kernel⟩

private def gap64 : StripRow :=
  ⟨64,[⟨107,117,3,35⟩,⟨118,127,3,39⟩],[],by decide +kernel,by decide +kernel⟩

private def gap65 : StripRow :=
  ⟨65,[⟨109,120,3,36⟩,⟨121,129,3,40⟩],[],by decide +kernel,by decide +kernel⟩

private def gap67 : StripRow :=
  ⟨67,[⟨112,118,5,22⟩,⟨121,133,3,40⟩],[119,120],by decide +kernel,by decide +kernel⟩

private def gap68 : StripRow :=
  ⟨68,[⟨116,123,5,23⟩,⟨124,135,3,41⟩],[114,115],by decide +kernel,by decide +kernel⟩

private def gap70 : StripRow :=
  ⟨70,[⟨118,131,3,39⟩,⟨132,139,3,43⟩],[117],by decide +kernel,by decide +kernel⟩

private def gap71 : StripRow :=
  ⟨71,[⟨121,134,3,40⟩,⟨135,141,3,44⟩],[119,120],by decide +kernel,by decide +kernel⟩

private def gap73 : StripRow :=
  ⟨73,[⟨122,134,3,40⟩,⟨135,145,3,44⟩],[],by decide +kernel,by decide +kernel⟩

private def gap74 : StripRow :=
  ⟨74,[⟨124,137,3,41⟩,⟨138,147,3,45⟩],[],by decide +kernel,by decide +kernel⟩

private def gap76 : StripRow :=
  ⟨76,[⟨127,137,3,41⟩,⟨138,151,3,45⟩],[],by decide +kernel,by decide +kernel⟩

private def gap77 : StripRow :=
  ⟨77,[⟨129,140,3,42⟩,⟨141,153,3,46⟩],[],by decide +kernel,by decide +kernel⟩

private def gap79 : StripRow :=
  ⟨79,[⟨139,154,3,46⟩,⟨155,157,3,50⟩],[132,133,134,135,136,137,138],by decide +kernel,by decide +kernel⟩

private def gap80 : StripRow :=
  ⟨80,[⟨136,151,3,45⟩,⟨152,159,3,49⟩],[134,135],by decide +kernel,by decide +kernel⟩

private def gap82 : StripRow :=
  ⟨82,[⟨137,151,3,45⟩,⟨152,163,3,49⟩],[],by decide +kernel,by decide +kernel⟩

private def gap83 : StripRow :=
  ⟨83,[⟨139,154,3,46⟩,⟨155,165,3,50⟩],[],by decide +kernel,by decide +kernel⟩

private def gap85 : StripRow :=
  ⟨85,[⟨142,154,3,46⟩,⟨155,166,3,50⟩,⟨167,169,3,54⟩],[],by decide +kernel,by decide +kernel⟩

private def gap86 : StripRow :=
  ⟨86,[⟨144,157,3,47⟩,⟨158,171,3,51⟩],[],by decide +kernel,by decide +kernel⟩

private def gap88 : StripRow :=
  ⟨88,[⟨147,157,3,47⟩,⟨158,171,3,51⟩,⟨172,175,3,57⟩],[],by decide +kernel,by decide +kernel⟩

private def gap89 : StripRow :=
  ⟨89,[⟨149,160,3,48⟩,⟨161,174,3,52⟩,⟨175,177,3,58⟩],[],by decide +kernel,by decide +kernel⟩

private def gap91 : StripRow :=
  ⟨91,[⟨157,174,3,52⟩,⟨175,181,3,58⟩],[152,153,154,155,156],by decide +kernel,by decide +kernel⟩

private def gap92 : StripRow :=
  ⟨92,[⟨154,171,3,51⟩,⟨172,183,3,57⟩],[],by decide +kernel,by decide +kernel⟩

private def gap94 : StripRow :=
  ⟨94,[⟨157,171,3,51⟩,⟨172,187,3,57⟩],[],by decide +kernel,by decide +kernel⟩

private def gap95 : StripRow :=
  ⟨95,[⟨159,174,3,52⟩,⟨175,189,3,58⟩],[],by decide +kernel,by decide +kernel⟩

private def gap97 : StripRow :=
  ⟨97,[⟨162,174,3,52⟩,⟨175,193,3,58⟩],[],by decide +kernel,by decide +kernel⟩

private def gap98 : StripRow :=
  ⟨98,[⟨164,177,3,53⟩,⟨178,195,3,59⟩],[],by decide +kernel,by decide +kernel⟩

private def gap100 : StripRow :=
  ⟨100,[⟨167,183,3,55⟩,⟨184,199,3,61⟩],[],by decide +kernel,by decide +kernel⟩

private def gap101 : StripRow :=
  ⟨101,[⟨169,186,3,56⟩,⟨187,201,3,62⟩],[],by decide +kernel,by decide +kernel⟩

private def gap103 : StripRow :=
  ⟨103,[⟨172,182,5,34⟩,⟨183,200,3,60⟩,⟨201,205,3,66⟩],[],by decide +kernel,by decide +kernel⟩

private def gap104 : StripRow :=
  ⟨104,[⟨174,191,3,57⟩,⟨192,207,3,63⟩],[],by decide +kernel,by decide +kernel⟩

private def gap106 : StripRow :=
  ⟨106,[⟨177,191,3,57⟩,⟨192,211,3,63⟩],[],by decide +kernel,by decide +kernel⟩

private def gap107 : StripRow :=
  ⟨107,[⟨179,194,3,58⟩,⟨195,213,3,64⟩],[],by decide +kernel,by decide +kernel⟩

private def gap109 : StripRow :=
  ⟨109,[⟨182,200,3,60⟩,⟨201,217,3,66⟩],[],by decide +kernel,by decide +kernel⟩

private def gap110 : StripRow :=
  ⟨110,[⟨184,203,3,61⟩,⟨204,219,3,67⟩],[],by decide +kernel,by decide +kernel⟩

private def gap112 : StripRow :=
  ⟨112,[⟨187,203,3,61⟩,⟨204,223,3,67⟩],[],by decide +kernel,by decide +kernel⟩

private def gap113 : StripRow :=
  ⟨113,[⟨189,206,3,62⟩,⟨207,225,3,68⟩],[],by decide +kernel,by decide +kernel⟩

private def gap115 : StripRow :=
  ⟨115,[⟨193,214,3,64⟩,⟨215,229,3,70⟩],[192],by decide +kernel,by decide +kernel⟩

private def gap116 : StripRow :=
  ⟨116,[⟨194,211,3,63⟩,⟨212,231,3,69⟩],[],by decide +kernel,by decide +kernel⟩

private def gap118 : StripRow :=
  ⟨118,[⟨197,217,3,65⟩,⟨218,235,3,71⟩],[],by decide +kernel,by decide +kernel⟩

private def gap119 : StripRow :=
  ⟨119,[⟨199,220,3,66⟩,⟨221,237,3,72⟩],[],by decide +kernel,by decide +kernel⟩

private def gap121 : StripRow :=
  ⟨121,[⟨202,220,3,66⟩,⟨221,240,3,72⟩,⟨241,241,3,80⟩],[],by decide +kernel,by decide +kernel⟩

private def gap122 : StripRow :=
  ⟨122,[⟨204,223,3,67⟩,⟨224,243,3,73⟩],[],by decide +kernel,by decide +kernel⟩

private def gap124 : StripRow :=
  ⟨124,[⟨207,223,3,67⟩,⟨224,243,3,73⟩,⟨244,247,3,81⟩],[],by decide +kernel,by decide +kernel⟩

private def gap125 : StripRow :=
  ⟨125,[⟨209,226,3,68⟩,⟨227,246,3,74⟩,⟨247,249,3,82⟩],[],by decide +kernel,by decide +kernel⟩

private def gap127 : StripRow :=
  ⟨127,[⟨212,234,3,70⟩,⟨235,253,3,78⟩],[],by decide +kernel,by decide +kernel⟩

private def gap128 : StripRow :=
  ⟨128,[⟨214,237,3,71⟩,⟨238,255,3,79⟩],[],by decide +kernel,by decide +kernel⟩

private def gap130 : StripRow :=
  ⟨130,[⟨217,237,3,71⟩,⟨238,259,3,79⟩],[],by decide +kernel,by decide +kernel⟩

private def gap131 : StripRow :=
  ⟨131,[⟨219,240,3,72⟩,⟨241,261,3,80⟩],[],by decide +kernel,by decide +kernel⟩

private def gap133 : StripRow :=
  ⟨133,[⟨222,240,3,72⟩,⟨241,265,3,80⟩],[],by decide +kernel,by decide +kernel⟩

private def gap134 : StripRow :=
  ⟨134,[⟨224,243,3,73⟩,⟨244,267,3,81⟩],[],by decide +kernel,by decide +kernel⟩

private def gap136 : StripRow :=
  ⟨136,[⟨227,251,3,75⟩,⟨252,271,3,83⟩],[],by decide +kernel,by decide +kernel⟩

private def gap137 : StripRow :=
  ⟨137,[⟨229,254,3,76⟩,⟨255,273,3,84⟩],[],by decide +kernel,by decide +kernel⟩

private def gap139 : StripRow :=
  ⟨139,[⟨232,254,3,76⟩,⟨255,277,3,84⟩],[],by decide +kernel,by decide +kernel⟩

private def gap140 : StripRow :=
  ⟨140,[⟨234,257,3,77⟩,⟨258,279,3,85⟩],[],by decide +kernel,by decide +kernel⟩

private def gap142 : StripRow :=
  ⟨142,[⟨237,257,3,77⟩,⟨258,283,3,85⟩],[],by decide +kernel,by decide +kernel⟩

private def gap143 : StripRow :=
  ⟨143,[⟨239,260,3,78⟩,⟨261,285,3,86⟩],[],by decide +kernel,by decide +kernel⟩

set_option maxRecDepth 100000 in
def family3 : Family :=
  ⟨⟨3,1,108⟩,[gap7,gap8,gap10,gap11,gap13,gap14,gap16,gap17,gap19,gap20,
    gap22,gap23,gap25,gap26,gap28,gap29,gap31,gap32,gap34,gap35,
    gap37,gap38,gap40,gap41,gap43,gap44,gap46,gap47,gap49,gap50,
    gap52,gap53,gap55,gap56,gap58,gap59,gap61,gap62,gap64,gap65,
    gap67,gap68,gap70,gap71,gap73,gap74,gap76,gap77,gap79,gap80,
    gap82,gap83,gap85,gap86,gap88,gap89,gap91,gap92,gap94,gap95,
    gap97,gap98,gap100,gap101,gap103,gap104,gap106,gap107,gap109,gap110,
    gap112,gap113,gap115,gap116,gap118,gap119,gap121,gap122,gap124,gap125,
    gap127,gap128,gap130,gap131,gap133,gap134,gap136,gap137,gap139,gap140,
    gap142,gap143],by decide +kernel⟩

end EricksonAdjacent

namespace EricksonAdjacent

open EricksonInterior

private def gap6 : StripRow :=
  ⟨6,[],[11],by decide +kernel,by decide +kernel⟩

private def gap9 : StripRow :=
  ⟨9,[],[15,16,17],by decide +kernel,by decide +kernel⟩

private def gap12 : StripRow :=
  ⟨12,[],[20,21,22,23],by decide +kernel,by decide +kernel⟩

private def gap18 : StripRow :=
  ⟨18,[],[30,31,32,33,34,35],by decide +kernel,by decide +kernel⟩

private def gap21 : StripRow :=
  ⟨21,[],[35,36,37,38,39,40,41],by decide +kernel,by decide +kernel⟩

private def gap24 : StripRow :=
  ⟨24,[],[40,41,42,43,44,45,46,47],by decide +kernel,by decide +kernel⟩

private def gap27 : StripRow :=
  ⟨27,[⟨51,53,5,10⟩],[45,46,47,48,49,50],by decide +kernel,by decide +kernel⟩

private def gap33 : StripRow :=
  ⟨33,[],[55,56,57,58,59,60,61,62,63,64,65],by decide +kernel,by decide +kernel⟩

private def gap36 : StripRow :=
  ⟨36,[],[60,61,62,63,64,65,66,67,68,69,70,71],by decide +kernel,by decide +kernel⟩

private def gap39 : StripRow :=
  ⟨39,[⟨71,74,7,10⟩],[65,66,67,68,69,70,75,76,77],by decide +kernel,by decide +kernel⟩

private def gap42 : StripRow :=
  ⟨42,[],[70,71,72,73,74,75,76,77,78,79,80,81,82,83],by decide +kernel,by decide +kernel⟩

private def gap48 : StripRow :=
  ⟨48,[⟨86,91,5,17⟩],[80,81,82,83,84,85,92,93,94,95],by decide +kernel,by decide +kernel⟩

private def gap51 : StripRow :=
  ⟨51,[],[85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101],by decide +kernel,by decide +kernel⟩

private def gap54 : StripRow :=
  ⟨54,[],[90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107],by decide +kernel,by decide +kernel⟩

private def gap57 : StripRow :=
  ⟨57,[⟨111,113,5,22⟩],[95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110],by decide +kernel,by decide +kernel⟩

private def gap63 : StripRow :=
  ⟨63,[⟨111,118,5,22⟩],[105,106,107,108,109,110,119,120,121,122,123,124,125],by decide +kernel,by decide +kernel⟩

private def gap66 : StripRow :=
  ⟨66,[⟨116,123,5,23⟩,⟨124,125,7,17⟩,⟨126,131,5,25⟩],[110,111,112,113,114,115],by decide +kernel,by decide +kernel⟩

private def gap69 : StripRow :=
  ⟨69,[⟨115,118,5,22⟩,⟨131,137,5,26⟩],[119,120,121,122,123,124,125,126,127,128,129,130],by decide +kernel,by decide +kernel⟩

private def gap72 : StripRow :=
  ⟨72,[],[120,121,122,123,124,125,126,127,128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143],by decide +kernel,by decide +kernel⟩

private def gap78 : StripRow :=
  ⟨78,[⟨146,155,5,29⟩],[130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145],by decide +kernel,by decide +kernel⟩

private def gap81 : StripRow :=
  ⟨81,[⟨141,150,5,28⟩,⟨155,161,7,22⟩],[135,136,137,138,139,140,151,152,153,154],by decide +kernel,by decide +kernel⟩

private def gap84 : StripRow :=
  ⟨84,[⟨146,155,5,29⟩,⟨156,165,5,31⟩],[140,141,142,143,144,145,166,167],by decide +kernel,by decide +kernel⟩

private def gap87 : StripRow :=
  ⟨87,[⟨145,150,5,28⟩,⟨155,162,7,22⟩,⟨163,170,5,32⟩,⟨171,173,5,34⟩],[151,152,153,154],by decide +kernel,by decide +kernel⟩

private def gap93 : StripRow :=
  ⟨93,[⟨155,162,7,22⟩,⟨171,182,5,34⟩,⟨183,185,7,26⟩],[163,164,165,166,167,168,169,170],by decide +kernel,by decide +kernel⟩

private def gap96 : StripRow :=
  ⟨96,[⟨176,187,5,35⟩,⟨188,191,5,37⟩],[160,161,162,163,164,165,166,167,168,169,170,171,172,173,174,175],by decide +kernel,by decide +kernel⟩

private def gap99 : StripRow :=
  ⟨99,[⟨171,182,5,34⟩,⟨191,197,5,38⟩],[165,166,167,168,169,170,183,184,185,186,187,188,189,190],by decide +kernel,by decide +kernel⟩

private def gap102 : StripRow :=
  ⟨102,[⟨176,187,5,35⟩,⟨188,197,5,37⟩],[170,171,172,173,174,175,198,199,200,201,202,203],by decide +kernel,by decide +kernel⟩

private def gap108 : StripRow :=
  ⟨108,[⟨180,187,5,35⟩,⟨188,197,5,37⟩,⟨206,215,5,41⟩],[198,199,200,201,202,203,204,205],by decide +kernel,by decide +kernel⟩

private def gap111 : StripRow :=
  ⟨111,[⟨191,194,19,10⟩,⟨201,214,5,40⟩,⟨221,221,5,44⟩],[185,186,187,188,189,190,195,196,197,198,199,200,215,216,217,218,219,220],by decide +kernel,by decide +kernel⟩

private def gap114 : StripRow :=
  ⟨114,[⟨204,213,7,29⟩,⟨214,219,5,41⟩,⟨220,227,5,43⟩],[190,191,192,193,194,195,196,197,198,199,200,201,202,203],by decide +kernel,by decide +kernel⟩

private def gap117 : StripRow :=
  ⟨117,[⟨197,206,7,28⟩,⟨207,214,5,40⟩,⟨221,233,5,44⟩],[195,196,215,216,217,218,219,220],by decide +kernel,by decide +kernel⟩

private def gap123 : StripRow :=
  ⟨123,[⟨205,214,5,40⟩,⟨221,234,5,44⟩,⟨235,245,5,46⟩],[215,216,217,218,219,220],by decide +kernel,by decide +kernel⟩

private def gap126 : StripRow :=
  ⟨126,[⟨210,219,5,41⟩,⟨220,229,5,43⟩,⟨236,251,5,47⟩],[230,231,232,233,234,235],by decide +kernel,by decide +kernel⟩

private def gap129 : StripRow :=
  ⟨129,[⟨221,234,5,44⟩,⟨235,246,5,46⟩,⟨247,250,7,34⟩,⟨251,257,5,50⟩],[215,216,217,218,219,220],by decide +kernel,by decide +kernel⟩

private def gap132 : StripRow :=
  ⟨132,[⟨236,251,5,47⟩,⟨252,261,5,49⟩,⟨262,263,7,37⟩],[220,221,222,223,224,225,226,227,228,229,230,231,232,233,234,235],by decide +kernel,by decide +kernel⟩

private def gap138 : StripRow :=
  ⟨138,[⟨236,251,5,47⟩,⟨252,261,5,49⟩,⟨262,271,7,37⟩,⟨272,275,5,53⟩],[230,231,232,233,234,235],by decide +kernel,by decide +kernel⟩

private def gap141 : StripRow :=
  ⟨141,[⟨235,246,5,46⟩,⟨247,250,7,34⟩,⟨251,266,5,50⟩,⟨267,278,5,52⟩,⟨281,281,5,56⟩],[279,280],by decide +kernel,by decide +kernel⟩

private def gap144 : StripRow :=
  ⟨144,[⟨240,251,5,47⟩,⟨252,261,5,49⟩,⟨266,283,5,53⟩,⟨284,287,5,55⟩],[262,263,264,265],by decide +kernel,by decide +kernel⟩

private def gap147 : StripRow :=
  ⟨147,[⟨245,246,5,46⟩,⟨251,266,5,50⟩,⟨267,278,5,52⟩,⟨281,293,5,56⟩],[247,248,249,250,279,280],by decide +kernel,by decide +kernel⟩

private def gap153 : StripRow :=
  ⟨153,[⟨261,278,5,52⟩,⟨281,298,5,56⟩,⟨299,305,5,58⟩],[255,256,257,258,259,260,279,280],by decide +kernel,by decide +kernel⟩

private def gap156 : StripRow :=
  ⟨156,[⟨266,283,5,53⟩,⟨284,293,5,55⟩,⟨294,301,7,41⟩,⟨302,311,5,59⟩],[260,261,262,263,264,265],by decide +kernel,by decide +kernel⟩

private def gap159 : StripRow :=
  ⟨159,[⟨265,278,5,52⟩,⟨281,298,5,56⟩,⟨299,310,5,58⟩,⟨311,317,5,62⟩],[279,280],by decide +kernel,by decide +kernel⟩

private def gap162 : StripRow :=
  ⟨162,[⟨270,283,5,53⟩,⟨284,293,5,55⟩,⟨294,295,17,17⟩,⟨296,315,5,59⟩,⟨316,323,5,61⟩],[],by decide +kernel,by decide +kernel⟩

private def gap168 : StripRow :=
  ⟨168,[⟨280,293,5,55⟩,⟨296,315,5,59⟩,⟨316,325,5,61⟩,⟨326,335,5,65⟩],[294,295],by decide +kernel,by decide +kernel⟩

private def gap171 : StripRow :=
  ⟨171,[⟨285,294,7,40⟩,⟨295,310,5,58⟩,⟨311,330,5,62⟩,⟨331,341,5,64⟩],[],by decide +kernel,by decide +kernel⟩

private def gap174 : StripRow :=
  ⟨174,[⟨290,301,7,41⟩,⟨302,315,5,59⟩,⟨316,325,5,61⟩,⟨326,347,5,65⟩],[],by decide +kernel,by decide +kernel⟩

private def gap177 : StripRow :=
  ⟨177,[⟨295,310,5,58⟩,⟨311,330,5,62⟩,⟨331,342,5,64⟩,⟨343,353,5,68⟩],[],by decide +kernel,by decide +kernel⟩

private def gap183 : StripRow :=
  ⟨183,[⟨305,310,5,58⟩,⟨311,330,5,62⟩,⟨331,342,5,64⟩,⟨343,362,5,68⟩,⟨363,365,5,70⟩],[],by decide +kernel,by decide +kernel⟩

private def gap186 : StripRow :=
  ⟨186,[⟨310,325,5,61⟩,⟨326,347,5,65⟩,⟨348,359,7,49⟩,⟨360,371,5,71⟩],[],by decide +kernel,by decide +kernel⟩

private def gap189 : StripRow :=
  ⟨189,[⟨315,330,5,62⟩,⟨331,342,5,64⟩,⟨343,362,5,68⟩,⟨363,374,5,70⟩,⟨375,377,5,74⟩],[],by decide +kernel,by decide +kernel⟩

private def gap192 : StripRow :=
  ⟨192,[⟨320,329,11,29⟩,⟨330,347,5,65⟩,⟨348,359,7,49⟩,⟨360,379,5,71⟩,⟨380,383,5,73⟩],[],by decide +kernel,by decide +kernel⟩

private def gap198 : StripRow :=
  ⟨198,[⟨330,347,5,65⟩,⟨348,357,5,67⟩,⟨358,379,5,71⟩,⟨380,389,5,73⟩,⟨390,395,5,77⟩],[],by decide +kernel,by decide +kernel⟩

private def gap201 : StripRow :=
  ⟨201,[⟨335,342,5,64⟩,⟨343,362,5,68⟩,⟨363,374,5,70⟩,⟨375,394,5,74⟩,⟨395,401,7,56⟩],[],by decide +kernel,by decide +kernel⟩

private def gap204 : StripRow :=
  ⟨204,[⟨340,357,5,67⟩,⟨358,379,5,71⟩,⟨380,389,5,73⟩,⟨390,407,5,77⟩],[],by decide +kernel,by decide +kernel⟩

private def gap207 : StripRow :=
  ⟨207,[⟨345,362,5,68⟩,⟨363,374,5,70⟩,⟨375,394,5,74⟩,⟨395,406,5,76⟩,⟨407,413,5,80⟩],[],by decide +kernel,by decide +kernel⟩

private def gap213 : StripRow :=
  ⟨213,[⟨355,374,5,70⟩,⟨375,394,5,74⟩,⟨395,410,7,56⟩,⟨411,425,5,82⟩],[],by decide +kernel,by decide +kernel⟩

private def gap216 : StripRow :=
  ⟨216,[⟨360,379,5,71⟩,⟨380,389,5,73⟩,⟨390,411,5,77⟩,⟨412,421,5,79⟩,⟨422,431,5,83⟩],[],by decide +kernel,by decide +kernel⟩

private def gap219 : StripRow :=
  ⟨219,[⟨365,374,5,70⟩,⟨375,394,5,74⟩,⟨395,410,7,56⟩,⟨411,437,5,82⟩],[],by decide +kernel,by decide +kernel⟩

private def gap222 : StripRow :=
  ⟨222,[⟨370,389,5,73⟩,⟨390,411,5,77⟩,⟨412,421,5,79⟩,⟨422,443,5,83⟩],[],by decide +kernel,by decide +kernel⟩

private def gap228 : StripRow :=
  ⟨228,[⟨380,389,5,73⟩,⟨390,411,5,77⟩,⟨412,421,5,79⟩,⟨422,443,5,83⟩,⟨444,453,5,85⟩,⟨454,455,5,89⟩],[],by decide +kernel,by decide +kernel⟩

private def gap231 : StripRow :=
  ⟨231,[⟨385,406,5,76⟩,⟨407,426,5,80⟩,⟨427,438,5,82⟩,⟨439,458,5,86⟩,⟨459,461,5,88⟩],[],by decide +kernel,by decide +kernel⟩

private def gap234 : StripRow :=
  ⟨234,[⟨390,411,5,77⟩,⟨412,421,5,79⟩,⟨422,443,5,83⟩,⟨444,453,5,85⟩,⟨454,467,5,89⟩],[],by decide +kernel,by decide +kernel⟩

private def gap237 : StripRow :=
  ⟨237,[⟨395,406,5,76⟩,⟨407,426,5,80⟩,⟨427,438,5,82⟩,⟨439,458,5,86⟩,⟨459,470,5,88⟩,⟨471,473,5,94⟩],[],by decide +kernel,by decide +kernel⟩

private def gap243 : StripRow :=
  ⟨243,[⟨405,426,5,80⟩,⟨427,438,5,82⟩,⟨439,458,5,86⟩,⟨459,470,5,88⟩,⟨471,485,5,94⟩],[],by decide +kernel,by decide +kernel⟩

private def gap246 : StripRow :=
  ⟨246,[⟨410,421,5,79⟩,⟨422,443,5,83⟩,⟨444,453,5,85⟩,⟨454,475,5,89⟩,⟨476,491,5,95⟩],[],by decide +kernel,by decide +kernel⟩

private def gap249 : StripRow :=
  ⟨249,[⟨415,438,5,82⟩,⟨439,458,5,86⟩,⟨459,470,5,88⟩,⟨471,497,5,94⟩],[],by decide +kernel,by decide +kernel⟩

private def gap252 : StripRow :=
  ⟨252,[⟨420,443,5,83⟩,⟨444,453,5,85⟩,⟨454,475,5,89⟩,⟨476,503,5,95⟩],[],by decide +kernel,by decide +kernel⟩

private def gap258 : StripRow :=
  ⟨258,[⟨430,453,5,85⟩,⟨454,475,5,89⟩,⟨476,507,5,95⟩,⟨508,515,5,101⟩],[],by decide +kernel,by decide +kernel⟩

private def gap261 : StripRow :=
  ⟨261,[⟨435,458,5,86⟩,⟨459,470,5,88⟩,⟨471,502,5,94⟩,⟨503,521,5,100⟩],[],by decide +kernel,by decide +kernel⟩

private def gap264 : StripRow :=
  ⟨264,[⟨440,453,5,85⟩,⟨454,475,5,89⟩,⟨476,507,5,95⟩,⟨508,527,5,101⟩],[],by decide +kernel,by decide +kernel⟩

private def gap267 : StripRow :=
  ⟨267,[⟨445,470,5,88⟩,⟨471,502,5,94⟩,⟨503,533,5,100⟩],[],by decide +kernel,by decide +kernel⟩

private def gap273 : StripRow :=
  ⟨273,[⟨455,470,5,88⟩,⟨471,502,5,94⟩,⟨503,534,5,100⟩,⟨535,545,5,106⟩],[],by decide +kernel,by decide +kernel⟩

private def gap276 : StripRow :=
  ⟨276,[⟨460,485,5,91⟩,⟨486,517,5,97⟩,⟨518,549,5,103⟩,⟨550,551,5,109⟩],[],by decide +kernel,by decide +kernel⟩

private def gap279 : StripRow :=
  ⟨279,[⟨465,490,5,92⟩,⟨491,522,5,98⟩,⟨523,554,5,104⟩,⟨555,557,5,110⟩],[],by decide +kernel,by decide +kernel⟩

private def gap282 : StripRow :=
  ⟨282,[⟨470,491,7,67⟩,⟨492,517,5,97⟩,⟨518,549,5,103⟩,⟨550,563,5,109⟩],[],by decide +kernel,by decide +kernel⟩

private def gap288 : StripRow :=
  ⟨288,[⟨480,507,5,95⟩,⟨508,539,5,101⟩,⟨540,571,5,107⟩,⟨572,575,5,113⟩],[],by decide +kernel,by decide +kernel⟩

private def gap291 : StripRow :=
  ⟨291,[⟨485,502,5,94⟩,⟨503,534,5,100⟩,⟨535,566,5,106⟩,⟨567,581,5,112⟩],[],by decide +kernel,by decide +kernel⟩

private def gap294 : StripRow :=
  ⟨294,[⟨490,517,5,97⟩,⟨518,549,5,103⟩,⟨550,581,5,109⟩,⟨582,587,5,115⟩],[],by decide +kernel,by decide +kernel⟩

private def gap297 : StripRow :=
  ⟨297,[⟨495,522,5,98⟩,⟨523,554,5,104⟩,⟨555,586,5,110⟩,⟨587,593,5,116⟩],[],by decide +kernel,by decide +kernel⟩

private def gap303 : StripRow :=
  ⟨303,[⟨505,534,5,100⟩,⟨535,566,5,106⟩,⟨567,598,5,112⟩,⟨599,605,5,118⟩],[],by decide +kernel,by decide +kernel⟩

private def gap306 : StripRow :=
  ⟨306,[⟨510,539,5,101⟩,⟨540,571,5,107⟩,⟨572,603,5,113⟩,⟨604,611,5,119⟩],[],by decide +kernel,by decide +kernel⟩

private def gap309 : StripRow :=
  ⟨309,[⟨515,534,5,100⟩,⟨535,566,5,106⟩,⟨567,598,5,112⟩,⟨599,617,5,118⟩],[],by decide +kernel,by decide +kernel⟩

private def gap312 : StripRow :=
  ⟨312,[⟨520,549,5,103⟩,⟨550,581,5,109⟩,⟨582,613,5,115⟩,⟨614,623,5,121⟩],[],by decide +kernel,by decide +kernel⟩

private def gap318 : StripRow :=
  ⟨318,[⟨530,549,5,103⟩,⟨550,581,5,109⟩,⟨582,613,5,115⟩,⟨614,635,5,121⟩],[],by decide +kernel,by decide +kernel⟩

private def gap321 : StripRow :=
  ⟨321,[⟨535,566,5,106⟩,⟨567,598,5,112⟩,⟨599,630,5,118⟩,⟨631,641,5,124⟩],[],by decide +kernel,by decide +kernel⟩

private def gap324 : StripRow :=
  ⟨324,[⟨540,571,5,107⟩,⟨572,603,5,113⟩,⟨604,635,5,119⟩,⟨636,647,5,127⟩],[],by decide +kernel,by decide +kernel⟩

private def gap327 : StripRow :=
  ⟨327,[⟨545,566,5,106⟩,⟨567,598,5,112⟩,⟨599,630,5,118⟩,⟨631,653,5,124⟩],[],by decide +kernel,by decide +kernel⟩

private def gap333 : StripRow :=
  ⟨333,[⟨555,586,5,110⟩,⟨587,618,5,116⟩,⟨619,650,5,122⟩,⟨651,665,5,130⟩],[],by decide +kernel,by decide +kernel⟩

private def gap336 : StripRow :=
  ⟨336,[⟨560,581,5,109⟩,⟨582,613,5,115⟩,⟨614,645,5,121⟩,⟨646,671,5,127⟩],[],by decide +kernel,by decide +kernel⟩

private def gap339 : StripRow :=
  ⟨339,[⟨565,598,5,112⟩,⟨599,630,5,118⟩,⟨631,662,5,124⟩,⟨663,677,5,130⟩],[],by decide +kernel,by decide +kernel⟩

private def gap342 : StripRow :=
  ⟨342,[⟨570,603,5,113⟩,⟨604,635,5,119⟩,⟨636,677,5,127⟩,⟨678,683,5,133⟩],[],by decide +kernel,by decide +kernel⟩

private def gap348 : StripRow :=
  ⟨348,[⟨580,613,5,115⟩,⟨614,645,5,121⟩,⟨646,677,5,127⟩,⟨678,695,5,133⟩],[],by decide +kernel,by decide +kernel⟩

private def gap351 : StripRow :=
  ⟨351,[⟨585,618,5,116⟩,⟨619,650,5,122⟩,⟨651,694,5,130⟩,⟨695,701,5,136⟩],[],by decide +kernel,by decide +kernel⟩

private def gap354 : StripRow :=
  ⟨354,[⟨590,613,5,115⟩,⟨614,645,5,121⟩,⟨646,677,5,127⟩,⟨678,707,5,133⟩],[],by decide +kernel,by decide +kernel⟩

private def gap357 : StripRow :=
  ⟨357,[⟨595,630,5,118⟩,⟨631,662,5,124⟩,⟨663,694,5,130⟩,⟨695,713,5,136⟩],[],by decide +kernel,by decide +kernel⟩

private def gap363 : StripRow :=
  ⟨363,[⟨605,630,5,118⟩,⟨631,662,5,124⟩,⟨663,694,5,130⟩,⟨695,725,5,136⟩],[],by decide +kernel,by decide +kernel⟩

private def gap366 : StripRow :=
  ⟨366,[⟨610,645,5,121⟩,⟨646,677,5,127⟩,⟨678,709,5,133⟩,⟨710,731,5,139⟩],[],by decide +kernel,by decide +kernel⟩

private def gap369 : StripRow :=
  ⟨369,[⟨615,650,5,122⟩,⟨651,694,5,130⟩,⟨695,726,5,136⟩,⟨727,737,5,142⟩],[],by decide +kernel,by decide +kernel⟩

private def gap372 : StripRow :=
  ⟨372,[⟨620,645,5,121⟩,⟨646,677,5,127⟩,⟨678,709,5,133⟩,⟨710,741,5,139⟩,⟨742,743,5,145⟩],[],by decide +kernel,by decide +kernel⟩

private def gap378 : StripRow :=
  ⟨378,[⟨630,667,5,125⟩,⟨668,709,5,133⟩,⟨710,741,5,139⟩,⟨742,755,5,145⟩],[],by decide +kernel,by decide +kernel⟩

private def gap381 : StripRow :=
  ⟨381,[⟨635,662,5,124⟩,⟨663,694,5,130⟩,⟨695,726,5,136⟩,⟨727,758,5,142⟩,⟨759,761,5,148⟩],[],by decide +kernel,by decide +kernel⟩

private def gap384 : StripRow :=
  ⟨384,[⟨640,677,5,127⟩,⟨678,709,5,133⟩,⟨710,741,5,139⟩,⟨742,767,5,145⟩],[],by decide +kernel,by decide +kernel⟩

private def gap387 : StripRow :=
  ⟨387,[⟨645,682,5,128⟩,⟨683,726,5,136⟩,⟨727,758,5,142⟩,⟨759,773,5,148⟩],[],by decide +kernel,by decide +kernel⟩

private def gap393 : StripRow :=
  ⟨393,[⟨655,694,5,130⟩,⟨695,726,5,136⟩,⟨727,758,5,142⟩,⟨759,785,5,148⟩],[],by decide +kernel,by decide +kernel⟩

private def gap396 : StripRow :=
  ⟨396,[⟨660,699,5,131⟩,⟨700,741,5,139⟩,⟨742,773,5,145⟩,⟨774,791,5,151⟩],[],by decide +kernel,by decide +kernel⟩

private def gap399 : StripRow :=
  ⟨399,[⟨665,694,5,130⟩,⟨695,726,5,136⟩,⟨727,758,5,142⟩,⟨759,790,5,148⟩,⟨791,797,5,158⟩],[],by decide +kernel,by decide +kernel⟩

private def gap402 : StripRow :=
  ⟨402,[⟨670,709,5,133⟩,⟨710,741,5,139⟩,⟨742,773,5,145⟩,⟨774,803,5,151⟩],[],by decide +kernel,by decide +kernel⟩

private def gap408 : StripRow :=
  ⟨408,[⟨680,711,7,97⟩,⟨712,741,5,139⟩,⟨742,773,5,145⟩,⟨774,805,5,151⟩,⟨806,815,5,161⟩],[],by decide +kernel,by decide +kernel⟩

private def gap411 : StripRow :=
  ⟨411,[⟨685,726,5,136⟩,⟨727,758,5,142⟩,⟨759,790,5,148⟩,⟨791,821,5,158⟩],[],by decide +kernel,by decide +kernel⟩

private def gap414 : StripRow :=
  ⟨414,[⟨690,731,5,137⟩,⟨732,773,5,145⟩,⟨774,805,5,151⟩,⟨806,827,5,161⟩],[],by decide +kernel,by decide +kernel⟩

private def gap417 : StripRow :=
  ⟨417,[⟨695,726,5,136⟩,⟨727,758,5,142⟩,⟨759,790,5,148⟩,⟨791,833,5,158⟩],[],by decide +kernel,by decide +kernel⟩

private def gap423 : StripRow :=
  ⟨423,[⟨705,746,5,140⟩,⟨747,790,5,148⟩,⟨791,842,5,158⟩,⟨843,845,5,166⟩],[],by decide +kernel,by decide +kernel⟩

private def gap426 : StripRow :=
  ⟨426,[⟨710,741,5,139⟩,⟨742,773,5,145⟩,⟨774,805,5,151⟩,⟨806,851,5,161⟩],[],by decide +kernel,by decide +kernel⟩

private def gap429 : StripRow :=
  ⟨429,[⟨715,758,5,142⟩,⟨759,790,5,148⟩,⟨791,842,5,158⟩,⟨843,857,5,166⟩],[],by decide +kernel,by decide +kernel⟩

private def gap432 : StripRow :=
  ⟨432,[⟨720,763,5,143⟩,⟨764,805,5,151⟩,⟨806,859,5,161⟩,⟨860,863,5,169⟩],[],by decide +kernel,by decide +kernel⟩

private def gap438 : StripRow :=
  ⟨438,[⟨730,773,5,145⟩,⟨774,805,5,151⟩,⟨806,859,5,161⟩,⟨860,875,5,169⟩],[],by decide +kernel,by decide +kernel⟩

private def gap441 : StripRow :=
  ⟨441,[⟨735,778,5,146⟩,⟨779,822,5,154⟩,⟨823,874,5,164⟩,⟨875,881,5,172⟩],[],by decide +kernel,by decide +kernel⟩

private def gap444 : StripRow :=
  ⟨444,[⟨740,773,5,145⟩,⟨774,805,5,151⟩,⟨806,859,5,161⟩,⟨860,887,5,169⟩],[],by decide +kernel,by decide +kernel⟩

private def gap447 : StripRow :=
  ⟨447,[⟨745,790,5,148⟩,⟨791,842,5,158⟩,⟨843,886,5,166⟩,⟨887,893,5,176⟩],[],by decide +kernel,by decide +kernel⟩

private def gap453 : StripRow :=
  ⟨453,[⟨755,790,5,148⟩,⟨791,842,5,158⟩,⟨843,886,5,166⟩,⟨887,905,5,176⟩],[],by decide +kernel,by decide +kernel⟩

private def gap456 : StripRow :=
  ⟨456,[⟨760,805,5,151⟩,⟨806,859,5,161⟩,⟨860,901,5,169⟩,⟨902,911,5,179⟩],[],by decide +kernel,by decide +kernel⟩

private def gap459 : StripRow :=
  ⟨459,[⟨765,810,5,152⟩,⟨811,854,5,160⟩,⟨855,906,5,170⟩,⟨907,917,5,178⟩],[],by decide +kernel,by decide +kernel⟩

private def gap462 : StripRow :=
  ⟨462,[⟨770,805,5,151⟩,⟨806,859,5,161⟩,⟨860,901,5,169⟩,⟨902,923,5,179⟩],[],by decide +kernel,by decide +kernel⟩

private def gap468 : StripRow :=
  ⟨468,[⟨780,827,5,155⟩,⟨828,869,5,163⟩,⟨870,923,5,173⟩,⟨924,935,5,181⟩],[],by decide +kernel,by decide +kernel⟩

private def gap471 : StripRow :=
  ⟨471,[⟨785,822,5,154⟩,⟨823,874,5,164⟩,⟨875,918,5,172⟩,⟨919,941,5,182⟩],[],by decide +kernel,by decide +kernel⟩

private def gap474 : StripRow :=
  ⟨474,[⟨790,837,5,157⟩,⟨838,891,5,167⟩,⟨892,933,5,175⟩,⟨934,947,5,185⟩],[],by decide +kernel,by decide +kernel⟩

private def gap477 : StripRow :=
  ⟨477,[⟨795,842,5,158⟩,⟨843,886,5,166⟩,⟨887,938,5,176⟩,⟨939,953,5,184⟩],[],by decide +kernel,by decide +kernel⟩

private def gap483 : StripRow :=
  ⟨483,[⟨805,854,5,160⟩,⟨855,906,5,170⟩,⟨907,950,5,178⟩,⟨951,965,5,190⟩],[],by decide +kernel,by decide +kernel⟩

private def gap486 : StripRow :=
  ⟨486,[⟨810,859,5,161⟩,⟨860,901,5,169⟩,⟨902,955,5,179⟩,⟨956,971,5,191⟩],[],by decide +kernel,by decide +kernel⟩

private def gap489 : StripRow :=
  ⟨489,[⟨815,854,5,160⟩,⟨855,906,5,170⟩,⟨907,950,5,178⟩,⟨951,977,5,190⟩],[],by decide +kernel,by decide +kernel⟩

private def gap492 : StripRow :=
  ⟨492,[⟨820,869,5,163⟩,⟨870,923,5,173⟩,⟨924,965,5,181⟩,⟨966,983,5,193⟩],[],by decide +kernel,by decide +kernel⟩

private def gap498 : StripRow :=
  ⟨498,[⟨830,869,5,163⟩,⟨870,923,5,173⟩,⟨924,965,5,181⟩,⟨966,995,5,193⟩],[],by decide +kernel,by decide +kernel⟩

private def gap501 : StripRow :=
  ⟨501,[⟨835,886,5,166⟩,⟨887,938,5,176⟩,⟨939,982,5,184⟩,⟨983,1001,5,196⟩],[],by decide +kernel,by decide +kernel⟩

private def gap504 : StripRow :=
  ⟨504,[⟨840,891,5,167⟩,⟨892,933,5,175⟩,⟨934,987,5,185⟩,⟨988,1007,5,197⟩],[],by decide +kernel,by decide +kernel⟩

private def gap507 : StripRow :=
  ⟨507,[⟨845,886,5,166⟩,⟨887,938,5,176⟩,⟨939,982,5,184⟩,⟨983,1013,5,196⟩],[],by decide +kernel,by decide +kernel⟩

private def gap513 : StripRow :=
  ⟨513,[⟨855,906,5,170⟩,⟨907,950,5,178⟩,⟨951,1014,5,190⟩,⟨1015,1025,5,202⟩],[],by decide +kernel,by decide +kernel⟩

private def gap516 : StripRow :=
  ⟨516,[⟨860,901,5,169⟩,⟨902,955,5,179⟩,⟨956,1019,5,191⟩,⟨1020,1031,5,203⟩],[],by decide +kernel,by decide +kernel⟩

private def gap519 : StripRow :=
  ⟨519,[⟨865,918,5,172⟩,⟨919,970,5,182⟩,⟨971,1034,5,194⟩,⟨1035,1037,5,206⟩],[],by decide +kernel,by decide +kernel⟩

private def gap522 : StripRow :=
  ⟨522,[⟨870,923,5,173⟩,⟨924,965,5,181⟩,⟨966,1029,5,193⟩,⟨1030,1043,5,205⟩],[],by decide +kernel,by decide +kernel⟩

private def gap528 : StripRow :=
  ⟨528,[⟨880,933,5,175⟩,⟨934,987,5,185⟩,⟨988,1051,5,197⟩,⟨1052,1055,5,209⟩],[],by decide +kernel,by decide +kernel⟩

private def gap531 : StripRow :=
  ⟨531,[⟨885,938,5,176⟩,⟨939,982,5,184⟩,⟨983,1046,5,196⟩,⟨1047,1061,5,208⟩],[],by decide +kernel,by decide +kernel⟩

private def gap534 : StripRow :=
  ⟨534,[⟨890,933,5,175⟩,⟨934,987,5,185⟩,⟨988,1051,5,197⟩,⟨1052,1067,5,209⟩],[],by decide +kernel,by decide +kernel⟩

private def gap537 : StripRow :=
  ⟨537,[⟨895,950,5,178⟩,⟨951,1014,5,190⟩,⟨1015,1073,5,202⟩],[],by decide +kernel,by decide +kernel⟩

private def gap543 : StripRow :=
  ⟨543,[⟨905,950,5,178⟩,⟨951,1014,5,190⟩,⟨1015,1078,5,202⟩,⟨1079,1085,5,214⟩],[],by decide +kernel,by decide +kernel⟩

private def gap546 : StripRow :=
  ⟨546,[⟨910,965,5,181⟩,⟨966,1029,5,193⟩,⟨1030,1091,5,205⟩],[],by decide +kernel,by decide +kernel⟩

private def gap549 : StripRow :=
  ⟨549,[⟨915,970,5,182⟩,⟨971,1034,5,194⟩,⟨1035,1097,5,206⟩],[],by decide +kernel,by decide +kernel⟩

private def gap552 : StripRow :=
  ⟨552,[⟨920,965,5,181⟩,⟨966,1029,5,193⟩,⟨1030,1093,5,205⟩,⟨1094,1103,5,217⟩],[],by decide +kernel,by decide +kernel⟩

private def gap558 : StripRow :=
  ⟨558,[⟨930,987,5,185⟩,⟨988,1051,5,197⟩,⟨1052,1115,5,209⟩],[],by decide +kernel,by decide +kernel⟩

private def gap561 : StripRow :=
  ⟨561,[⟨935,982,5,184⟩,⟨983,1046,5,196⟩,⟨1047,1110,5,208⟩,⟨1111,1121,5,220⟩],[],by decide +kernel,by decide +kernel⟩

private def gap564 : StripRow :=
  ⟨564,[⟨940,997,5,187⟩,⟨998,1061,5,199⟩,⟨1062,1125,5,211⟩,⟨1126,1127,5,223⟩],[],by decide +kernel,by decide +kernel⟩

private def gap567 : StripRow :=
  ⟨567,[⟨945,1002,5,188⟩,⟨1003,1066,5,200⟩,⟨1067,1130,5,212⟩,⟨1131,1133,5,226⟩],[],by decide +kernel,by decide +kernel⟩

private def gap573 : StripRow :=
  ⟨573,[⟨955,1014,5,190⟩,⟨1015,1078,5,202⟩,⟨1079,1142,5,214⟩,⟨1143,1145,5,226⟩],[],by decide +kernel,by decide +kernel⟩

private def gap576 : StripRow :=
  ⟨576,[⟨960,1019,5,191⟩,⟨1020,1083,5,203⟩,⟨1084,1147,5,215⟩,⟨1148,1151,5,229⟩],[],by decide +kernel,by decide +kernel⟩

private def gap579 : StripRow :=
  ⟨579,[⟨965,1014,5,190⟩,⟨1015,1078,5,202⟩,⟨1079,1142,5,214⟩,⟨1143,1157,5,226⟩],[],by decide +kernel,by decide +kernel⟩

private def gap582 : StripRow :=
  ⟨582,[⟨970,1029,5,193⟩,⟨1030,1093,5,205⟩,⟨1094,1157,5,217⟩,⟨1158,1163,5,229⟩],[],by decide +kernel,by decide +kernel⟩

private def gap588 : StripRow :=
  ⟨588,[⟨980,1029,5,193⟩,⟨1030,1093,5,205⟩,⟨1094,1157,5,217⟩,⟨1158,1175,5,229⟩],[],by decide +kernel,by decide +kernel⟩

private def gap591 : StripRow :=
  ⟨591,[⟨985,1046,5,196⟩,⟨1047,1110,5,208⟩,⟨1111,1174,5,220⟩,⟨1175,1181,5,232⟩],[],by decide +kernel,by decide +kernel⟩

private def gap594 : StripRow :=
  ⟨594,[⟨990,1051,5,197⟩,⟨1052,1115,5,209⟩,⟨1116,1187,5,223⟩],[],by decide +kernel,by decide +kernel⟩

private def gap597 : StripRow :=
  ⟨597,[⟨995,1046,5,196⟩,⟨1047,1110,5,208⟩,⟨1111,1174,5,220⟩,⟨1175,1193,5,232⟩],[],by decide +kernel,by decide +kernel⟩

private def gap603 : StripRow :=
  ⟨603,[⟨1005,1066,5,200⟩,⟨1067,1130,5,212⟩,⟨1131,1205,5,226⟩],[],by decide +kernel,by decide +kernel⟩

private def gap606 : StripRow :=
  ⟨606,[⟨1010,1061,5,199⟩,⟨1062,1125,5,211⟩,⟨1126,1189,5,223⟩,⟨1190,1211,5,235⟩],[],by decide +kernel,by decide +kernel⟩

private def gap609 : StripRow :=
  ⟨609,[⟨1015,1078,5,202⟩,⟨1079,1142,5,214⟩,⟨1143,1206,5,226⟩,⟨1207,1217,5,238⟩],[],by decide +kernel,by decide +kernel⟩

private def gap612 : StripRow :=
  ⟨612,[⟨1020,1083,5,203⟩,⟨1084,1147,5,215⟩,⟨1148,1221,5,229⟩,⟨1222,1223,5,241⟩],[],by decide +kernel,by decide +kernel⟩

private def gap618 : StripRow :=
  ⟨618,[⟨1030,1093,5,205⟩,⟨1094,1157,5,217⟩,⟨1158,1221,5,229⟩,⟨1222,1235,5,241⟩],[],by decide +kernel,by decide +kernel⟩

private def gap621 : StripRow :=
  ⟨621,[⟨1035,1098,5,206⟩,⟨1099,1162,5,218⟩,⟨1163,1238,5,232⟩,⟨1239,1241,5,244⟩],[],by decide +kernel,by decide +kernel⟩

private def gap624 : StripRow :=
  ⟨624,[⟨1040,1093,5,205⟩,⟨1094,1157,5,217⟩,⟨1158,1221,5,229⟩,⟨1222,1247,5,241⟩],[],by decide +kernel,by decide +kernel⟩

private def gap627 : StripRow :=
  ⟨627,[⟨1045,1110,5,208⟩,⟨1111,1174,5,220⟩,⟨1175,1238,5,232⟩,⟨1239,1253,5,244⟩],[],by decide +kernel,by decide +kernel⟩

private def gap633 : StripRow :=
  ⟨633,[⟨1055,1110,5,208⟩,⟨1111,1174,5,220⟩,⟨1175,1238,5,232⟩,⟨1239,1265,5,244⟩],[],by decide +kernel,by decide +kernel⟩

private def gap636 : StripRow :=
  ⟨636,[⟨1060,1125,5,211⟩,⟨1126,1189,5,223⟩,⟨1190,1253,5,235⟩,⟨1254,1271,5,247⟩],[],by decide +kernel,by decide +kernel⟩

private def gap639 : StripRow :=
  ⟨639,[⟨1065,1130,5,212⟩,⟨1131,1206,5,226⟩,⟨1207,1270,5,238⟩,⟨1271,1277,5,254⟩],[],by decide +kernel,by decide +kernel⟩

private def gap642 : StripRow :=
  ⟨642,[⟨1070,1125,5,211⟩,⟨1126,1189,5,223⟩,⟨1190,1253,5,235⟩,⟨1254,1283,5,247⟩],[],by decide +kernel,by decide +kernel⟩

private def gap648 : StripRow :=
  ⟨648,[⟨1080,1147,5,215⟩,⟨1148,1221,5,229⟩,⟨1222,1285,5,241⟩,⟨1286,1295,5,257⟩],[],by decide +kernel,by decide +kernel⟩

private def gap651 : StripRow :=
  ⟨651,[⟨1085,1142,5,214⟩,⟨1143,1206,5,226⟩,⟨1207,1270,5,238⟩,⟨1271,1301,5,254⟩],[],by decide +kernel,by decide +kernel⟩

private def gap654 : StripRow :=
  ⟨654,[⟨1090,1157,5,217⟩,⟨1158,1221,5,229⟩,⟨1222,1285,5,241⟩,⟨1286,1307,5,257⟩],[],by decide +kernel,by decide +kernel⟩

private def gap657 : StripRow :=
  ⟨657,[⟨1095,1162,5,218⟩,⟨1163,1238,5,232⟩,⟨1239,1302,5,244⟩,⟨1303,1313,5,260⟩],[],by decide +kernel,by decide +kernel⟩

private def gap663 : StripRow :=
  ⟨663,[⟨1105,1174,5,220⟩,⟨1175,1238,5,232⟩,⟨1239,1302,5,244⟩,⟨1303,1325,5,260⟩],[],by decide +kernel,by decide +kernel⟩

private def gap666 : StripRow :=
  ⟨666,[⟨1110,1179,5,221⟩,⟨1180,1253,5,235⟩,⟨1254,1317,5,247⟩,⟨1318,1331,5,263⟩],[],by decide +kernel,by decide +kernel⟩

private def gap669 : StripRow :=
  ⟨669,[⟨1115,1174,5,220⟩,⟨1175,1238,5,232⟩,⟨1239,1302,5,244⟩,⟨1303,1337,5,260⟩],[],by decide +kernel,by decide +kernel⟩

private def gap672 : StripRow :=
  ⟨672,[⟨1120,1189,5,223⟩,⟨1190,1253,5,235⟩,⟨1254,1317,5,247⟩,⟨1318,1343,5,263⟩],[],by decide +kernel,by decide +kernel⟩

private def gap678 : StripRow :=
  ⟨678,[⟨1130,1189,5,223⟩,⟨1190,1253,5,235⟩,⟨1254,1317,5,247⟩,⟨1318,1355,5,263⟩],[],by decide +kernel,by decide +kernel⟩

private def gap681 : StripRow :=
  ⟨681,[⟨1135,1206,5,226⟩,⟨1207,1270,5,238⟩,⟨1271,1354,5,254⟩,⟨1355,1361,5,268⟩],[],by decide +kernel,by decide +kernel⟩

private def gap684 : StripRow :=
  ⟨684,[⟨1140,1211,5,227⟩,⟨1212,1285,5,241⟩,⟨1286,1367,5,257⟩],[],by decide +kernel,by decide +kernel⟩

private def gap687 : StripRow :=
  ⟨687,[⟨1145,1206,5,226⟩,⟨1207,1270,5,238⟩,⟨1271,1354,5,254⟩,⟨1355,1373,5,268⟩],[],by decide +kernel,by decide +kernel⟩

private def gap693 : StripRow :=
  ⟨693,[⟨1155,1226,5,230⟩,⟨1227,1302,5,244⟩,⟨1303,1385,5,260⟩],[],by decide +kernel,by decide +kernel⟩

private def gap696 : StripRow :=
  ⟨696,[⟨1160,1221,5,229⟩,⟨1222,1285,5,241⟩,⟨1286,1371,5,257⟩,⟨1372,1391,5,271⟩],[],by decide +kernel,by decide +kernel⟩

private def gap699 : StripRow :=
  ⟨699,[⟨1165,1238,5,232⟩,⟨1239,1302,5,244⟩,⟨1303,1386,5,260⟩,⟨1387,1397,5,274⟩],[],by decide +kernel,by decide +kernel⟩

set_option maxRecDepth 100000 in
def family5 : Family :=
  ⟨⟨5,3,700⟩,[gap6,gap9,gap12,gap18,gap21,gap24,gap27,gap33,gap36,gap39,
    gap42,gap48,gap51,gap54,gap57,gap63,gap66,gap69,gap72,gap78,
    gap81,gap84,gap87,gap93,gap96,gap99,gap102,gap108,gap111,gap114,
    gap117,gap123,gap126,gap129,gap132,gap138,gap141,gap144,gap147,gap153,
    gap156,gap159,gap162,gap168,gap171,gap174,gap177,gap183,gap186,gap189,
    gap192,gap198,gap201,gap204,gap207,gap213,gap216,gap219,gap222,gap228,
    gap231,gap234,gap237,gap243,gap246,gap249,gap252,gap258,gap261,gap264,
    gap267,gap273,gap276,gap279,gap282,gap288,gap291,gap294,gap297,gap303,
    gap306,gap309,gap312,gap318,gap321,gap324,gap327,gap333,gap336,gap339,
    gap342,gap348,gap351,gap354,gap357,gap363,gap366,gap369,gap372,gap378,
    gap381,gap384,gap387,gap393,gap396,gap399,gap402,gap408,gap411,gap414,
    gap417,gap423,gap426,gap429,gap432,gap438,gap441,gap444,gap447,gap453,
    gap456,gap459,gap462,gap468,gap471,gap474,gap477,gap483,gap486,gap489,
    gap492,gap498,gap501,gap504,gap507,gap513,gap516,gap519,gap522,gap528,
    gap531,gap534,gap537,gap543,gap546,gap549,gap552,gap558,gap561,gap564,
    gap567,gap573,gap576,gap579,gap582,gap588,gap591,gap594,gap597,gap603,
    gap606,gap609,gap612,gap618,gap621,gap624,gap627,gap633,gap636,gap639,
    gap642,gap648,gap651,gap654,gap657,gap663,gap666,gap669,gap672,gap678,
    gap681,gap684,gap687,gap693,gap696,gap699],by decide +kernel⟩

end EricksonAdjacent

namespace EricksonAdjacent

open EricksonInterior

private def gap15 : StripRow :=
  ⟨15,[],[25,26,27,28,29],by decide +kernel,by decide +kernel⟩

private def gap30 : StripRow :=
  ⟨30,[],[50,51,52,53,54,55,56,57,58,59],by decide +kernel,by decide +kernel⟩

private def gap45 : StripRow :=
  ⟨45,[],[75,76,77,78,79,80,81,82,83,84,85,86,87,88,89],by decide +kernel,by decide +kernel⟩

private def gap60 : StripRow :=
  ⟨60,[],[100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119],by decide +kernel,by decide +kernel⟩

private def gap75 : StripRow :=
  ⟨75,[],[125,126,127,128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,
    149],by decide +kernel,by decide +kernel⟩

private def gap90 : StripRow :=
  ⟨90,[⟨162,169,7,23⟩],[150,151,152,153,154,155,156,157,158,159,160,161,170,171,172,173,174,175,176,177,178,179],by decide +kernel,by decide +kernel⟩

private def gap120 : StripRow :=
  ⟨120,[⟨204,213,7,29⟩,⟨218,227,7,31⟩],[200,201,202,203,214,215,216,217,228,229,230,231,232,233,234,235,236,237,238,239],by decide +kernel,by decide +kernel⟩

private def gap135 : StripRow :=
  ⟨135,[⟨239,250,7,34⟩,⟨267,269,7,38⟩],[225,226,227,228,229,230,231,232,233,234,235,236,237,238,251,252,253,254,255,256,257,258,259,260,
    261,262,263,264,265,266],by decide +kernel,by decide +kernel⟩

private def gap150 : StripRow :=
  ⟨150,[⟨254,261,11,23⟩,⟨262,271,7,37⟩,⟨288,299,7,41⟩],[250,251,252,253,272,273,274,275,276,277,278,279,280,281,282,283,284,285,286,287],by decide +kernel,by decide +kernel⟩

private def gap165 : StripRow :=
  ⟨165,[⟨275,278,17,16⟩,⟨305,310,19,16⟩,⟨311,322,7,44⟩,⟨323,329,7,46⟩],[279,280,281,282,283,284,285,286,287,288,289,290,291,292,293,294,295,296,297,298,299,300,301,302,
    303,304],by decide +kernel,by decide +kernel⟩

private def gap180 : StripRow :=
  ⟨180,[⟨300,301,7,41⟩,⟨302,315,7,43⟩,⟨320,329,11,29⟩,⟨330,345,7,47⟩,⟨346,359,7,49⟩],[316,317,318,319],by decide +kernel,by decide +kernel⟩

private def gap195 : StripRow :=
  ⟨195,[⟨325,338,7,46⟩,⟨353,362,11,32⟩,⟨365,382,7,52⟩,⟨383,386,11,34⟩],[339,340,341,342,343,344,345,346,347,348,349,350,351,352,363,364,387,388,389],by decide +kernel,by decide +kernel⟩

private def gap225 : StripRow :=
  ⟨225,[⟨375,386,11,34⟩,⟨393,410,7,56⟩,⟨411,426,7,58⟩,⟨427,430,11,38⟩,⟨435,449,7,62⟩],[387,388,389,390,391,392,431,432,433,434],by decide +kernel,by decide +kernel⟩

private def gap240 : StripRow :=
  ⟨240,[⟨408,419,11,37⟩,⟨420,433,7,59⟩,⟨434,447,7,61⟩,⟨452,465,11,41⟩,⟨470,479,7,67⟩],[400,401,402,403,404,405,406,407,448,449,450,451,466,467,468,469],by decide +kernel,by decide +kernel⟩

private def gap255 : StripRow :=
  ⟨255,[⟨425,426,7,58⟩,⟨435,454,7,62⟩,⟨455,470,7,64⟩,⟨477,498,7,68⟩,⟨499,506,13,38⟩,⟨507,509,11,46⟩],[427,428,429,430,431,432,433,434,471,472,473,474,475,476],by decide +kernel,by decide +kernel⟩

private def gap270 : StripRow :=
  ⟨270,[⟨452,465,11,41⟩,⟨470,491,7,67⟩,⟨492,493,13,37⟩,⟨494,503,17,29⟩,⟨504,521,7,71⟩,⟨522,535,7,73⟩,
    ⟨536,539,13,41⟩],[450,451,466,467,468,469],by decide +kernel,by decide +kernel⟩

private def gap285 : StripRow :=
  ⟨285,[⟨477,498,7,68⟩,⟨499,502,31,16⟩,⟨507,522,11,46⟩,⟨523,542,7,74⟩,⟨543,558,7,76⟩],[475,476,503,504,505,506,559,560,561,562,563,564,565,566,567,568,569],by decide +kernel,by decide +kernel⟩

private def gap300 : StripRow :=
  ⟨300,[⟨500,521,7,71⟩,⟨522,535,7,73⟩,⟨536,547,13,41⟩,⟨548,565,7,77⟩,⟨566,579,7,79⟩,⟨582,599,7,83⟩],[580,581],by decide +kernel,by decide +kernel⟩

private def gap330 : StripRow :=
  ⟨330,[⟨550,565,7,77⟩,⟨566,579,7,79⟩,⟨582,609,7,83⟩,⟨612,627,13,47⟩,⟨628,653,7,89⟩,⟨654,659,7,91⟩],[580,581,610,611],by decide +kernel,by decide +kernel⟩

private def gap345 : StripRow :=
  ⟨345,[⟨575,602,7,82⟩,⟨603,630,7,86⟩,⟨631,646,7,88⟩,⟨647,674,7,92⟩,⟨675,689,7,94⟩],[],by decide +kernel,by decide +kernel⟩

private def gap360 : StripRow :=
  ⟨360,[⟨600,609,7,83⟩,⟨612,627,13,47⟩,⟨628,653,7,89⟩,⟨654,669,11,59⟩,⟨670,677,23,29⟩,⟨678,691,11,61⟩,
    ⟨692,711,7,97⟩,⟨712,719,7,101⟩],[610,611],by decide +kernel,by decide +kernel⟩

private def gap375 : StripRow :=
  ⟨375,[⟨625,646,7,88⟩,⟨647,674,7,92⟩,⟨675,690,7,94⟩,⟨691,718,7,98⟩,⟨723,734,19,38⟩,⟨735,749,7,104⟩],[719,720,721,722],by decide +kernel,by decide +kernel⟩

private def gap390 : StripRow :=
  ⟨390,[⟨650,667,7,91⟩,⟨668,677,23,29⟩,⟨678,691,11,61⟩,⟨692,711,7,97⟩,⟨712,741,7,101⟩,⟨742,759,11,67⟩,
    ⟨760,779,7,107⟩],[],by decide +kernel,by decide +kernel⟩

private def gap405 : StripRow :=
  ⟨405,[⟨675,690,7,94⟩,⟨691,718,7,98⟩,⟨719,726,11,64⟩,⟨727,734,19,38⟩,⟨735,762,7,104⟩,⟨763,778,7,106⟩,
    ⟨785,809,7,112⟩],[779,780,781,782,783,784],by decide +kernel,by decide +kernel⟩

private def gap435 : StripRow :=
  ⟨435,[⟨725,726,11,64⟩,⟨729,762,7,104⟩,⟨763,778,7,106⟩,⟨783,798,17,46⟩,⟨799,822,7,112⟩,⟨823,850,7,116⟩,
    ⟨851,866,7,118⟩,⟨867,869,7,122⟩],[727,728,779,780,781,782],by decide +kernel,by decide +kernel⟩

private def gap450 : StripRow :=
  ⟨450,[⟨750,785,7,107⟩,⟨786,805,11,71⟩,⟨806,829,7,113⟩,⟨830,831,19,43⟩,⟨834,873,7,119⟩,⟨874,895,11,79⟩,
    ⟨896,899,7,127⟩],[832,833],by decide +kernel,by decide +kernel⟩

private def gap465 : StripRow :=
  ⟨465,[⟨775,778,7,106⟩,⟨783,798,17,46⟩,⟨799,822,7,112⟩,⟨823,850,7,116⟩,⟨851,866,7,118⟩,⟨867,894,7,122⟩,
    ⟨895,910,7,124⟩,⟨911,929,7,128⟩],[779,780,781,782],by decide +kernel,by decide +kernel⟩

private def gap480 : StripRow :=
  ⟨480,[⟨800,829,7,113⟩,⟨830,831,19,43⟩,⟨834,873,7,119⟩,⟨874,895,11,79⟩,⟨896,931,7,127⟩,⟨932,959,7,133⟩],[832,833],by decide +kernel,by decide +kernel⟩

private def gap495 : StripRow :=
  ⟨495,[⟨825,850,7,116⟩,⟨851,866,7,118⟩,⟨867,894,7,122⟩,⟨895,910,7,124⟩,⟨911,938,7,128⟩,⟨939,982,7,134⟩,
    ⟨983,989,7,136⟩],[],by decide +kernel,by decide +kernel⟩

private def gap510 : StripRow :=
  ⟨510,[⟨850,887,7,121⟩,⟨888,895,11,79⟩,⟨896,931,7,127⟩,⟨932,975,7,133⟩,⟨976,1019,7,139⟩],[],by decide +kernel,by decide +kernel⟩

private def gap540 : StripRow :=
  ⟨540,[⟨900,931,7,127⟩,⟨932,975,7,133⟩,⟨976,1019,7,139⟩,⟨1020,1049,7,143⟩,⟨1050,1079,7,149⟩],[],by decide +kernel,by decide +kernel⟩

private def gap555 : StripRow :=
  ⟨555,[⟨925,938,7,128⟩,⟨939,982,7,134⟩,⟨983,998,7,136⟩,⟨999,1042,7,142⟩,⟨1043,1086,7,148⟩,⟨1087,1109,7,154⟩],[],by decide +kernel,by decide +kernel⟩

private def gap570 : StripRow :=
  ⟨570,[⟨950,975,7,133⟩,⟨976,1019,7,139⟩,⟨1020,1049,7,143⟩,⟨1050,1093,7,149⟩,⟨1094,1107,7,151⟩,⟨1108,1139,7,157⟩],[],by decide +kernel,by decide +kernel⟩

private def gap585 : StripRow :=
  ⟨585,[⟨975,998,7,136⟩,⟨999,1042,7,142⟩,⟨1043,1086,7,148⟩,⟨1087,1130,7,154⟩,⟨1131,1158,7,158⟩,⟨1159,1169,7,164⟩],[],by decide +kernel,by decide +kernel⟩

private def gap600 : StripRow :=
  ⟨600,[⟨1000,1019,7,139⟩,⟨1020,1049,7,143⟩,⟨1050,1093,7,149⟩,⟨1094,1107,7,151⟩,⟨1108,1151,7,157⟩,⟨1152,1195,7,163⟩,
    ⟨1196,1199,7,169⟩],[],by decide +kernel,by decide +kernel⟩

private def gap615 : StripRow :=
  ⟨615,[⟨1025,1070,7,146⟩,⟨1071,1114,7,152⟩,⟨1115,1158,7,158⟩,⟨1159,1202,7,164⟩,⟨1203,1218,7,166⟩,⟨1219,1229,7,172⟩],[],by decide +kernel,by decide +kernel⟩

private def gap645 : StripRow :=
  ⟨645,[⟨1075,1114,7,152⟩,⟨1115,1158,7,158⟩,⟨1159,1202,7,164⟩,⟨1203,1226,13,92⟩,⟨1227,1262,7,172⟩,⟨1263,1289,7,178⟩],[],by decide +kernel,by decide +kernel⟩

private def gap660 : StripRow :=
  ⟨660,[⟨1100,1151,7,157⟩,⟨1152,1195,7,163⟩,⟨1196,1239,7,169⟩,⟨1240,1269,7,173⟩,⟨1270,1319,7,181⟩],[],by decide +kernel,by decide +kernel⟩

private def gap675 : StripRow :=
  ⟨675,[⟨1125,1158,7,158⟩,⟨1159,1202,7,164⟩,⟨1203,1226,13,92⟩,⟨1227,1262,7,172⟩,⟨1263,1306,7,178⟩,⟨1307,1349,7,184⟩],[],by decide +kernel,by decide +kernel⟩

private def gap690 : StripRow :=
  ⟨690,[⟨1150,1195,7,163⟩,⟨1196,1239,7,169⟩,⟨1240,1269,7,173⟩,⟨1270,1327,7,181⟩,⟨1328,1371,7,187⟩,⟨1372,1379,7,193⟩],[],by decide +kernel,by decide +kernel⟩

private def gap705 : StripRow :=
  ⟨705,[⟨1175,1218,7,166⟩,⟨1219,1262,7,172⟩,⟨1263,1306,7,178⟩,⟨1307,1350,7,184⟩,⟨1351,1378,7,188⟩,⟨1379,1409,7,196⟩],[],by decide +kernel,by decide +kernel⟩

private def gap720 : StripRow :=
  ⟨720,[⟨1200,1239,7,169⟩,⟨1240,1269,7,173⟩,⟨1270,1327,7,181⟩,⟨1328,1371,7,187⟩,⟨1372,1415,7,193⟩,⟨1416,1439,7,199⟩],[],by decide +kernel,by decide +kernel⟩

private def gap750 : StripRow :=
  ⟨750,[⟨1250,1281,11,113⟩,⟨1282,1327,7,181⟩,⟨1328,1371,7,187⟩,⟨1372,1415,7,193⟩,⟨1416,1459,7,199⟩,⟨1460,1489,7,203⟩,
    ⟨1490,1499,7,211⟩],[],by decide +kernel,by decide +kernel⟩

private def gap765 : StripRow :=
  ⟨765,[⟨1275,1334,7,182⟩,⟨1335,1378,7,188⟩,⟨1379,1438,7,196⟩,⟨1439,1482,7,202⟩,⟨1483,1526,7,208⟩,⟨1527,1529,7,218⟩],[],by decide +kernel,by decide +kernel⟩

private def gap780 : StripRow :=
  ⟨780,[⟨1300,1327,7,181⟩,⟨1328,1371,7,187⟩,⟨1372,1415,7,193⟩,⟨1416,1459,7,199⟩,⟨1460,1489,7,203⟩,⟨1490,1547,7,211⟩,
    ⟨1548,1559,7,221⟩],[],by decide +kernel,by decide +kernel⟩

private def gap795 : StripRow :=
  ⟨795,[⟨1325,1378,7,188⟩,⟨1379,1438,7,196⟩,⟨1439,1482,7,202⟩,⟨1483,1526,7,208⟩,⟨1527,1589,7,218⟩],[],by decide +kernel,by decide +kernel⟩

private def gap810 : StripRow :=
  ⟨810,[⟨1350,1401,7,191⟩,⟨1402,1459,7,199⟩,⟨1460,1489,7,203⟩,⟨1490,1547,7,211⟩,⟨1548,1619,7,221⟩],[],by decide +kernel,by decide +kernel⟩

private def gap825 : StripRow :=
  ⟨825,[⟨1375,1438,7,196⟩,⟨1439,1482,7,202⟩,⟨1483,1526,7,208⟩,⟨1527,1598,7,218⟩,⟨1599,1649,7,226⟩],[],by decide +kernel,by decide +kernel⟩

private def gap855 : StripRow :=
  ⟨855,[⟨1425,1482,7,202⟩,⟨1483,1526,7,208⟩,⟨1527,1598,7,218⟩,⟨1599,1658,7,226⟩,⟨1659,1709,7,236⟩],[],by decide +kernel,by decide +kernel⟩

private def gap870 : StripRow :=
  ⟨870,[⟨1450,1489,7,203⟩,⟨1490,1547,7,211⟩,⟨1548,1621,7,221⟩,⟨1622,1679,7,229⟩,⟨1680,1739,7,239⟩],[],by decide +kernel,by decide +kernel⟩

private def gap885 : StripRow :=
  ⟨885,[⟨1475,1526,7,208⟩,⟨1527,1598,7,218⟩,⟨1599,1658,7,226⟩,⟨1659,1730,7,236⟩,⟨1731,1769,7,244⟩],[],by decide +kernel,by decide +kernel⟩

private def gap900 : StripRow :=
  ⟨900,[⟨1500,1547,7,211⟩,⟨1548,1621,7,221⟩,⟨1622,1679,7,229⟩,⟨1680,1753,7,239⟩,⟨1754,1799,7,247⟩],[],by decide +kernel,by decide +kernel⟩

private def gap915 : StripRow :=
  ⟨915,[⟨1525,1570,7,214⟩,⟨1571,1642,7,224⟩,⟨1643,1702,7,232⟩,⟨1703,1774,7,242⟩,⟨1775,1818,7,248⟩,⟨1819,1829,7,256⟩],[],by decide +kernel,by decide +kernel⟩

private def gap930 : StripRow :=
  ⟨930,[⟨1550,1621,7,221⟩,⟨1622,1679,7,229⟩,⟨1680,1753,7,239⟩,⟨1754,1811,7,247⟩,⟨1812,1859,7,257⟩],[],by decide +kernel,by decide +kernel⟩

private def gap960 : StripRow :=
  ⟨960,[⟨1600,1665,7,227⟩,⟨1666,1711,11,151⟩,⟨1712,1767,7,241⟩,⟨1768,1841,7,251⟩,⟨1842,1919,7,263⟩],[],by decide +kernel,by decide +kernel⟩

private def gap975 : StripRow :=
  ⟨975,[⟨1625,1702,7,232⟩,⟨1703,1774,7,242⟩,⟨1775,1818,7,248⟩,⟨1819,1878,7,256⟩,⟨1879,1949,7,268⟩],[],by decide +kernel,by decide +kernel⟩

private def gap990 : StripRow :=
  ⟨990,[⟨1650,1709,7,233⟩,⟨1710,1767,7,241⟩,⟨1768,1841,7,251⟩,⟨1842,1929,7,263⟩,⟨1930,1979,7,271⟩],[],by decide +kernel,by decide +kernel⟩

private def gap1005 : StripRow :=
  ⟨1005,[⟨1675,1746,7,238⟩,⟨1747,1818,7,248⟩,⟨1819,1878,7,256⟩,⟨1879,1966,7,268⟩,⟨1967,2009,7,278⟩],[],by decide +kernel,by decide +kernel⟩

private def gap1020 : StripRow :=
  ⟨1020,[⟨1700,1767,7,241⟩,⟨1768,1841,7,251⟩,⟨1842,1929,7,263⟩,⟨1930,1987,7,271⟩,⟨1988,2039,7,283⟩],[],by decide +kernel,by decide +kernel⟩

private def gap1035 : StripRow :=
  ⟨1035,[⟨1725,1790,7,244⟩,⟨1791,1862,7,254⟩,⟨1863,1950,7,266⟩,⟨1951,2038,7,278⟩,⟨2039,2069,7,286⟩],[],by decide +kernel,by decide +kernel⟩

private def gap1065 : StripRow :=
  ⟨1065,[⟨1775,1818,7,248⟩,⟨1819,1878,7,256⟩,⟨1879,1966,7,268⟩,⟨1967,2038,7,278⟩,⟨2039,2098,7,286⟩,⟨2099,2129,7,298⟩],[],by decide +kernel,by decide +kernel⟩

private def gap1080 : StripRow :=
  ⟨1080,[⟨1800,1885,7,257⟩,⟨1886,1973,7,269⟩,⟨1974,2061,7,281⟩,⟨2062,2149,7,293⟩,⟨2150,2159,7,307⟩],[],by decide +kernel,by decide +kernel⟩

private def gap1095 : StripRow :=
  ⟨1095,[⟨1825,1878,7,256⟩,⟨1879,1966,7,268⟩,⟨1967,2038,7,278⟩,⟨2039,2098,7,286⟩,⟨2099,2186,7,298⟩,⟨2187,2189,7,308⟩],[],by decide +kernel,by decide +kernel⟩

private def gap1110 : StripRow :=
  ⟨1110,[⟨1850,1929,7,263⟩,⟨1930,1987,7,271⟩,⟨1988,2075,7,283⟩,⟨2076,2149,7,293⟩,⟨2150,2219,7,307⟩],[],by decide +kernel,by decide +kernel⟩

private def gap1125 : StripRow :=
  ⟨1125,[⟨1875,1950,7,266⟩,⟨1951,2038,7,278⟩,⟨2039,2098,7,286⟩,⟨2099,2186,7,298⟩,⟨2187,2249,7,308⟩],[],by decide +kernel,by decide +kernel⟩

private def gap1140 : StripRow :=
  ⟨1140,[⟨1900,1987,7,271⟩,⟨1988,2075,7,283⟩,⟨2076,2149,7,293⟩,⟨2150,2251,7,307⟩,⟨2252,2279,7,319⟩],[],by decide +kernel,by decide +kernel⟩

private def gap1170 : StripRow :=
  ⟨1170,[⟨1950,2031,7,277⟩,⟨2032,2119,7,289⟩,⟨2120,2207,7,301⟩,⟨2208,2295,7,313⟩,⟨2296,2339,7,323⟩],[],by decide +kernel,by decide +kernel⟩

private def gap1185 : StripRow :=
  ⟨1185,[⟨1975,2038,7,278⟩,⟨2039,2098,7,286⟩,⟨2099,2186,7,298⟩,⟨2187,2258,7,308⟩,⟨2259,2362,7,322⟩,⟨2363,2369,7,334⟩],[],by decide +kernel,by decide +kernel⟩

private def gap1200 : StripRow :=
  ⟨1200,[⟨2000,2075,7,283⟩,⟨2076,2149,7,293⟩,⟨2150,2251,7,307⟩,⟨2252,2339,7,319⟩,⟨2340,2399,7,331⟩],[],by decide +kernel,by decide +kernel⟩

private def gap1215 : StripRow :=
  ⟨1215,[⟨2025,2098,7,286⟩,⟨2099,2186,7,298⟩,⟨2187,2258,7,308⟩,⟨2259,2362,7,322⟩,⟨2363,2429,7,334⟩],[],by decide +kernel,by decide +kernel⟩

private def gap1230 : StripRow :=
  ⟨1230,[⟨2050,2119,7,289⟩,⟨2120,2207,7,301⟩,⟨2208,2295,7,313⟩,⟨2296,2369,7,323⟩,⟨2370,2459,7,337⟩],[],by decide +kernel,by decide +kernel⟩

private def gap1245 : StripRow :=
  ⟨1245,[⟨2075,2170,7,296⟩,⟨2171,2258,7,308⟩,⟨2259,2362,7,322⟩,⟨2363,2450,7,334⟩,⟨2451,2489,7,346⟩],[],by decide +kernel,by decide +kernel⟩

private def gap1275 : StripRow :=
  ⟨1275,[⟨2125,2214,7,302⟩,⟨2215,2318,7,316⟩,⟨2319,2406,7,328⟩,⟨2407,2478,7,338⟩,⟨2479,2549,7,352⟩],[],by decide +kernel,by decide +kernel⟩

private def gap1290 : StripRow :=
  ⟨1290,[⟨2150,2251,7,307⟩,⟨2252,2339,7,319⟩,⟨2340,2427,7,331⟩,⟨2428,2515,7,343⟩,⟨2516,2579,7,359⟩],[],by decide +kernel,by decide +kernel⟩

private def gap1305 : StripRow :=
  ⟨1305,[⟨2175,2258,7,308⟩,⟨2259,2362,7,322⟩,⟨2363,2450,7,334⟩,⟨2451,2538,7,346⟩,⟨2539,2609,7,362⟩],[],by decide +kernel,by decide +kernel⟩

private def gap1320 : StripRow :=
  ⟨1320,[⟨2200,2295,7,313⟩,⟨2296,2369,7,323⟩,⟨2370,2471,7,337⟩,⟨2472,2589,7,353⟩,⟨2590,2639,7,367⟩],[],by decide +kernel,by decide +kernel⟩

private def gap1335 : StripRow :=
  ⟨1335,[⟨2225,2318,7,316⟩,⟨2319,2406,7,328⟩,⟨2407,2478,7,338⟩,⟨2479,2582,7,352⟩,⟨2583,2669,7,368⟩],[],by decide +kernel,by decide +kernel⟩

private def gap1350 : StripRow :=
  ⟨1350,[⟨2250,2339,7,319⟩,⟨2340,2427,7,331⟩,⟨2428,2515,7,343⟩,⟨2516,2633,7,359⟩,⟨2634,2699,7,373⟩],[],by decide +kernel,by decide +kernel⟩

private def gap1380 : StripRow :=
  ⟨1380,[⟨2300,2369,7,323⟩,⟨2370,2471,7,337⟩,⟨2472,2589,7,353⟩,⟨2590,2691,7,367⟩,⟨2692,2759,7,383⟩],[],by decide +kernel,by decide +kernel⟩

private def gap1395 : StripRow :=
  ⟨1395,[⟨2325,2434,7,332⟩,⟨2435,2538,7,346⟩,⟨2539,2654,7,362⟩,⟨2655,2758,7,376⟩,⟨2759,2789,7,394⟩],[],by decide +kernel,by decide +kernel⟩

private def gap1410 : StripRow :=
  ⟨1410,[⟨2350,2427,7,331⟩,⟨2428,2515,7,343⟩,⟨2516,2633,7,359⟩,⟨2634,2735,7,373⟩,⟨2736,2819,7,389⟩],[],by decide +kernel,by decide +kernel⟩

private def gap1425 : StripRow :=
  ⟨1425,[⟨2375,2478,7,338⟩,⟨2479,2582,7,352⟩,⟨2583,2698,7,368⟩,⟨2699,2802,7,382⟩,⟨2803,2849,7,398⟩],[],by decide +kernel,by decide +kernel⟩

private def gap1440 : StripRow :=
  ⟨1440,[⟨2400,2501,7,341⟩,⟨2502,2589,7,353⟩,⟨2590,2691,7,367⟩,⟨2692,2809,7,383⟩,⟨2810,2879,7,401⟩],[],by decide +kernel,by decide +kernel⟩

private def gap1455 : StripRow :=
  ⟨1455,[⟨2425,2538,7,346⟩,⟨2539,2654,7,362⟩,⟨2655,2758,7,376⟩,⟨2759,2890,7,394⟩,⟨2891,2909,7,412⟩],[],by decide +kernel,by decide +kernel⟩

private def gap1485 : StripRow :=
  ⟨1485,[⟨2475,2582,7,352⟩,⟨2583,2698,7,368⟩,⟨2699,2802,7,382⟩,⟨2803,2918,7,398⟩,⟨2919,2969,7,416⟩],[],by decide +kernel,by decide +kernel⟩

private def gap1500 : StripRow :=
  ⟨1500,[⟨2500,2589,7,353⟩,⟨2590,2691,7,367⟩,⟨2692,2809,7,383⟩,⟨2810,2941,7,401⟩,⟨2942,2999,7,419⟩],[],by decide +kernel,by decide +kernel⟩

private def gap1515 : StripRow :=
  ⟨1515,[⟨2525,2626,7,358⟩,⟨2627,2742,7,374⟩,⟨2743,2846,7,388⟩,⟨2847,2978,7,406⟩,⟨2979,3029,7,424⟩],[],by decide +kernel,by decide +kernel⟩

private def gap1530 : StripRow :=
  ⟨1530,[⟨2550,2647,7,361⟩,⟨2648,2765,7,377⟩,⟨2766,2867,7,391⟩,⟨2868,2999,7,409⟩,⟨3000,3059,7,427⟩],[],by decide +kernel,by decide +kernel⟩

private def gap1545 : StripRow :=
  ⟨1545,[⟨2575,2670,7,364⟩,⟨2671,2758,7,376⟩,⟨2759,2890,7,394⟩,⟨2891,3022,7,412⟩,⟨3023,3089,7,428⟩],[],by decide +kernel,by decide +kernel⟩

private def gap1560 : StripRow :=
  ⟨1560,[⟨2600,2721,7,371⟩,⟨2722,2809,7,383⟩,⟨2810,2941,7,401⟩,⟨2942,3073,7,419⟩,⟨3074,3119,7,439⟩],[],by decide +kernel,by decide +kernel⟩

private def gap1590 : StripRow :=
  ⟨1590,[⟨2650,2765,7,377⟩,⟨2766,2867,7,391⟩,⟨2868,2999,7,409⟩,⟨3000,3131,7,427⟩,⟨3132,3179,7,443⟩],[],by decide +kernel,by decide +kernel⟩

private def gap1605 : StripRow :=
  ⟨1605,[⟨2675,2802,7,382⟩,⟨2803,2918,7,398⟩,⟨2919,3050,7,416⟩,⟨3051,3182,7,434⟩,⟨3183,3209,7,454⟩],[],by decide +kernel,by decide +kernel⟩

private def gap1620 : StripRow :=
  ⟨1620,[⟨2700,2809,7,383⟩,⟨2810,2941,7,401⟩,⟨2942,3073,7,419⟩,⟨3074,3219,7,439⟩,⟨3220,3239,7,457⟩],[],by decide +kernel,by decide +kernel⟩

private def gap1635 : StripRow :=
  ⟨1635,[⟨2725,2846,7,388⟩,⟨2847,2978,7,406⟩,⟨2979,3110,7,424⟩,⟨3111,3242,7,442⟩,⟨3243,3269,7,458⟩],[],by decide +kernel,by decide +kernel⟩

private def gap1650 : StripRow :=
  ⟨1650,[⟨2750,2867,7,391⟩,⟨2868,2999,7,409⟩,⟨3000,3131,7,427⟩,⟨3132,3249,7,443⟩,⟨3250,3299,7,463⟩],[],by decide +kernel,by decide +kernel⟩

private def gap1665 : StripRow :=
  ⟨1665,[⟨2775,2890,7,394⟩,⟨2891,3022,7,412⟩,⟨3023,3138,7,428⟩,⟨3139,3286,7,448⟩,⟨3287,3329,7,466⟩],[],by decide +kernel,by decide +kernel⟩

private def gap1695 : StripRow :=
  ⟨1695,[⟨2825,2918,7,398⟩,⟨2919,3050,7,416⟩,⟨3051,3182,7,434⟩,⟨3183,3330,7,454⟩,⟨3331,3389,7,472⟩],[],by decide +kernel,by decide +kernel⟩

private def gap1710 : StripRow :=
  ⟨1710,[⟨2850,2985,7,407⟩,⟨2986,3087,7,421⟩,⟨3088,3219,7,439⟩,⟨3220,3351,7,457⟩,⟨3352,3419,7,473⟩],[],by decide +kernel,by decide +kernel⟩

private def gap1725 : StripRow :=
  ⟨1725,[⟨2875,2978,7,406⟩,⟨2979,3110,7,424⟩,⟨3111,3242,7,442⟩,⟨3243,3358,7,458⟩,⟨3359,3449,7,478⟩],[],by decide +kernel,by decide +kernel⟩

private def gap1740 : StripRow :=
  ⟨1740,[⟨2900,3029,7,413⟩,⟨3030,3161,7,431⟩,⟨3162,3307,7,451⟩,⟨3308,3439,7,469⟩,⟨3440,3479,7,491⟩],[],by decide +kernel,by decide +kernel⟩

private def gap1755 : StripRow :=
  ⟨1755,[⟨2925,3050,7,416⟩,⟨3051,3182,7,434⟩,⟨3183,3330,7,454⟩,⟨3331,3462,7,472⟩,⟨3463,3509,7,494⟩],[],by decide +kernel,by decide +kernel⟩

private def gap1770 : StripRow :=
  ⟨1770,[⟨2950,3087,7,421⟩,⟨3088,3219,7,439⟩,⟨3220,3351,7,457⟩,⟨3352,3469,7,473⟩,⟨3470,3539,7,493⟩],[],by decide +kernel,by decide +kernel⟩

private def gap1800 : StripRow :=
  ⟨1800,[⟨3000,3131,7,427⟩,⟨3132,3249,7,443⟩,⟨3250,3395,7,463⟩,⟨3396,3527,7,481⟩,⟨3528,3599,7,503⟩],[],by decide +kernel,by decide +kernel⟩

private def gap1815 : StripRow :=
  ⟨1815,[⟨3025,3138,7,428⟩,⟨3139,3286,7,448⟩,⟨3287,3418,7,466⟩,⟨3419,3578,7,488⟩,⟨3579,3629,7,508⟩],[],by decide +kernel,by decide +kernel⟩

private def gap1830 : StripRow :=
  ⟨1830,[⟨3050,3175,7,433⟩,⟨3176,3307,7,451⟩,⟨3308,3439,7,469⟩,⟨3440,3601,7,491⟩,⟨3602,3659,7,511⟩],[],by decide +kernel,by decide +kernel⟩

private def gap1845 : StripRow :=
  ⟨1845,[⟨3075,3198,7,436⟩,⟨3199,3330,7,454⟩,⟨3331,3462,7,472⟩,⟨3463,3622,7,494⟩,⟨3623,3689,7,514⟩],[],by decide +kernel,by decide +kernel⟩

private def gap1860 : StripRow :=
  ⟨1860,[⟨3100,3219,7,439⟩,⟨3220,3351,7,457⟩,⟨3352,3469,7,473⟩,⟨3470,3615,7,493⟩,⟨3616,3719,7,511⟩],[],by decide +kernel,by decide +kernel⟩

private def gap1875 : StripRow :=
  ⟨1875,[⟨3125,3270,7,446⟩,⟨3271,3418,7,466⟩,⟨3419,3578,7,488⟩,⟨3579,3726,7,508⟩,⟨3727,3749,7,532⟩],[],by decide +kernel,by decide +kernel⟩

private def gap1905 : StripRow :=
  ⟨1905,[⟨3175,3314,7,452⟩,⟨3315,3462,7,472⟩,⟨3463,3622,7,494⟩,⟨3623,3770,7,514⟩,⟨3771,3809,7,538⟩],[],by decide +kernel,by decide +kernel⟩

private def gap1920 : StripRow :=
  ⟨1920,[⟨3200,3351,7,457⟩,⟨3352,3469,7,473⟩,⟨3470,3615,7,493⟩,⟨3616,3747,7,511⟩,⟨3748,3839,7,533⟩],[],by decide +kernel,by decide +kernel⟩

private def gap1935 : StripRow :=
  ⟨1935,[⟨3225,3358,7,458⟩,⟨3359,3506,7,478⟩,⟨3507,3638,7,496⟩,⟨3639,3798,7,518⟩,⟨3799,3869,7,542⟩],[],by decide +kernel,by decide +kernel⟩

private def gap1950 : StripRow :=
  ⟨1950,[⟨3250,3395,7,463⟩,⟨3396,3527,7,481⟩,⟨3528,3689,7,503⟩,⟨3690,3865,7,527⟩,⟨3866,3899,7,551⟩],[],by decide +kernel,by decide +kernel⟩

private def gap1965 : StripRow :=
  ⟨1965,[⟨3275,3418,7,466⟩,⟨3419,3578,7,488⟩,⟨3579,3726,7,508⟩,⟨3727,3902,7,532⟩,⟨3903,3929,7,556⟩],[],by decide +kernel,by decide +kernel⟩

private def gap1980 : StripRow :=
  ⟨1980,[⟨3300,3439,7,469⟩,⟨3440,3601,7,491⟩,⟨3602,3747,7,511⟩,⟨3748,3909,7,533⟩,⟨3910,3959,7,557⟩],[],by decide +kernel,by decide +kernel⟩

private def gap2010 : StripRow :=
  ⟨2010,[⟨3350,3469,7,473⟩,⟨3470,3615,7,493⟩,⟨3616,3747,7,511⟩,⟨3748,3909,7,533⟩,⟨3910,4019,7,557⟩],[],by decide +kernel,by decide +kernel⟩

private def gap2025 : StripRow :=
  ⟨2025,[⟨3375,3534,7,482⟩,⟨3535,3682,7,502⟩,⟨3683,3858,7,526⟩,⟨3859,4018,7,548⟩,⟨4019,4049,7,574⟩],[],by decide +kernel,by decide +kernel⟩

private def gap2040 : StripRow :=
  ⟨2040,[⟨3400,3527,7,481⟩,⟨3528,3689,7,503⟩,⟨3690,3865,7,527⟩,⟨3866,4041,7,551⟩,⟨4042,4079,7,577⟩],[],by decide +kernel,by decide +kernel⟩

private def gap2055 : StripRow :=
  ⟨2055,[⟨3425,3578,7,488⟩,⟨3579,3726,7,508⟩,⟨3727,3902,7,532⟩,⟨3903,4078,7,556⟩,⟨4079,4109,7,578⟩],[],by decide +kernel,by decide +kernel⟩

private def gap2070 : StripRow :=
  ⟨2070,[⟨3450,3601,7,491⟩,⟨3602,3747,7,511⟩,⟨3748,3909,7,533⟩,⟨3910,4085,7,557⟩,⟨4086,4139,7,583⟩],[],by decide +kernel,by decide +kernel⟩

private def gap2085 : StripRow :=
  ⟨2085,[⟨3475,3638,7,496⟩,⟨3639,3798,7,518⟩,⟨3799,3974,7,542⟩,⟨3975,4150,7,566⟩,⟨4151,4169,7,592⟩],[],by decide +kernel,by decide +kernel⟩

private def gap2115 : StripRow :=
  ⟨2115,[⟨3525,3682,7,502⟩,⟨3683,3858,7,526⟩,⟨3859,4018,7,548⟩,⟨4019,4210,7,574⟩,⟨4211,4229,7,598⟩],[],by decide +kernel,by decide +kernel⟩

private def gap2130 : StripRow :=
  ⟨2130,[⟨3550,3689,7,503⟩,⟨3690,3865,7,527⟩,⟨3866,4041,7,551⟩,⟨4042,4231,7,577⟩,⟨4232,4259,7,601⟩],[],by decide +kernel,by decide +kernel⟩

private def gap2145 : StripRow :=
  ⟨2145,[⟨3575,3726,7,508⟩,⟨3727,3902,7,532⟩,⟨3903,4078,7,556⟩,⟨4079,4238,7,578⟩,⟨4239,4289,7,604⟩],[],by decide +kernel,by decide +kernel⟩

private def gap2160 : StripRow :=
  ⟨2160,[⟨3600,3747,7,511⟩,⟨3748,3909,7,533⟩,⟨3910,4085,7,557⟩,⟨4086,4275,7,583⟩,⟨4276,4319,7,607⟩],[],by decide +kernel,by decide +kernel⟩

private def gap2175 : StripRow :=
  ⟨2175,[⟨3625,3770,7,514⟩,⟨3771,3946,7,538⟩,⟨3947,4122,7,562⟩,⟨4123,4298,7,586⟩,⟨4299,4349,7,614⟩],[],by decide +kernel,by decide +kernel⟩

private def gap2190 : StripRow :=
  ⟨2190,[⟨3650,3821,7,521⟩,⟨3822,3967,7,541⟩,⟨3968,4129,7,563⟩,⟨4130,4319,7,589⟩,⟨4320,4379,7,617⟩],[],by decide +kernel,by decide +kernel⟩

private def gap2220 : StripRow :=
  ⟨2220,[⟨3700,3865,7,527⟩,⟨3866,4041,7,551⟩,⟨4042,4231,7,577⟩,⟨4232,4407,7,601⟩,⟨4408,4439,7,629⟩],[],by decide +kernel,by decide +kernel⟩

private def gap2235 : StripRow :=
  ⟨2235,[⟨3725,3902,7,532⟩,⟨3903,4078,7,556⟩,⟨4079,4238,7,578⟩,⟨4239,4430,7,604⟩,⟨4431,4469,7,632⟩],[],by decide +kernel,by decide +kernel⟩

private def gap2250 : StripRow :=
  ⟨2250,[⟨3750,3909,7,533⟩,⟨3910,4085,7,557⟩,⟨4086,4275,7,583⟩,⟨4276,4451,7,607⟩,⟨4452,4499,7,631⟩],[],by decide +kernel,by decide +kernel⟩

private def gap2265 : StripRow :=
  ⟨2265,[⟨3775,3946,7,538⟩,⟨3947,4122,7,562⟩,⟨4123,4298,7,586⟩,⟨4299,4502,7,614⟩,⟨4503,4529,7,638⟩],[],by decide +kernel,by decide +kernel⟩

private def gap2280 : StripRow :=
  ⟨2280,[⟨3800,3967,7,541⟩,⟨3968,4129,7,563⟩,⟨4130,4319,7,589⟩,⟨4320,4525,7,617⟩,⟨4526,4559,7,643⟩],[],by decide +kernel,by decide +kernel⟩

private def gap2295 : StripRow :=
  ⟨2295,[⟨3825,3990,7,544⟩,⟨3991,4166,7,568⟩,⟨4167,4342,7,592⟩,⟨4343,4518,7,616⟩,⟨4519,4589,7,644⟩],[],by decide +kernel,by decide +kernel⟩

private def gap2325 : StripRow :=
  ⟨2325,[⟨3875,4018,7,548⟩,⟨4019,4210,7,574⟩,⟨4211,4386,7,598⟩,⟨4387,4590,7,626⟩,⟨4591,4649,7,652⟩],[],by decide +kernel,by decide +kernel⟩

private def gap2340 : StripRow :=
  ⟨2340,[⟨3900,4085,7,557⟩,⟨4086,4275,7,583⟩,⟨4276,4451,7,607⟩,⟨4452,4627,7,631⟩,⟨4628,4679,7,661⟩],[],by decide +kernel,by decide +kernel⟩

private def gap2355 : StripRow :=
  ⟨2355,[⟨3925,4078,7,556⟩,⟨4079,4238,7,578⟩,⟨4239,4430,7,604⟩,⟨4431,4634,7,632⟩,⟨4635,4709,7,662⟩],[],by decide +kernel,by decide +kernel⟩

private def gap2370 : StripRow :=
  ⟨2370,[⟨3950,4129,7,563⟩,⟨4130,4319,7,589⟩,⟨4320,4525,7,617⟩,⟨4526,4715,7,643⟩,⟨4716,4739,7,673⟩],[],by decide +kernel,by decide +kernel⟩

private def gap2385 : StripRow :=
  ⟨2385,[⟨3975,4150,7,566⟩,⟨4151,4342,7,592⟩,⟨4343,4518,7,616⟩,⟨4519,4722,7,644⟩,⟨4723,4769,7,674⟩],[],by decide +kernel,by decide +kernel⟩

private def gap2400 : StripRow :=
  ⟨2400,[⟨4000,4187,7,571⟩,⟨4188,4349,7,593⟩,⟨4350,4539,7,619⟩,⟨4540,4745,7,647⟩,⟨4746,4799,7,677⟩],[],by decide +kernel,by decide +kernel⟩

private def gap2430 : StripRow :=
  ⟨2430,[⟨4050,4231,7,577⟩,⟨4232,4407,7,601⟩,⟨4408,4613,7,629⟩,⟨4614,4833,7,659⟩,⟨4834,4859,7,689⟩],[],by decide +kernel,by decide +kernel⟩

private def gap2445 : StripRow :=
  ⟨2445,[⟨4075,4238,7,578⟩,⟨4239,4430,7,604⟩,⟨4431,4634,7,632⟩,⟨4635,4854,7,662⟩,⟨4855,4889,7,692⟩],[],by decide +kernel,by decide +kernel⟩

private def gap2460 : StripRow :=
  ⟨2460,[⟨4100,4275,7,583⟩,⟨4276,4451,7,607⟩,⟨4452,4627,7,631⟩,⟨4628,4847,7,661⟩,⟨4848,4919,7,691⟩],[],by decide +kernel,by decide +kernel⟩

private def gap2475 : StripRow :=
  ⟨2475,[⟨4125,4298,7,586⟩,⟨4299,4502,7,614⟩,⟨4503,4678,7,638⟩,⟨4679,4898,7,668⟩,⟨4899,4949,7,698⟩],[],by decide +kernel,by decide +kernel⟩

private def gap2490 : StripRow :=
  ⟨2490,[⟨4150,4319,7,589⟩,⟨4320,4525,7,617⟩,⟨4526,4715,7,643⟩,⟨4716,4935,7,673⟩,⟨4936,4979,7,703⟩],[],by decide +kernel,by decide +kernel⟩

private def gap2505 : StripRow :=
  ⟨2505,[⟨4175,4370,7,596⟩,⟨4371,4562,7,622⟩,⟨4563,4738,7,646⟩,⟨4739,4958,7,676⟩,⟨4959,5009,7,706⟩],[],by decide +kernel,by decide +kernel⟩

private def gap2535 : StripRow :=
  ⟨2535,[⟨4225,4414,7,602⟩,⟨4415,4606,7,628⟩,⟨4607,4826,7,658⟩,⟨4827,5046,7,688⟩,⟨5047,5069,7,718⟩],[],by decide +kernel,by decide +kernel⟩

set_option maxRecDepth 100000 in
def family7 : Family :=
  ⟨⟨7,15,2548⟩,[gap15,gap30,gap45,gap60,gap75,gap90,gap120,gap135,gap150,gap165,
    gap180,gap195,gap225,gap240,gap255,gap270,gap285,gap300,gap330,gap345,
    gap360,gap375,gap390,gap405,gap435,gap450,gap465,gap480,gap495,gap510,
    gap540,gap555,gap570,gap585,gap600,gap615,gap645,gap660,gap675,gap690,
    gap705,gap720,gap750,gap765,gap780,gap795,gap810,gap825,gap855,gap870,
    gap885,gap900,gap915,gap930,gap960,gap975,gap990,gap1005,gap1020,gap1035,
    gap1065,gap1080,gap1095,gap1110,gap1125,gap1140,gap1170,gap1185,gap1200,gap1215,
    gap1230,gap1245,gap1275,gap1290,gap1305,gap1320,gap1335,gap1350,gap1380,gap1395,
    gap1410,gap1425,gap1440,gap1455,gap1485,gap1500,gap1515,gap1530,gap1545,gap1560,
    gap1590,gap1605,gap1620,gap1635,gap1650,gap1665,gap1695,gap1710,gap1725,gap1740,
    gap1755,gap1770,gap1800,gap1815,gap1830,gap1845,gap1860,gap1875,gap1905,gap1920,
    gap1935,gap1950,gap1965,gap1980,gap2010,gap2025,gap2040,gap2055,gap2070,gap2085,
    gap2115,gap2130,gap2145,gap2160,gap2175,gap2190,gap2220,gap2235,gap2250,gap2265,
    gap2280,gap2295,gap2325,gap2340,gap2355,gap2370,gap2385,gap2400,gap2430,gap2445,
    gap2460,gap2475,gap2490,gap2505,gap2535],by decide +kernel⟩

end EricksonAdjacent

namespace EricksonAdjacent

open EricksonInterior

private def gap105 : StripRow :=
  ⟨105,[⟨177,182,11,16⟩,⟨209,209,13,16⟩],[175,176,183,184,185,186,187,188,189,190,191,192,193,194,195,196,197,198,199,200,201,202,203,204,
    205,206,207,208],by decide +kernel,by decide +kernel⟩

private def gap210 : StripRow :=
  ⟨210,[⟨378,387,13,29⟩,⟨392,399,17,23⟩,⟨404,413,13,31⟩,⟨414,419,11,37⟩],[350,351,352,353,354,355,356,357,358,359,360,361,362,363,364,365,366,367,368,369,370,371,372,373,
    374,375,376,377,388,389,390,391,400,401,402,403],by decide +kernel,by decide +kernel⟩

private def gap315 : StripRow :=
  ⟨315,[⟨573,590,11,52⟩,⟨593,598,37,16⟩,⟨599,614,13,46⟩,⟨615,618,19,32⟩],[525,526,527,528,529,530,531,532,533,534,535,536,537,538,539,540,541,542,543,544,545,546,547,548,
    549,550,551,552,553,554,555,556,557,558,559,560,561,562,563,564,565,566,567,568,569,570,571,572,
    591,592,619,620,621,622,623,624,625,626,627,628,629],by decide +kernel,by decide +kernel⟩

private def gap420 : StripRow :=
  ⟨420,[⟨700,711,17,41⟩,⟨714,721,31,23⟩,⟨732,745,17,43⟩,⟨746,759,11,67⟩,⟨768,787,13,59⟩,⟨788,805,11,71⟩,
    ⟨806,827,11,73⟩,⟨828,831,19,43⟩],[712,713,722,723,724,725,726,727,728,729,730,731,760,761,762,763,764,765,766,767,832,833,834,835,
    836,837,838,839],by decide +kernel,by decide +kernel⟩

private def gap525 : StripRow :=
  ⟨525,[⟨875,890,19,46⟩,⟨891,906,13,68⟩,⟨907,930,11,82⟩,⟨947,974,11,86⟩,⟨975,998,11,88⟩,⟨999,1014,13,76⟩,
    ⟨1015,1042,11,92⟩,⟨1043,1049,11,94⟩],[931,932,933,934,935,936,937,938,939,940,941,942,943,944,945,946],by decide +kernel,by decide +kernel⟩

private def gap630 : StripRow :=
  ⟨630,[⟨1050,1053,13,79⟩,⟨1068,1099,11,97⟩,⟨1100,1107,13,83⟩,⟨1112,1145,11,101⟩,⟨1146,1167,11,103⟩,⟨1168,1187,13,89⟩,
    ⟨1188,1213,11,107⟩,⟨1214,1235,11,109⟩,⟨1244,1259,11,113⟩],[1054,1055,1056,1057,1058,1059,1060,1061,1062,1063,1064,1065,1066,1067,1108,1109,1110,1111,1236,1237,1238,1239,1240,1241,
    1242,1243],by decide +kernel,by decide +kernel⟩

private def gap735 : StripRow :=
  ⟨735,[⟨1225,1254,13,94⟩,⟨1259,1282,17,74⟩,⟨1283,1314,11,116⟩,⟨1315,1338,11,118⟩,⟨1339,1354,23,58⟩,⟨1355,1386,13,104⟩,
    ⟨1387,1414,13,106⟩,⟨1415,1450,11,128⟩,⟨1451,1469,19,76⟩],[1255,1256,1257,1258],by decide +kernel,by decide +kernel⟩

private def gap840 : StripRow :=
  ⟨840,[⟨1400,1439,11,127⟩,⟨1440,1453,13,109⟩,⟨1454,1485,11,131⟩,⟨1486,1507,13,113⟩,⟨1508,1553,11,137⟩,⟨1554,1575,11,139⟩,
    ⟨1576,1621,11,143⟩,⟨1640,1679,11,149⟩],[1622,1623,1624,1625,1626,1627,1628,1629,1630,1631,1632,1633,1634,1635,1636,1637,1638,1639],by decide +kernel,by decide +kernel⟩

private def gap945 : StripRow :=
  ⟨945,[⟨1575,1610,11,142⟩,⟨1611,1654,11,146⟩,⟨1655,1678,11,148⟩,⟨1679,1722,11,152⟩,⟨1723,1726,23,74⟩,⟨1739,1790,11,158⟩,
    ⟨1791,1818,19,94⟩,⟨1819,1858,11,164⟩,⟨1859,1889,13,142⟩],[1727,1728,1729,1730,1731,1732,1733,1734,1735,1736,1737,1738],by decide +kernel,by decide +kernel⟩

private def gap1050 : StripRow :=
  ⟨1050,[⟨1750,1779,11,157⟩,⟨1780,1789,29,61⟩,⟨1790,1827,13,137⟩,⟨1828,1855,17,107⟩,⟨1856,1893,11,167⟩,⟨1894,1915,11,169⟩,
    ⟨1916,1961,11,173⟩,⟨1962,1991,19,103⟩,⟨1992,2051,11,181⟩,⟨2052,2093,13,157⟩,⟨2094,2099,11,187⟩],[],by decide +kernel,by decide +kernel⟩

private def gap1260 : StripRow :=
  ⟨1260,[⟨2100,2119,11,187⟩,⟨2120,2173,13,163⟩,⟨2174,2233,11,197⟩,⟨2234,2271,17,131⟩,⟨2272,2307,13,173⟩,⟨2308,2369,11,209⟩,
    ⟨2370,2413,13,181⟩,⟨2414,2455,19,127⟩,⟨2456,2519,11,223⟩],[],by decide +kernel,by decide +kernel⟩

private def gap1365 : StripRow :=
  ⟨1365,[⟨2275,2334,11,206⟩,⟨2335,2402,11,212⟩,⟨2403,2470,11,218⟩,⟨2471,2474,23,106⟩,⟨2483,2530,17,146⟩,⟨2531,2566,17,148⟩,
    ⟨2567,2630,11,232⟩,⟨2631,2674,11,236⟩,⟨2675,2729,11,242⟩],[2475,2476,2477,2478,2479,2480,2481,2482],by decide +kernel,by decide +kernel⟩

private def gap1470 : StripRow :=
  ⟨1470,[⟨2450,2505,11,221⟩,⟨2506,2573,11,227⟩,⟨2574,2641,11,233⟩,⟨2642,2709,11,239⟩,⟨2710,2731,11,241⟩,⟨2732,2799,11,247⟩,
    ⟨2800,2867,11,253⟩,⟨2868,2913,11,257⟩,⟨2914,2939,11,263⟩],[],by decide +kernel,by decide +kernel⟩

private def gap1575 : StripRow :=
  ⟨1575,[⟨2625,2674,11,236⟩,⟨2675,2742,11,242⟩,⟨2743,2810,11,248⟩,⟨2811,2878,11,254⟩,⟨2879,2906,13,218⟩,⟨2907,2970,11,262⟩,
    ⟨2971,3038,11,268⟩,⟨3039,3106,11,274⟩,⟨3107,3149,11,278⟩],[],by decide +kernel,by decide +kernel⟩

private def gap1680 : StripRow :=
  ⟨1680,[⟨2800,2867,11,253⟩,⟨2868,2913,11,257⟩,⟨2914,2981,11,263⟩,⟨2982,3071,11,271⟩,⟨3072,3139,11,277⟩,⟨3140,3213,13,241⟩,
    ⟨3214,3293,13,247⟩,⟨3294,3359,11,299⟩],[],by decide +kernel,by decide +kernel⟩

private def gap1785 : StripRow :=
  ⟨1785,[⟨2975,3038,11,268⟩,⟨3039,3106,11,274⟩,⟨3107,3150,11,278⟩,⟨3151,3242,11,286⟩,⟨3243,3310,11,292⟩,⟨3311,3386,13,254⟩,
    ⟨3387,3446,11,304⟩,⟨3447,3494,13,262⟩,⟨3495,3569,11,316⟩],[],by decide +kernel,by decide +kernel⟩

private def gap1890 : StripRow :=
  ⟨1890,[⟨3150,3207,11,283⟩,⟨3208,3275,11,289⟩,⟨3276,3347,13,251⟩,⟨3348,3427,13,257⟩,⟨3428,3525,11,311⟩,⟨3526,3615,11,319⟩,
    ⟨3616,3693,13,277⟩,⟨3694,3773,13,283⟩,⟨3774,3779,11,341⟩],[],by decide +kernel,by decide +kernel⟩

private def gap1995 : StripRow :=
  ⟨1995,[⟨3325,3422,11,302⟩,⟨3423,3494,13,262⟩,⟨3495,3582,11,316⟩,⟨3583,3654,13,274⟩,⟨3655,3762,11,332⟩,⟨3763,3830,11,338⟩,
    ⟨3831,3922,11,346⟩,⟨3923,3989,11,356⟩],[],by decide +kernel,by decide +kernel⟩

private def gap2100 : StripRow :=
  ⟨2100,[⟨3500,3593,11,317⟩,⟨3594,3661,11,323⟩,⟨3662,3751,11,331⟩,⟨3752,3865,11,341⟩,⟨3866,3955,11,349⟩,⟨3956,4069,11,359⟩,
    ⟨4070,4159,11,367⟩,⟨4160,4199,11,377⟩],[],by decide +kernel,by decide +kernel⟩

private def gap2205 : StripRow :=
  ⟨2205,[⟨3675,3786,11,334⟩,⟨3787,3898,11,344⟩,⟨3899,3990,11,352⟩,⟨3991,4102,11,362⟩,⟨4103,4186,13,314⟩,⟨4187,4262,11,376⟩,
    ⟨4263,4374,11,386⟩,⟨4375,4409,11,394⟩],[],by decide +kernel,by decide +kernel⟩

private def gap2415 : StripRow :=
  ⟨2415,[⟨4025,4102,11,362⟩,⟨4103,4186,13,314⟩,⟨4187,4262,11,376⟩,⟨4263,4374,11,386⟩,⟨4375,4466,11,394⟩,⟨4467,4578,11,404⟩,
    ⟨4579,4714,11,416⟩,⟨4715,4829,11,428⟩],[],by decide +kernel,by decide +kernel⟩

private def gap2520 : StripRow :=
  ⟨2520,[⟨4200,4307,13,323⟩,⟨4308,4431,11,391⟩,⟨4432,4545,11,401⟩,⟨4546,4653,13,349⟩,⟨4654,4771,11,421⟩,⟨4772,4907,11,433⟩,
    ⟨4908,5027,13,377⟩,⟨5028,5039,11,457⟩],[],by decide +kernel,by decide +kernel⟩

private def gap2625 : StripRow :=
  ⟨2625,[⟨4375,4466,11,394⟩,⟨4467,4578,11,404⟩,⟨4579,4714,11,416⟩,⟨4715,4850,11,428⟩,⟨4851,4942,11,436⟩,⟨4943,5054,11,446⟩,
    ⟨5055,5190,11,458⟩,⟨5191,5249,13,398⟩],[],by decide +kernel,by decide +kernel⟩

private def gap2730 : StripRow :=
  ⟨2730,[⟨4550,4635,11,409⟩,⟨4636,4771,11,421⟩,⟨4772,4907,11,433⟩,⟨4908,5021,11,443⟩,⟨5022,5111,11,451⟩,⟨5112,5247,11,463⟩,
    ⟨5248,5361,11,473⟩,⟨5362,5459,11,487⟩],[],by decide +kernel,by decide +kernel⟩

private def gap2835 : StripRow :=
  ⟨2835,[⟨4725,4850,11,428⟩,⟨4851,4942,11,436⟩,⟨4943,5054,11,446⟩,⟨5055,5190,11,458⟩,⟨5191,5306,13,398⟩,⟨5307,5462,11,482⟩,
    ⟨5463,5622,11,496⟩,⟨5623,5669,11,508⟩],[],by decide +kernel,by decide +kernel⟩

private def gap2940 : StripRow :=
  ⟨2940,[⟨4900,5021,11,443⟩,⟨5022,5111,11,451⟩,⟨5112,5247,11,463⟩,⟨5248,5361,11,473⟩,⟨5362,5519,11,487⟩,⟨5520,5655,11,499⟩,
    ⟨5656,5773,13,433⟩,⟨5774,5879,11,523⟩],[],by decide +kernel,by decide +kernel⟩

private def gap3045 : StripRow :=
  ⟨3045,[⟨5075,5190,11,458⟩,⟨5191,5306,13,398⟩,⟨5307,5462,11,482⟩,⟨5463,5622,11,496⟩,⟨5623,5758,11,508⟩,⟨5759,5894,13,442⟩,
    ⟨5895,6026,13,452⟩,⟨6027,6089,11,544⟩],[],by decide +kernel,by decide +kernel⟩

private def gap3150 : StripRow :=
  ⟨3150,[⟨5250,5373,13,403⟩,⟨5374,5519,11,487⟩,⟨5520,5655,11,499⟩,⟨5656,5773,13,433⟩,⟨5774,5927,11,523⟩,⟨5928,6041,11,533⟩,
    ⟨6042,6199,11,547⟩,⟨6200,6299,11,563⟩],[],by decide +kernel,by decide +kernel⟩

private def gap3255 : StripRow :=
  ⟨3255,[⟨5425,5546,13,416⟩,⟨5547,5690,11,502⟩,⟨5691,5826,11,514⟩,⟨5827,5962,11,526⟩,⟨5963,6142,11,542⟩,⟨6143,6302,11,556⟩,
    ⟨6303,6482,11,572⟩,⟨6483,6509,11,586⟩],[],by decide +kernel,by decide +kernel⟩

private def gap3360 : StripRow :=
  ⟨3360,[⟨5600,5769,11,509⟩,⟨5770,5927,11,523⟩,⟨5928,6041,11,533⟩,⟨6042,6199,11,547⟩,⟨6200,6381,11,563⟩,⟨6382,6539,11,577⟩,
    ⟨6540,6719,11,593⟩],[],by decide +kernel,by decide +kernel⟩

private def gap3570 : StripRow :=
  ⟨3570,[⟨5950,6093,13,457⟩,⟨6094,6245,11,551⟩,⟨6246,6387,13,479⟩,⟨6388,6547,13,491⟩,⟨6548,6721,11,593⟩,⟨6722,6925,11,611⟩,
    ⟨6926,7129,11,629⟩,⟨7130,7139,11,647⟩],[],by decide +kernel,by decide +kernel⟩

private def gap3675 : StripRow :=
  ⟨3675,[⟨6125,6302,11,556⟩,⟨6303,6482,11,572⟩,⟨6483,6642,11,586⟩,⟨6643,6778,11,598⟩,⟨6779,6958,11,614⟩,⟨6959,7162,11,632⟩,
    ⟨7163,7322,11,646⟩,⟨7323,7349,11,664⟩],[],by decide +kernel,by decide +kernel⟩

private def gap3780 : StripRow :=
  ⟨3780,[⟨6300,6471,11,571⟩,⟨6472,6653,11,587⟩,⟨6654,6811,11,601⟩,⟨6812,7015,11,619⟩,⟨7016,7151,11,631⟩,⟨7152,7355,11,649⟩,
    ⟨7356,7559,11,667⟩],[],by decide +kernel,by decide +kernel⟩

private def gap3885 : StripRow :=
  ⟨3885,[⟨6475,6642,11,586⟩,⟨6643,6778,11,598⟩,⟨6779,6958,11,614⟩,⟨6959,7162,11,632⟩,⟨7163,7322,11,646⟩,⟨7323,7526,11,664⟩,
    ⟨7527,7730,11,682⟩,⟨7731,7769,11,698⟩],[],by decide +kernel,by decide +kernel⟩

private def gap3990 : StripRow :=
  ⟨3990,[⟨6650,6811,11,601⟩,⟨6812,7015,11,619⟩,⟨7016,7151,11,631⟩,⟨7152,7355,11,649⟩,⟨7356,7559,11,667⟩,⟨7560,7741,11,683⟩,
    ⟨7742,7967,11,703⟩,⟨7968,7979,11,719⟩],[],by decide +kernel,by decide +kernel⟩

private def gap4095 : StripRow :=
  ⟨4095,[⟨6825,6958,11,614⟩,⟨6959,7162,11,632⟩,⟨7163,7322,11,646⟩,⟨7323,7526,11,664⟩,⟨7527,7730,11,682⟩,⟨7731,7910,11,698⟩,
    ⟨7911,8138,11,718⟩,⟨8139,8189,11,736⟩],[],by decide +kernel,by decide +kernel⟩

private def gap4200 : StripRow :=
  ⟨4200,[⟨7000,7151,11,631⟩,⟨7152,7355,11,649⟩,⟨7356,7559,11,667⟩,⟨7560,7741,11,683⟩,⟨7742,7967,11,703⟩,⟨7968,8149,11,719⟩,
    ⟨8150,8375,11,739⟩,⟨8376,8399,11,761⟩],[],by decide +kernel,by decide +kernel⟩

private def gap4305 : StripRow :=
  ⟨4305,[⟨7175,7390,11,652⟩,⟨7391,7574,13,568⟩,⟨7575,7798,11,688⟩,⟨7799,8002,11,706⟩,⟨8003,8206,11,724⟩,⟨8207,8454,11,746⟩,
    ⟨8455,8609,11,766⟩],[],by decide +kernel,by decide +kernel⟩

private def gap4410 : StripRow :=
  ⟨4410,[⟨7350,7559,11,667⟩,⟨7560,7741,11,683⟩,⟨7742,7967,11,703⟩,⟨7968,8149,11,719⟩,⟨8150,8375,11,739⟩,⟨8376,8625,11,761⟩,
    ⟨8626,8819,11,781⟩],[],by decide +kernel,by decide +kernel⟩

private def gap4515 : StripRow :=
  ⟨4515,[⟨7525,7730,11,682⟩,⟨7731,7910,11,698⟩,⟨7911,8138,11,718⟩,⟨8139,8346,13,626⟩,⟨8347,8590,11,758⟩,⟨8591,8818,11,778⟩,
    ⟨8819,9022,11,796⟩,⟨9023,9029,11,818⟩],[],by decide +kernel,by decide +kernel⟩

private def gap4725 : StripRow :=
  ⟨4725,[⟨7875,8070,11,712⟩,⟨8071,8206,11,724⟩,⟨8207,8454,11,746⟩,⟨8455,8682,11,766⟩,⟨8683,8930,11,788⟩,⟨8931,9158,11,808⟩,
    ⟨9159,9430,11,832⟩,⟨9431,9449,11,856⟩],[],by decide +kernel,by decide +kernel⟩

private def gap4830 : StripRow :=
  ⟨4830,[⟨8050,8285,11,731⟩,⟨8286,8511,11,751⟩,⟨8512,8761,11,773⟩,⟨8762,8987,11,793⟩,⟨8988,9259,11,817⟩,⟨9260,9531,11,841⟩,
    ⟨9532,9659,11,863⟩],[],by decide +kernel,by decide +kernel⟩

private def gap4935 : StripRow :=
  ⟨4935,[⟨8225,8454,11,746⟩,⟨8455,8682,11,766⟩,⟨8683,8930,11,788⟩,⟨8931,9158,11,808⟩,⟨9159,9430,11,832⟩,⟨9431,9702,11,856⟩,
    ⟨9703,9869,11,878⟩],[],by decide +kernel,by decide +kernel⟩

private def gap5040 : StripRow :=
  ⟨5040,[⟨8400,8625,11,761⟩,⟨8626,8851,11,781⟩,⟨8852,9101,11,803⟩,⟨9102,9373,11,827⟩,⟨9374,9645,11,851⟩,⟨9646,9871,11,871⟩,
    ⟨9872,10079,11,893⟩],[],by decide +kernel,by decide +kernel⟩

private def gap5145 : StripRow :=
  ⟨5145,[⟨8575,8818,11,778⟩,⟨8819,9022,11,796⟩,⟨9023,9270,11,818⟩,⟨9271,9542,11,842⟩,⟨9543,9814,11,866⟩,⟨9815,10110,11,892⟩,
    ⟨10111,10289,11,916⟩],[],by decide +kernel,by decide +kernel⟩

private def gap5250 : StripRow :=
  ⟨5250,[⟨8750,8987,11,793⟩,⟨8988,9259,11,817⟩,⟨9260,9531,11,841⟩,⟨9532,9781,11,863⟩,⟨9782,10053,11,887⟩,⟨10054,10347,11,913⟩,
    ⟨10348,10499,11,937⟩],[],by decide +kernel,by decide +kernel⟩

private def gap5355 : StripRow :=
  ⟨5355,[⟨8925,9158,11,808⟩,⟨9159,9430,11,832⟩,⟨9431,9702,11,856⟩,⟨9703,9950,11,878⟩,⟨9951,10246,11,904⟩,⟨10247,10518,11,928⟩,
    ⟨10519,10709,11,956⟩],[],by decide +kernel,by decide +kernel⟩

private def gap5460 : StripRow :=
  ⟨5460,[⟨9100,9373,11,827⟩,⟨9374,9645,11,851⟩,⟨9646,9871,11,871⟩,⟨9872,10121,11,893⟩,⟨10122,10415,11,919⟩,⟨10416,10687,11,943⟩,
    ⟨10688,10919,11,971⟩],[],by decide +kernel,by decide +kernel⟩

private def gap5565 : StripRow :=
  ⟨5565,[⟨9275,9542,11,842⟩,⟨9543,9814,11,866⟩,⟨9815,10110,11,892⟩,⟨10111,10382,11,916⟩,⟨10383,10614,13,796⟩,⟨10615,10926,11,964⟩,
    ⟨10927,11129,11,992⟩],[],by decide +kernel,by decide +kernel⟩

private def gap5670 : StripRow :=
  ⟨5670,[⟨9450,9735,11,859⟩,⟨9736,10007,11,883⟩,⟨10008,10279,11,907⟩,⟨10280,10529,11,929⟩,⟨10530,10801,11,953⟩,⟨10802,11095,11,979⟩,
    ⟨11096,11339,11,1007⟩],[],by decide +kernel,by decide +kernel⟩

private def gap5880 : StripRow :=
  ⟨5880,[⟨9800,10053,11,887⟩,⟨10054,10347,11,913⟩,⟨10348,10619,11,937⟩,⟨10620,10891,11,961⟩,⟨10892,11209,11,989⟩,⟨11210,11549,11,1019⟩,
    ⟨11550,11759,11,1049⟩],[],by decide +kernel,by decide +kernel⟩

private def gap5985 : StripRow :=
  ⟨5985,[⟨9975,10246,11,904⟩,⟨10247,10518,11,928⟩,⟨10519,10834,11,956⟩,⟨10835,11130,11,982⟩,⟨11131,11414,13,856⟩,⟨11415,11718,11,1034⟩,
    ⟨11719,11969,11,1058⟩],[],by decide +kernel,by decide +kernel⟩

private def gap6090 : StripRow :=
  ⟨6090,[⟨10150,10415,11,919⟩,⟨10416,10687,11,943⟩,⟨10688,11005,11,971⟩,⟨11006,11299,11,997⟩,⟨11300,11639,11,1027⟩,⟨11640,11911,11,1051⟩,
    ⟨11912,12179,11,1081⟩],[],by decide +kernel,by decide +kernel⟩

private def gap6195 : StripRow :=
  ⟨6195,[⟨10325,10586,11,934⟩,⟨10587,10902,11,962⟩,⟨10903,11198,11,988⟩,⟨11199,11538,11,1018⟩,⟨11539,11878,11,1048⟩,⟨11879,12194,11,1076⟩,
    ⟨12195,12389,11,1108⟩],[],by decide +kernel,by decide +kernel⟩

private def gap6300 : StripRow :=
  ⟨6300,[⟨10500,10801,11,953⟩,⟨10802,11095,11,979⟩,⟨11096,11413,11,1007⟩,⟨11414,11753,11,1037⟩,⟨11754,12093,11,1067⟩,⟨12094,12433,11,1097⟩,
    ⟨12434,12599,11,1129⟩],[],by decide +kernel,by decide +kernel⟩

private def gap6405 : StripRow :=
  ⟨6405,[⟨10675,10970,11,968⟩,⟨10971,11242,11,992⟩,⟨11243,11538,11,1018⟩,⟨11539,11878,11,1048⟩,⟨11879,12194,11,1076⟩,⟨12195,12558,11,1108⟩,
    ⟨12559,12809,11,1138⟩],[],by decide +kernel,by decide +kernel⟩

private def gap6510 : StripRow :=
  ⟨6510,[⟨10850,11141,11,983⟩,⟨11142,11435,11,1009⟩,⟨11436,11775,11,1039⟩,⟨11776,12115,11,1069⟩,⟨12116,12433,11,1097⟩,⟨12434,12795,11,1129⟩,
    ⟨12796,13019,11,1163⟩],[],by decide +kernel,by decide +kernel⟩

private def gap6615 : StripRow :=
  ⟨6615,[⟨11025,11310,11,998⟩,⟨11311,11650,11,1028⟩,⟨11651,11990,11,1058⟩,⟨11991,12330,11,1088⟩,⟨12331,12670,11,1118⟩,⟨12671,12986,13,974⟩,
    ⟨12987,13229,11,1178⟩],[],by decide +kernel,by decide +kernel⟩

private def gap6720 : StripRow :=
  ⟨6720,[⟨11200,11481,11,1013⟩,⟨11482,11775,11,1039⟩,⟨11776,12115,11,1069⟩,⟨12116,12433,11,1097⟩,⟨12434,12795,11,1129⟩,⟨12796,13181,11,1163⟩,
    ⟨13182,13439,11,1193⟩],[],by decide +kernel,by decide +kernel⟩

private def gap6825 : StripRow :=
  ⟨6825,[⟨11375,11718,11,1034⟩,⟨11719,11990,11,1058⟩,⟨11991,12330,11,1088⟩,⟨12331,12670,11,1118⟩,⟨12671,12966,11,1144⟩,⟨12967,13350,11,1178⟩,
    ⟨13351,13649,11,1208⟩],[],by decide +kernel,by decide +kernel⟩

private def gap7035 : StripRow :=
  ⟨7035,[⟨11725,11990,11,1058⟩,⟨11991,12330,11,1088⟩,⟨12331,12670,11,1118⟩,⟨12671,12986,13,974⟩,⟨12987,13350,11,1178⟩,⟨13351,13690,11,1208⟩,
    ⟨13691,14069,11,1244⟩],[],by decide +kernel,by decide +kernel⟩

private def gap7140 : StripRow :=
  ⟨7140,[⟨11900,12251,11,1081⟩,⟨12252,12591,11,1111⟩,⟨12592,12909,11,1139⟩,⟨12910,13271,11,1171⟩,⟨13272,13611,11,1201⟩,⟨13612,14019,11,1237⟩,
    ⟨14020,14279,11,1273⟩],[],by decide +kernel,by decide +kernel⟩

private def gap7245 : StripRow :=
  ⟨7245,[⟨12075,12422,11,1096⟩,⟨12423,12762,11,1126⟩,⟨12763,13102,11,1156⟩,⟨13103,13442,11,1186⟩,⟨13443,13850,11,1222⟩,⟨13851,14258,11,1258⟩,
    ⟨14259,14489,11,1294⟩],[],by decide +kernel,by decide +kernel⟩

private def gap7350 : StripRow :=
  ⟨7350,[⟨12250,12591,11,1111⟩,⟨12592,12909,11,1139⟩,⟨12910,13271,11,1171⟩,⟨13272,13611,11,1201⟩,⟨13612,14019,11,1237⟩,⟨14020,14427,11,1273⟩,
    ⟨14428,14699,11,1307⟩],[],by decide +kernel,by decide +kernel⟩

private def gap7455 : StripRow :=
  ⟨7455,[⟨12425,12762,11,1126⟩,⟨12763,13102,11,1156⟩,⟨13103,13442,11,1186⟩,⟨13443,13850,11,1222⟩,⟨13851,14258,11,1258⟩,⟨14259,14666,11,1294⟩,
    ⟨14667,14909,11,1328⟩],[],by decide +kernel,by decide +kernel⟩

private def gap7560 : StripRow :=
  ⟨7560,[⟨12600,12909,11,1139⟩,⟨12910,13271,11,1171⟩,⟨13272,13611,11,1201⟩,⟨13612,14019,11,1237⟩,⟨14020,14427,11,1273⟩,⟨14428,14813,11,1307⟩,
    ⟨14814,15119,11,1343⟩],[],by decide +kernel,by decide +kernel⟩

private def gap7665 : StripRow :=
  ⟨7665,[⟨12775,13102,11,1156⟩,⟨13103,13442,11,1186⟩,⟨13443,13850,11,1222⟩,⟨13851,14258,11,1258⟩,⟨14259,14666,11,1294⟩,⟨14667,15050,11,1328⟩,
    ⟨15051,15329,11,1366⟩],[],by decide +kernel,by decide +kernel⟩

private def gap7770 : StripRow :=
  ⟨7770,[⟨12950,13339,11,1177⟩,⟨13340,13679,11,1207⟩,⟨13680,14087,11,1243⟩,⟨14088,14495,11,1279⟩,⟨14496,14881,11,1313⟩,⟨14882,15289,11,1349⟩,
    ⟨15290,15539,11,1387⟩],[],by decide +kernel,by decide +kernel⟩

private def gap7875 : StripRow :=
  ⟨7875,[⟨13125,13510,11,1192⟩,⟨13511,13918,11,1228⟩,⟨13919,14326,11,1264⟩,⟨14327,14710,11,1298⟩,⟨14711,15142,11,1336⟩,⟨15143,15594,11,1376⟩,
    ⟨15595,15749,11,1412⟩],[],by decide +kernel,by decide +kernel⟩

private def gap7980 : StripRow :=
  ⟨7980,[⟨13300,13679,11,1207⟩,⟨13680,14087,11,1243⟩,⟨14088,14495,11,1279⟩,⟨14496,14881,11,1313⟩,⟨14882,15289,11,1349⟩,⟨15290,15719,11,1387⟩,
    ⟨15720,15959,11,1429⟩],[],by decide +kernel,by decide +kernel⟩

private def gap8190 : StripRow :=
  ⟨8190,[⟨13650,14019,11,1237⟩,⟨14020,14427,11,1273⟩,⟨14428,14813,11,1307⟩,⟨14814,15221,11,1343⟩,⟨15222,15651,11,1381⟩,⟨15652,16059,11,1417⟩,
    ⟨16060,16379,11,1459⟩],[],by decide +kernel,by decide +kernel⟩

private def gap8295 : StripRow :=
  ⟨8295,[⟨13825,14234,11,1256⟩,⟨14235,14666,11,1294⟩,⟨14667,15050,11,1328⟩,⟨15051,15482,11,1366⟩,⟨15483,15934,11,1406⟩,⟨15935,16410,11,1448⟩,
    ⟨16411,16589,11,1486⟩],[],by decide +kernel,by decide +kernel⟩

private def gap8400 : StripRow :=
  ⟨8400,[⟨14000,14405,11,1271⟩,⟨14406,14813,11,1307⟩,⟨14814,15221,11,1343⟩,⟨15222,15651,11,1381⟩,⟨15652,16059,11,1417⟩,⟨16060,16535,11,1459⟩,
    ⟨16536,16799,11,1501⟩],[],by decide +kernel,by decide +kernel⟩

private def gap8505 : StripRow :=
  ⟨8505,[⟨14175,14574,11,1286⟩,⟨14575,15006,11,1324⟩,⟨15007,15458,11,1364⟩,⟨15459,15890,11,1402⟩,⟨15891,16366,11,1444⟩,⟨16367,16842,11,1486⟩,
    ⟨16843,17009,11,1528⟩],[],by decide +kernel,by decide +kernel⟩

private def gap8610 : StripRow :=
  ⟨8610,[⟨14350,14767,11,1303⟩,⟨14768,15175,11,1339⟩,⟨15176,15561,11,1373⟩,⟨15562,15991,11,1411⟩,⟨15992,16467,11,1453⟩,⟨16468,16921,11,1493⟩,
    ⟨16922,17219,11,1537⟩],[],by decide +kernel,by decide +kernel⟩

private def gap8715 : StripRow :=
  ⟨8715,[⟨14525,14938,11,1318⟩,⟨14939,15346,11,1354⟩,⟨15347,15798,11,1394⟩,⟨15799,16274,11,1436⟩,⟨16275,16750,11,1478⟩,⟨16751,17250,11,1522⟩,
    ⟨17251,17429,11,1564⟩],[],by decide +kernel,by decide +kernel⟩

private def gap8820 : StripRow :=
  ⟨8820,[⟨14700,15107,11,1333⟩,⟨15108,15561,11,1373⟩,⟨15562,15991,11,1411⟩,⟨15992,16467,11,1453⟩,⟨16468,16921,11,1493⟩,⟨16922,17419,11,1537⟩,
    ⟨17420,17639,11,1583⟩],[],by decide +kernel,by decide +kernel⟩

private def gap8925 : StripRow :=
  ⟨8925,[⟨14875,15322,11,1352⟩,⟨15323,15730,11,1388⟩,⟨15731,16162,11,1426⟩,⟨16163,16638,11,1468⟩,⟨16639,17090,11,1508⟩,⟨17091,17590,11,1552⟩,
    ⟨17591,17849,11,1598⟩],[],by decide +kernel,by decide +kernel⟩

private def gap9030 : StripRow :=
  ⟨9030,[⟨15050,15493,11,1367⟩,⟨15494,15901,11,1403⟩,⟨15902,16331,11,1441⟩,⟨16332,16807,11,1483⟩,⟨16808,17261,11,1523⟩,⟨17262,17759,11,1567⟩,
    ⟨17760,18059,11,1613⟩],[],by decide +kernel,by decide +kernel⟩

private def gap9135 : StripRow :=
  ⟨9135,[⟨15225,15686,11,1384⟩,⟨15687,16162,11,1426⟩,⟨16163,16638,11,1468⟩,⟨16639,17090,11,1508⟩,⟨17091,17590,11,1552⟩,⟨17591,18110,11,1598⟩,
    ⟨18111,18269,11,1646⟩],[],by decide +kernel,by decide +kernel⟩

set_option maxRecDepth 100000 in
def family11 : Family :=
  ⟨⟨11,105,9196⟩,[gap105,gap210,gap315,gap420,gap525,gap630,gap735,gap840,gap945,gap1050,
    gap1260,gap1365,gap1470,gap1575,gap1680,gap1785,gap1890,gap1995,gap2100,gap2205,
    gap2415,gap2520,gap2625,gap2730,gap2835,gap2940,gap3045,gap3150,gap3255,gap3360,
    gap3570,gap3675,gap3780,gap3885,gap3990,gap4095,gap4200,gap4305,gap4410,gap4515,
    gap4725,gap4830,gap4935,gap5040,gap5145,gap5250,gap5355,gap5460,gap5565,gap5670,
    gap5880,gap5985,gap6090,gap6195,gap6300,gap6405,gap6510,gap6615,gap6720,gap6825,
    gap7035,gap7140,gap7245,gap7350,gap7455,gap7560,gap7665,gap7770,gap7875,gap7980,
    gap8190,gap8295,gap8400,gap8505,gap8610,gap8715,gap8820,gap8925,gap9030,gap9135],by decide +kernel⟩

end EricksonAdjacent

namespace EricksonAdjacent

open EricksonInterior

private def gap1155 : StripRow :=
  ⟨1155,[⟨1925,1974,13,148⟩,⟨1975,2010,17,116⟩,⟨2011,2046,17,118⟩,⟨2047,2050,19,106⟩,⟨2055,2106,13,158⟩,⟨2107,2114,17,122⟩,
    ⟨2115,2150,17,124⟩,⟨2151,2186,13,164⟩,⟨2187,2218,17,128⟩,⟨2219,2242,19,116⟩,⟨2243,2294,13,172⟩,⟨2295,2309,17,134⟩],[2051,2052,2053,2054],by decide +kernel,by decide +kernel⟩

private def gap2310 : StripRow :=
  ⟨2310,[⟨3850,3907,13,293⟩,⟨3908,3987,13,299⟩,⟨3988,4037,23,173⟩,⟨4038,4093,13,307⟩,⟨4094,4173,13,313⟩,⟨4174,4227,13,317⟩,
    ⟨4228,4307,13,323⟩,⟨4308,4413,13,331⟩,⟨4414,4493,13,337⟩,⟨4494,4559,17,263⟩,⟨4560,4619,13,349⟩],[],by decide +kernel,by decide +kernel⟩

private def gap3465 : StripRow :=
  ⟨3465,[⟨5775,5894,13,442⟩,⟨5895,6026,13,452⟩,⟨6027,6110,19,316⟩,⟨6111,6214,13,466⟩,⟨6215,6374,13,478⟩,⟨6375,6506,13,488⟩,
    ⟨6507,6614,13,496⟩,⟨6615,6774,13,508⟩,⟨6775,6898,17,398⟩,⟨6899,6929,13,526⟩],[],by decide +kernel,by decide +kernel⟩

private def gap4620 : StripRow :=
  ⟨4620,[⟨7700,7853,13,589⟩,⟨7854,8013,13,601⟩,⟨8014,8173,13,613⟩,⟨8174,8253,13,619⟩,⟨8254,8413,13,631⟩,⟨8414,8627,13,647⟩,
    ⟨8628,8813,13,661⟩,⟨8814,9027,13,677⟩,⟨9028,9213,13,691⟩,⟨9214,9239,17,541⟩],[],by decide +kernel,by decide +kernel⟩

private def gap5775 : StripRow :=
  ⟨5775,[⟨9625,9814,13,736⟩,⟨9815,10054,13,754⟩,⟨10055,10294,13,772⟩,⟨10295,10506,13,788⟩,⟨10507,10774,13,808⟩,⟨10775,10986,13,824⟩,
    ⟨10987,11254,13,844⟩,⟨11255,11494,13,862⟩,⟨11495,11549,13,884⟩],[],by decide +kernel,by decide +kernel⟩

private def gap6930 : StripRow :=
  ⟨6930,[⟨11550,11827,13,887⟩,⟨11828,12093,13,907⟩,⟨12094,12387,13,929⟩,⟨12388,12653,13,949⟩,⟨12654,12947,13,971⟩,⟨12948,13213,13,991⟩,
    ⟨13214,13507,13,1013⟩,⟨13508,13853,13,1039⟩,⟨13854,13859,13,1063⟩],[],by decide +kernel,by decide +kernel⟩

private def gap8085 : StripRow :=
  ⟨8085,[⟨13475,13706,13,1028⟩,⟨13707,14054,13,1054⟩,⟨14055,14346,13,1076⟩,⟨14347,14694,13,1102⟩,⟨14695,15014,13,1126⟩,⟨15015,15386,13,1154⟩,
    ⟨15387,15706,13,1178⟩,⟨15707,16106,13,1208⟩,⟨16107,16169,13,1238⟩],[],by decide +kernel,by decide +kernel⟩

private def gap9240 : StripRow :=
  ⟨9240,[⟨15400,15747,13,1181⟩,⟨15748,16093,13,1207⟩,⟨16094,16493,13,1237⟩,⟨16494,16813,13,1261⟩,⟨16814,17213,13,1291⟩,⟨17214,17613,13,1321⟩,
    ⟨17614,17987,13,1349⟩,⟨17988,18413,13,1381⟩,⟨18414,18479,13,1411⟩],[],by decide +kernel,by decide +kernel⟩

private def gap10395 : StripRow :=
  ⟨10395,[⟨17325,17706,13,1328⟩,⟨17707,18054,13,1354⟩,⟨18055,18506,13,1388⟩,⟨18507,18906,13,1418⟩,⟨18907,19386,13,1454⟩,⟨19387,19814,13,1486⟩,
    ⟨19815,20294,13,1522⟩,⟨20295,20774,13,1558⟩,⟨20775,20789,13,1598⟩],[],by decide +kernel,by decide +kernel⟩

private def gap11550 : StripRow :=
  ⟨11550,[⟨19250,19613,13,1471⟩,⟨19614,20013,13,1501⟩,⟨20014,20493,13,1537⟩,⟨20494,20947,13,1571⟩,⟨20948,21453,13,1609⟩,⟨21454,21987,13,1649⟩,
    ⟨21988,22547,13,1691⟩,⟨22548,23099,13,1733⟩],[],by decide +kernel,by decide +kernel⟩

private def gap12705 : StripRow :=
  ⟨12705,[⟨21175,21626,13,1622⟩,⟨21627,22106,13,1658⟩,⟨22107,22614,13,1696⟩,⟨22615,23094,13,1732⟩,⟨23095,23654,13,1774⟩,⟨23655,24214,13,1816⟩,
    ⟨24215,24774,13,1858⟩,⟨24775,25306,13,1898⟩,⟨25307,25409,13,1942⟩],[],by decide +kernel,by decide +kernel⟩

private def gap13860 : StripRow :=
  ⟨13860,[⟨23100,23587,13,1769⟩,⟨23588,24147,13,1811⟩,⟨24148,24707,13,1853⟩,⟨24708,25213,13,1891⟩,⟨25214,25827,13,1937⟩,⟨25828,26387,13,1979⟩,
    ⟨26388,27053,13,2029⟩,⟨27054,27719,13,2081⟩],[],by decide +kernel,by decide +kernel⟩

private def gap16170 : StripRow :=
  ⟨16170,[⟨26950,27613,13,2071⟩,⟨27614,28253,13,2119⟩,⟨28254,28973,13,2173⟩,⟨28974,29693,13,2227⟩,⟨29694,30413,13,2281⟩,⟨30414,31187,13,2339⟩,
    ⟨31188,31987,13,2399⟩,⟨31988,32339,13,2459⟩],[],by decide +kernel,by decide +kernel⟩

set_option maxRecDepth 100000 in
def family13 : Family :=
  ⟨⟨13,1155,16900⟩,[gap1155,gap2310,gap3465,gap4620,gap5775,gap6930,gap8085,gap9240,gap10395,gap11550,
    gap12705,gap13860,gap16170],by decide +kernel⟩

end EricksonAdjacent

namespace EricksonAdjacent

open EricksonInterior

private def gap15015 : StripRow :=
  ⟨15015,[⟨25025,25514,17,1472⟩,⟨25515,25862,17,1492⟩,⟨25863,26278,17,1516⟩,⟨26279,26762,17,1544⟩,⟨26763,27282,17,1574⟩,⟨27283,27802,17,1604⟩,
    ⟨27803,28322,17,1634⟩,⟨28323,28738,17,1658⟩,⟨28739,29258,17,1688⟩,⟨29259,29778,17,1718⟩,⟨29779,30029,17,1748⟩],[],by decide +kernel,by decide +kernel⟩

private def gap30030 : StripRow :=
  ⟨30030,[⟨50050,50977,17,2941⟩,⟨50978,51879,17,2993⟩,⟨51880,52849,17,3049⟩,⟨52850,53785,17,3103⟩,⟨53786,54825,17,3163⟩,⟨54826,55831,17,3221⟩,
    ⟨55832,56871,17,3281⟩,⟨56872,57945,17,3343⟩,⟨57946,59055,17,3407⟩,⟨59056,60059,17,3473⟩],[],by decide +kernel,by decide +kernel⟩

set_option maxRecDepth 100000 in
def family17 : Family :=
  ⟨⟨17,15015,35836⟩,[gap15015,gap30030],by decide +kernel⟩

end EricksonAdjacent

namespace EricksonAdjacent

open EricksonInterior

set_option maxRecDepth 100000 in
def family19 : Family :=
  ⟨⟨19,255255,218044⟩,[],by decide +kernel⟩

end EricksonAdjacent

namespace EricksonAdjacent

open EricksonInterior

set_option maxRecDepth 100000 in
def family23 : Family :=
  ⟨⟨23,4849845,2223916⟩,[],by decide +kernel⟩

end EricksonAdjacent

namespace EricksonAdjacent

open EricksonInterior

def families : List Family :=
  [family3,family5,family7,family11,family13,family17,family19,family23]

theorem family_specs : families.map Family.spec = EricksonInterior.rows := by rfl

theorem strip_small {s : SieveRow} (known : s ∈ EricksonInterior.rows) {g c m : Nat}
    (st : 0 < s.stride) (below : g < max 145 s.threshold) (multiple : s.stride ∣ g)
    (pos : 0 < g) (miss : ¬s.prime ∣ g) (gap : c=m+g) (large : 10 < c)
    (m3 : 3 ≤ m) (left : 2*m < c) (right : 2*c ≤ 5*m) :
    TriangleWitness c m ∨ ∃ f ∈ families, f.spec = s ∧ c ∈ exceptionalFor f g := by
  rw [← family_specs] at known
  obtain ⟨f,member,rfl⟩ := List.mem_map.mp known
  obtain ⟨lo,hi⟩ := color_range gap large m3 left right
  have h := mem_gaps st below multiple pos miss (Nat.le_trans lo hi)
  rcases finite_covered f h gap large m3 left right with yes | no
  · exact Or.inl yes
  · exact Or.inr ⟨f,member,rfl,no⟩

end EricksonAdjacent

namespace EricksonAdjacent.ResidualKeys

/-- The post-triangle palette pairs covered by the private numerical certificates. -/
def covered (g c : Nat) : Bool :=
  match g with
  | 6 => decide (11≤c) && Nat.testBit 0x1 (c-11)
  | 7 => decide (12≤c) && Nat.testBit 0x3 (c-12)
  | 8 => decide (14≤c) && Nat.testBit 0x3 (c-14)
  | 9 => decide (15≤c) && Nat.testBit 0x7 (c-15)
  | 10 => decide (17≤c) && Nat.testBit 0x7 (c-17)
  | 11 => decide (19≤c) && Nat.testBit 0x7 (c-19)
  | 12 => decide (20≤c) && Nat.testBit 0xf (c-20)
  | 13 => decide (22≤c) && Nat.testBit 0xf (c-22)
  | 14 => decide (24≤c) && Nat.testBit 0xf (c-24)
  | 15 => decide (25≤c) && Nat.testBit 0x1f (c-25)
  | 16 => decide (27≤c) && Nat.testBit 0x1 (c-27)
  | 17 => decide (29≤c) && Nat.testBit 0x3 (c-29)
  | 18 => decide (30≤c) && Nat.testBit 0x3f (c-30)
  | 19 => decide (32≤c) && Nat.testBit 0x3f (c-32)
  | 20 => decide (36≤c) && Nat.testBit 0xf (c-36)
  | 21 => decide (35≤c) && Nat.testBit 0x7f (c-35)
  | 22 => decide (37≤c) && Nat.testBit 0x67 (c-37)
  | 23 => decide (39≤c) && Nat.testBit 0x7f (c-39)
  | 24 => decide (40≤c) && Nat.testBit 0xff (c-40)
  | 25 => decide (42≤c) && Nat.testBit 0x7f (c-42)
  | 26 => decide (44≤c) && Nat.testBit 0x3 (c-44)
  | 27 => decide (45≤c) && Nat.testBit 0x3f (c-45)
  | 30 => decide (50≤c) && Nat.testBit 0x3ff (c-50)
  | 31 => decide (52≤c) && Nat.testBit 0x3ff (c-52)
  | 32 => decide (54≤c) && Nat.testBit 0x3ff (c-54)
  | 33 => decide (55≤c) && Nat.testBit 0x7ff (c-55)
  | 34 => decide (57≤c) && Nat.testBit 0x79 (c-57)
  | 35 => decide (59≤c) && Nat.testBit 0xff (c-59)
  | 36 => decide (60≤c) && Nat.testBit 0xfff (c-60)
  | 37 => decide (62≤c) && Nat.testBit 0x1f (c-62)
  | 39 => decide (65≤c) && Nat.testBit 0x1c3f (c-65)
  | 42 => decide (70≤c) && Nat.testBit 0x3fff (c-70)
  | 43 => decide (72≤c) && Nat.testBit 0x1ff (c-72)
  | 44 => decide (74≤c) && Nat.testBit 0x3 (c-74)
  | 45 => decide (75≤c) && Nat.testBit 0x7fff (c-75)
  | 47 => decide (79≤c) && Nat.testBit 0x3f (c-79)
  | 48 => decide (80≤c) && Nat.testBit 0xf03f (c-80)
  | 51 => decide (85≤c) && Nat.testBit 0x1ffff (c-85)
  | 54 => decide (90≤c) && Nat.testBit 0x3ffff (c-90)
  | 55 => decide (92≤c) && Nat.testBit 0x7ff (c-92)
  | 56 => decide (96≤c) && Nat.testBit 0xf (c-96)
  | 57 => decide (95≤c) && Nat.testBit 0xffff (c-95)
  | 58 => decide (97≤c) && Nat.testBit 0x7 (c-97)
  | 59 => decide (99≤c) && Nat.testBit 0xf (c-99)
  | 60 => decide (100≤c) && Nat.testBit 0xfffff (c-100)
  | 61 => decide (102≤c) && Nat.testBit 0x1 (c-102)
  | 63 => decide (105≤c) && Nat.testBit 0x1fc03f (c-105)
  | 66 => decide (110≤c) && Nat.testBit 0x3f (c-110)
  | 67 => decide (119≤c) && Nat.testBit 0x3 (c-119)
  | 68 => decide (114≤c) && Nat.testBit 0x3 (c-114)
  | 69 => decide (119≤c) && Nat.testBit 0xfff (c-119)
  | 70 => decide (117≤c) && Nat.testBit 0x1 (c-117)
  | 71 => decide (119≤c) && Nat.testBit 0x3 (c-119)
  | 72 => decide (120≤c) && Nat.testBit 0xffffff (c-120)
  | 75 => decide (125≤c) && Nat.testBit 0x1ffffff (c-125)
  | 78 => decide (130≤c) && Nat.testBit 0xffff (c-130)
  | 79 => decide (132≤c) && Nat.testBit 0x7f (c-132)
  | 80 => decide (134≤c) && Nat.testBit 0x3 (c-134)
  | 81 => decide (135≤c) && Nat.testBit 0xf003f (c-135)
  | 84 => decide (140≤c) && Nat.testBit 0xc00003f (c-140)
  | 87 => decide (151≤c) && Nat.testBit 0xf (c-151)
  | 90 => decide (150≤c) && Nat.testBit 0x3ff00fff (c-150)
  | 91 => decide (152≤c) && Nat.testBit 0x1f (c-152)
  | 93 => decide (163≤c) && Nat.testBit 0xff (c-163)
  | 96 => decide (160≤c) && Nat.testBit 0xffff (c-160)
  | 99 => decide (165≤c) && Nat.testBit 0x3fc003f (c-165)
  | 102 => decide (170≤c) && Nat.testBit 0x3f000003f (c-170)
  | 105 => decide (175≤c) && Nat.testBit 0x3ffffff03 (c-175)
  | 108 => decide (198≤c) && Nat.testBit 0xff (c-198)
  | 111 => decide (185≤c) && Nat.testBit 0xfc000fc3f (c-185)
  | 114 => decide (190≤c) && Nat.testBit 0x3fff (c-190)
  | 115 => decide (192≤c) && Nat.testBit 0x1 (c-192)
  | 117 => decide (195≤c) && Nat.testBit 0x3f00003 (c-195)
  | 120 => decide (200≤c) && Nat.testBit 0xfff003c00f (c-200)
  | 123 => decide (215≤c) && Nat.testBit 0x3f (c-215)
  | 126 => decide (230≤c) && Nat.testBit 0x3f (c-230)
  | 129 => decide (215≤c) && Nat.testBit 0x3f (c-215)
  | 132 => decide (220≤c) && Nat.testBit 0xffff (c-220)
  | 135 => decide (225≤c) && Nat.testBit 0x3fffc003fff (c-225)
  | 138 => decide (230≤c) && Nat.testBit 0x3f (c-230)
  | 141 => decide (279≤c) && Nat.testBit 0x3 (c-279)
  | 144 => decide (262≤c) && Nat.testBit 0xf (c-262)
  | 147 => decide (247≤c) && Nat.testBit 0x30000000f (c-247)
  | 150 => decide (250≤c) && Nat.testBit 0x3fffc0000f (c-250)
  | 153 => decide (255≤c) && Nat.testBit 0x300003f (c-255)
  | 156 => decide (260≤c) && Nat.testBit 0x3f (c-260)
  | 159 => decide (279≤c) && Nat.testBit 0x3 (c-279)
  | 165 => decide (279≤c) && Nat.testBit 0x3ffffff (c-279)
  | 168 => decide (294≤c) && Nat.testBit 0x3 (c-294)
  | 180 => decide (316≤c) && Nat.testBit 0xf (c-316)
  | 195 => decide (339≤c) && Nat.testBit 0x7000003003fff (c-339)
  | 210 => decide (350≤c) && Nat.testBit 0x3c03c00fffffff (c-350)
  | 225 => decide (387≤c) && Nat.testBit 0xf0000000003f (c-387)
  | 240 => decide (400≤c) && Nat.testBit 0x3c000f0000000000ff (c-400)
  | 255 => decide (427≤c) && Nat.testBit 0x3f000000000ff (c-427)
  | 270 => decide (450≤c) && Nat.testBit 0xf0003 (c-450)
  | 285 => decide (475≤c) && Nat.testBit 0x7ff0000000000000f0000003 (c-475)
  | 300 => decide (580≤c) && Nat.testBit 0x3 (c-580)
  | 315 => decide (525≤c) && Nat.testBit 0x1ffc000000c0000ffffffffffff (c-525)
  | 330 => decide (580≤c) && Nat.testBit 0xc0000003 (c-580)
  | 360 => decide (610≤c) && Nat.testBit 0x3 (c-610)
  | 375 => decide (719≤c) && Nat.testBit 0xf (c-719)
  | 405 => decide (779≤c) && Nat.testBit 0x3f (c-779)
  | 420 => decide (712≤c) && Nat.testBit 0xff0000000000000000ff0000000ffc03 (c-712)
  | 435 => decide (727≤c) && Nat.testBit 0xf0000000000003 (c-727)
  | 450 => decide (832≤c) && Nat.testBit 0x3 (c-832)
  | 465 => decide (779≤c) && Nat.testBit 0xf (c-779)
  | 480 => decide (832≤c) && Nat.testBit 0x3 (c-832)
  | 525 => decide (931≤c) && Nat.testBit 0xffff (c-931)
  | 630 => decide (1054≤c) && Nat.testBit 0x3fc0000000000000000000000000000003c0000000003fff (c-1054)
  | 735 => decide (1255≤c) && Nat.testBit 0xf (c-1255)
  | 840 => decide (1622≤c) && Nat.testBit 0x3ffff (c-1622)
  | 945 => decide (1727≤c) && Nat.testBit 0xfff (c-1727)
  | 1155 => decide (2051≤c) && Nat.testBit 0xf (c-2051)
  | 1365 => decide (2475≤c) && Nat.testBit 0xff (c-2475)
  | _ => false

end EricksonAdjacent.ResidualKeys

namespace EricksonAdjacent

open EricksonInterior

def keysOK (f : Family) : Bool :=
  f.entries.all fun r => r.exceptions.all (ResidualKeys.covered r.gap)

set_option maxRecDepth 100000 in
private theorem valid3 : keysOK family3 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem valid5 : keysOK family5 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem valid7 : keysOK family7 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem valid11 : keysOK family11 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem valid13 : keysOK family13 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem valid17 : keysOK family17 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem valid19 : keysOK family19 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem valid23 : keysOK family23 = true := by decide +kernel

private theorem checked : families.all keysOK = true := by
  simp [families, valid3, valid5, valid7, valid11, valid13, valid17, valid19, valid23]

theorem keys_include {f : Family} (mem : f ∈ families) {g c : Nat}
    (h : c ∈ exceptionalFor f g) : ResidualKeys.covered g c = true := by
  cases hit : findCase f.entries g with
  | none => simp [exceptionalFor,hit] at h
  | some r =>
    have hf : f.entries.find? (fun z => z.gap == g) = some r := hit
    have hm : r ∈ f.entries := List.mem_of_find?_eq_some hf
    have hg : r.gap = g := by simpa using List.find?_some hf
    have hc : c ∈ r.exceptions := by simpa [exceptionalFor,hit] using h
    have row := List.all_eq_true.mp (List.all_eq_true.mp checked f mem) r hm
    simpa only [hg] using List.all_eq_true.mp row c hc

theorem strip_residual {s : SieveRow} (known : s ∈ EricksonInterior.rows) {g c m : Nat}
    (st : 0 < s.stride) (below : g < max 145 s.threshold) (multiple : s.stride ∣ g)
    (pos : 0 < g) (miss : ¬s.prime ∣ g) (gap : c=m+g) (large : 10 < c)
    (m3 : 3 ≤ m) (left : 2*m < c) (right : 2*c ≤ 5*m) :
    TriangleWitness c m ∨ ResidualKeys.covered g c = true := by
  rcases strip_small known st below multiple pos miss gap large m3 left right with yes | ⟨f,hf,_,hc⟩
  · exact Or.inl yes
  · exact Or.inr (keys_include hf hc)

end EricksonAdjacent

namespace EricksonAdjacent.Witness
open OMA.EricksonBoundary
open EricksonInterior.Residual

def ThreeExceptional (c m : Nat) : Prop :=
  (c=15 ∧ m=6) ∨ (c=26 ∧ m=11) ∨ (c=106 ∧ m=46) ∨
  (c=107 ∧ m=47) ∨ (c=108 ∧ m=48)

inductive Outcome : Nat → Nat → Prop where
  | marked (w : MarkedCase) (ok : markedEntry w = true) : Outcome w.c w.m
  | homogeneous (w : HomogeneousCase) (ok : good (.hom w) = true) : Outcome w.c w.m
  | three {c m : Nat} (h : ThreeExceptional c m) : Outcome c m

theorem fromMarked (w : MarkedCase) (h : fastMarked w = true) : Outcome w.c w.m :=
  .marked w (fastMarked_sound h)

private theorem mode_mono (k n t : Nat) (h : n≤t) : pickMode k n ≤ pickMode k t := by
  unfold pickMode
  by_cases x : k = 0
  · simp [x]
  · by_cases y : k = 1
    · simp [y]
      omega
    · simpa only [if_neg x, if_neg y] using h

private theorem mass_mono (w : HomogeneousCase) (i a b : Nat) (h : a≤b) :
    homogeneousColors w i a ≤ homogeneousColors w i b := by
  have mul := Nat.mul_le_mul h (Nat.sub_le_sub_right h 1)
  have choose : a*(a-1)/2 ≤ b*(b-1)/2 := Nat.div_le_div_right mul
  have h1 := mode_mono w.innerB _ _ choose
  have h2 := mode_mono w.tailB _ _ h
  have h3 := mode_mono w.between _ _ (Nat.mul_le_mul_left i h)
  unfold homogeneousColors
  omega

def guess (w : HomogeneousCase) (i : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | n+1, lo, hi =>
    if lo<hi then
      let mid := (lo+hi)/2
      if homogeneousColors w i mid < w.m then guess w i n (mid+1) hi
      else guess w i n lo mid
    else lo

def homRow (w : HomogeneousCase) (i : Nat) : Bool :=
  let k := guess w i 12 0 (w.b+1)
  decide ((k=0 ∨ homogeneousColors w i (k-1)<w.m) ∧
      (w.b<k ∨ w.m<homogeneousColors w i k))

def fastHom (w : HomogeneousCase) : Bool :=
  decide (w.a+w.b≤2*w.c) && decide (homogeneousColors w w.a w.b = w.c) &&
  (List.range (w.a+1)).all (homRow w)

theorem fromHom (w : HomogeneousCase) (h : fastHom w = true) : Outcome w.c w.m := by
  apply Outcome.homogeneous w
  change (decide (w.a+w.b≤2*w.c) && homogeneousEntry w) = true
  unfold fastHom at h
  unfold homogeneousEntry
  simp only [Bool.and_eq_true] at h ⊢
  refine ⟨h.1.1,h.1.2,List.all_eq_true.mpr ?_⟩
  intro i hi
  apply List.all_eq_true.mpr
  intro j hj
  have ht := List.all_eq_true.mp h.2 i hi
  let k := guess w i 12 0 (w.b+1)
  change decide ((k=0 ∨ homogeneousColors w i (k-1)<w.m) ∧
      (w.b<k ∨ w.m<homogeneousColors w i k)) = true at ht
  obtain ⟨left,right⟩ := of_decide_eq_true ht
  have bound := List.mem_range.mp hj
  apply decide_eq_true
  by_cases l : j<k
  · have le := mass_mono w i j (k-1) (by omega)
    omega
  · have le := mass_mono w i k j (by omega)
    omega

/-- A mask whose set bits already have proofs for the corresponding palette. -/
inductive Certified (gap base : Nat) : Nat → Prop where
  | nil : Certified gap base 0
  | insert {mask c : Nat} (le : base ≤ c) (cert : Outcome c (c-gap))
      (rest : Certified gap base mask) : Certified gap base ((2^(c-base)) ||| mask)

theorem supports {gap base mask : Nat} (packed : Certified gap base mask) {c : Nat}
    (hc : base ≤ c) (hit : mask.testBit (c-base) = true) : Outcome c (c-gap) := by
  induction packed with
  | nil => simp [Nat.zero_testBit] at hit
  | @insert mask v le cert rest ih =>
    rw [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true] at hit
    rcases hit with eq | eq
    · have off := of_decide_eq_true eq
      obtain rfl : v=c := by omega
      exact cert
    · exact ih eq

theorem fromCovered {gap base mask c : Nat} (packed : Certified gap base mask)
    (cover : (decide (base≤c) && mask.testBit (c-base)) = true) : Outcome c (c-gap) := by
  simp only [Bool.and_eq_true] at cover
  obtain ⟨lo,hit⟩ := cover
  exact supports packed (of_decide_eq_true lo) hit

end EricksonAdjacent.Witness

namespace EricksonAdjacent.Witness
open EricksonInterior.Residual

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed6 : Certified 6 11 0x1 := by
  have p0 : Certified 6 11 0 := .nil
  have p1 : Certified 6 11 0x1 :=
    @Certified.insert 6 11 0x0 11 (by decide) (fromHom ⟨11,5,0,4,0,0,2,2,0⟩ (by decide +kernel)) p0
  exact p1

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed7 : Certified 7 12 0x3 := by
  have p0 : Certified 7 12 0 := .nil
  have p1 : Certified 7 12 0x1 :=
    @Certified.insert 7 12 0x0 12 (by decide) (fromMarked ⟨12,5,2,3,2,3,false,false⟩ (by decide +kernel)) p0
  have p2 : Certified 7 12 0x3 :=
    @Certified.insert 7 12 0x1 13 (by decide) (fromMarked ⟨13,6,2,4,0,4,false,false⟩ (by decide +kernel)) p1
  exact p2

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed8 : Certified 8 14 0x3 := by
  have p0 : Certified 8 14 0 := .nil
  have p1 : Certified 8 14 0x1 :=
    @Certified.insert 8 14 0x0 14 (by decide) (fromHom ⟨14,6,2,3,0,1,2,2,2⟩ (by decide +kernel)) p0
  have p2 : Certified 8 14 0x3 :=
    @Certified.insert 8 14 0x1 15 (by decide) (fromMarked ⟨15,7,2,4,2,4,false,false⟩ (by decide +kernel)) p1
  exact p2

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed9 : Certified 9 15 0x7 := by
  have p0 : Certified 9 15 0 := .nil
  have p1 : Certified 9 15 0x1 :=
    @Certified.insert 9 15 0x0 15 (by decide) (.three (by unfold ThreeExceptional; decide +kernel)) p0
  have p2 : Certified 9 15 0x3 :=
    @Certified.insert 9 15 0x1 16 (by decide) (fromMarked ⟨16,7,3,3,3,3,false,false⟩ (by decide +kernel)) p1
  have p3 : Certified 9 15 0x7 :=
    @Certified.insert 9 15 0x3 17 (by decide) (fromMarked ⟨17,8,3,4,0,4,false,false⟩ (by decide +kernel)) p2
  exact p3

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed10 : Certified 10 17 0x7 := by
  have p0 : Certified 10 17 0 := .nil
  have p1 : Certified 10 17 0x1 :=
    @Certified.insert 10 17 0x0 17 (by decide) (fromMarked ⟨17,7,2,5,1,5,true,false⟩ (by decide +kernel)) p0
  have p2 : Certified 10 17 0x3 :=
    @Certified.insert 10 17 0x1 18 (by decide) (fromHom ⟨18,8,1,5,0,1,2,2,1⟩ (by decide +kernel)) p1
  have p3 : Certified 10 17 0x7 :=
    @Certified.insert 10 17 0x3 19 (by decide) (fromHom ⟨19,9,2,4,0,0,2,2,2⟩ (by decide +kernel)) p2
  exact p3

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed11 : Certified 11 19 0x7 := by
  have p0 : Certified 11 19 0 := .nil
  have p1 : Certified 11 19 0x1 :=
    @Certified.insert 11 19 0x0 19 (by decide) (fromMarked ⟨19,8,2,6,0,6,false,false⟩ (by decide +kernel)) p0
  have p2 : Certified 11 19 0x3 :=
    @Certified.insert 11 19 0x1 20 (by decide) (fromMarked ⟨20,9,2,6,1,6,true,false⟩ (by decide +kernel)) p1
  have p3 : Certified 11 19 0x7 :=
    @Certified.insert 11 19 0x3 21 (by decide) (fromMarked ⟨21,10,3,6,1,1,true,true⟩ (by decide +kernel)) p2
  exact p3

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed12 : Certified 12 20 0xf := by
  have p0 : Certified 12 20 0 := .nil
  have p1 : Certified 12 20 0x1 :=
    @Certified.insert 12 20 0x0 20 (by decide) (fromHom ⟨20,8,2,4,0,1,2,2,2⟩ (by decide +kernel)) p0
  have p2 : Certified 12 20 0x3 :=
    @Certified.insert 12 20 0x1 21 (by decide) (fromHom ⟨21,9,1,5,0,0,2,2,2⟩ (by decide +kernel)) p1
  have p3 : Certified 12 20 0x7 :=
    @Certified.insert 12 20 0x3 22 (by decide) (fromHom ⟨22,10,0,6,0,0,2,2,0⟩ (by decide +kernel)) p2
  have p4 : Certified 12 20 0xf :=
    @Certified.insert 12 20 0x7 23 (by decide) (fromHom ⟨23,11,0,7,0,0,2,1,0⟩ (by decide +kernel)) p3
  exact p4

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed13 : Certified 13 22 0xf := by
  have p0 : Certified 13 22 0 := .nil
  have p1 : Certified 13 22 0x1 :=
    @Certified.insert 13 22 0x0 22 (by decide) (fromMarked ⟨22,9,3,5,1,5,true,false⟩ (by decide +kernel)) p0
  have p2 : Certified 13 22 0x3 :=
    @Certified.insert 13 22 0x1 23 (by decide) (fromMarked ⟨23,10,4,5,1,1,true,true⟩ (by decide +kernel)) p1
  have p3 : Certified 13 22 0x7 :=
    @Certified.insert 13 22 0x3 24 (by decide) (fromMarked ⟨24,11,2,7,2,7,false,false⟩ (by decide +kernel)) p2
  have p4 : Certified 13 22 0xf :=
    @Certified.insert 13 22 0x7 25 (by decide) (fromMarked ⟨25,12,2,8,0,8,false,false⟩ (by decide +kernel)) p3
  exact p4

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed14 : Certified 14 24 0xf := by
  have p0 : Certified 14 24 0 := .nil
  have p1 : Certified 14 24 0x1 :=
    @Certified.insert 14 24 0x0 24 (by decide) (fromHom ⟨24,10,1,6,0,1,2,1,2⟩ (by decide +kernel)) p0
  have p2 : Certified 14 24 0x3 :=
    @Certified.insert 14 24 0x1 25 (by decide) (fromMarked ⟨25,11,4,4,4,4,false,false⟩ (by decide +kernel)) p1
  have p3 : Certified 14 24 0x7 :=
    @Certified.insert 14 24 0x3 26 (by decide) (fromMarked ⟨26,12,4,5,0,5,false,false⟩ (by decide +kernel)) p2
  have p4 : Certified 14 24 0xf :=
    @Certified.insert 14 24 0x7 27 (by decide) (fromMarked ⟨27,13,2,8,2,8,false,false⟩ (by decide +kernel)) p3
  exact p4

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed15 : Certified 15 25 0x1f := by
  have p0 : Certified 15 25 0 := .nil
  have p1 : Certified 15 25 0x1 :=
    @Certified.insert 15 25 0x0 25 (by decide) (fromHom ⟨25,10,4,5,1,1,1,1,2⟩ (by decide +kernel)) p0
  have p2 : Certified 15 25 0x3 :=
    @Certified.insert 15 25 0x1 26 (by decide) (.three (by unfold ThreeExceptional; decide +kernel)) p1
  have p3 : Certified 15 25 0x7 :=
    @Certified.insert 15 25 0x3 27 (by decide) (fromHom ⟨27,12,2,5,0,1,2,2,2⟩ (by decide +kernel)) p2
  have p4 : Certified 15 25 0xf :=
    @Certified.insert 15 25 0x7 28 (by decide) (fromMarked ⟨28,13,3,6,3,6,false,false⟩ (by decide +kernel)) p3
  have p5 : Certified 15 25 0x1f :=
    @Certified.insert 15 25 0xf 29 (by decide) (fromMarked ⟨29,14,3,7,0,7,false,false⟩ (by decide +kernel)) p4
  exact p5

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed16 : Certified 16 27 0x1 := by
  have p0 : Certified 16 27 0 := .nil
  have p1 : Certified 16 27 0x1 :=
    @Certified.insert 16 27 0x0 27 (by decide) (fromMarked ⟨27,11,2,8,2,8,false,false⟩ (by decide +kernel)) p0
  exact p1

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed17 : Certified 17 29 0x3 := by
  have p0 : Certified 17 29 0 := .nil
  have p1 : Certified 17 29 0x1 :=
    @Certified.insert 17 29 0x0 29 (by decide) (fromMarked ⟨29,12,3,7,0,7,false,false⟩ (by decide +kernel)) p0
  have p2 : Certified 17 29 0x3 :=
    @Certified.insert 17 29 0x1 30 (by decide) (fromMarked ⟨30,13,2,9,2,9,false,false⟩ (by decide +kernel)) p1
  exact p2

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed18 : Certified 18 30 0x3f := by
  have p0 : Certified 18 30 0 := .nil
  have p1 : Certified 18 30 0x1 :=
    @Certified.insert 18 30 0x0 30 (by decide) (fromHom ⟨30,12,3,6,1,2,1,2,2⟩ (by decide +kernel)) p0
  have p2 : Certified 18 30 0x3 :=
    @Certified.insert 18 30 0x1 31 (by decide) (fromHom ⟨31,13,3,7,1,0,1,2,2⟩ (by decide +kernel)) p1
  have p3 : Certified 18 30 0x7 :=
    @Certified.insert 18 30 0x3 32 (by decide) (fromHom ⟨32,14,3,7,1,1,1,2,2⟩ (by decide +kernel)) p2
  have p4 : Certified 18 30 0xf :=
    @Certified.insert 18 30 0x7 33 (by decide) (fromHom ⟨33,15,3,7,1,2,0,2,2⟩ (by decide +kernel)) p3
  have p5 : Certified 18 30 0x1f :=
    @Certified.insert 18 30 0xf 34 (by decide) (fromHom ⟨34,16,3,7,1,2,1,2,2⟩ (by decide +kernel)) p4
  have p6 : Certified 18 30 0x3f :=
    @Certified.insert 18 30 0x1f 35 (by decide) (fromMarked ⟨35,17,4,6,4,6,false,false⟩ (by decide +kernel)) p5
  exact p6

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed19 : Certified 19 32 0x3f := by
  have p0 : Certified 19 32 0 := .nil
  have p1 : Certified 19 32 0x1 :=
    @Certified.insert 19 32 0x0 32 (by decide) (fromMarked ⟨32,13,2,10,1,10,true,false⟩ (by decide +kernel)) p0
  have p2 : Certified 19 32 0x3 :=
    @Certified.insert 19 32 0x1 33 (by decide) (fromMarked ⟨33,14,3,10,1,1,true,true⟩ (by decide +kernel)) p1
  have p3 : Certified 19 32 0x7 :=
    @Certified.insert 19 32 0x3 34 (by decide) (fromMarked ⟨34,15,3,8,1,8,true,false⟩ (by decide +kernel)) p2
  have p4 : Certified 19 32 0xf :=
    @Certified.insert 19 32 0x7 35 (by decide) (fromMarked ⟨35,16,4,8,1,1,true,true⟩ (by decide +kernel)) p3
  have p5 : Certified 19 32 0x1f :=
    @Certified.insert 19 32 0xf 36 (by decide) (fromMarked ⟨36,17,2,11,2,11,false,false⟩ (by decide +kernel)) p4
  have p6 : Certified 19 32 0x3f :=
    @Certified.insert 19 32 0x1f 37 (by decide) (fromMarked ⟨37,18,2,12,0,12,false,false⟩ (by decide +kernel)) p5
  exact p6

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed20 : Certified 20 36 0xf := by
  have p0 : Certified 20 36 0 := .nil
  have p1 : Certified 20 36 0x1 :=
    @Certified.insert 20 36 0x0 36 (by decide) (fromMarked ⟨36,16,3,11,1,1,true,true⟩ (by decide +kernel)) p0
  have p2 : Certified 20 36 0x3 :=
    @Certified.insert 20 36 0x1 37 (by decide) (fromHom ⟨37,17,0,8,0,0,2,2,0⟩ (by decide +kernel)) p1
  have p3 : Certified 20 36 0x7 :=
    @Certified.insert 20 36 0x3 38 (by decide) (fromHom ⟨38,18,0,9,0,0,2,1,0⟩ (by decide +kernel)) p2
  have p4 : Certified 20 36 0xf :=
    @Certified.insert 20 36 0x7 39 (by decide) (fromMarked ⟨39,19,2,12,2,12,false,false⟩ (by decide +kernel)) p3
  exact p4

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed21 : Certified 21 35 0x7f := by
  have p0 : Certified 21 35 0 := .nil
  have p1 : Certified 21 35 0x1 :=
    @Certified.insert 21 35 0x0 35 (by decide) (fromMarked ⟨35,14,4,8,1,1,true,true⟩ (by decide +kernel)) p0
  have p2 : Certified 21 35 0x3 :=
    @Certified.insert 21 35 0x1 36 (by decide) (fromHom ⟨36,15,4,6,1,2,0,2,2⟩ (by decide +kernel)) p1
  have p3 : Certified 21 35 0x7 :=
    @Certified.insert 21 35 0x3 37 (by decide) (fromHom ⟨37,16,4,6,1,2,1,2,2⟩ (by decide +kernel)) p2
  have p4 : Certified 21 35 0xf :=
    @Certified.insert 21 35 0x7 38 (by decide) (fromHom ⟨38,17,4,5,1,1,2,2,2⟩ (by decide +kernel)) p3
  have p5 : Certified 21 35 0x1f :=
    @Certified.insert 21 35 0xf 39 (by decide) (fromHom ⟨39,18,4,7,1,1,1,2,2⟩ (by decide +kernel)) p4
  have p6 : Certified 21 35 0x3f :=
    @Certified.insert 21 35 0x1f 40 (by decide) (fromMarked ⟨40,19,3,9,3,9,false,false⟩ (by decide +kernel)) p5
  have p7 : Certified 21 35 0x7f :=
    @Certified.insert 21 35 0x3f 41 (by decide) (fromMarked ⟨41,20,3,10,0,10,false,false⟩ (by decide +kernel)) p6
  exact p7

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed22 : Certified 22 37 0x67 := by
  have p0 : Certified 22 37 0 := .nil
  have p1 : Certified 22 37 0x1 :=
    @Certified.insert 22 37 0x0 37 (by decide) (fromMarked ⟨37,15,4,7,1,7,true,false⟩ (by decide +kernel)) p0
  have p2 : Certified 22 37 0x3 :=
    @Certified.insert 22 37 0x1 38 (by decide) (fromMarked ⟨38,16,5,7,1,1,true,false⟩ (by decide +kernel)) p1
  have p3 : Certified 22 37 0x7 :=
    @Certified.insert 22 37 0x3 39 (by decide) (fromMarked ⟨39,17,2,12,2,12,false,false⟩ (by decide +kernel)) p2
  have p4 : Certified 22 37 0x27 :=
    @Certified.insert 22 37 0x7 42 (by decide) (fromMarked ⟨42,20,3,13,1,1,true,true⟩ (by decide +kernel)) p3
  have p5 : Certified 22 37 0x67 :=
    @Certified.insert 22 37 0x27 43 (by decide) (fromHom ⟨43,21,4,6,1,1,2,1,2⟩ (by decide +kernel)) p4
  exact p5

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed23 : Certified 23 39 0x7f := by
  have p0 : Certified 23 39 0 := .nil
  have p1 : Certified 23 39 0x1 :=
    @Certified.insert 23 39 0x0 39 (by decide) (fromMarked ⟨39,16,3,12,1,1,true,true⟩ (by decide +kernel)) p0
  have p2 : Certified 23 39 0x3 :=
    @Certified.insert 23 39 0x1 40 (by decide) (fromMarked ⟨40,17,3,9,3,9,false,false⟩ (by decide +kernel)) p1
  have p3 : Certified 23 39 0x7 :=
    @Certified.insert 23 39 0x3 41 (by decide) (fromMarked ⟨41,18,3,10,0,10,false,false⟩ (by decide +kernel)) p2
  have p4 : Certified 23 39 0xf :=
    @Certified.insert 23 39 0x7 42 (by decide) (fromMarked ⟨42,19,2,13,2,13,false,false⟩ (by decide +kernel)) p3
  have p5 : Certified 23 39 0x1f :=
    @Certified.insert 23 39 0xf 43 (by decide) (fromMarked ⟨43,20,2,14,0,14,false,false⟩ (by decide +kernel)) p4
  have p6 : Certified 23 39 0x3f :=
    @Certified.insert 23 39 0x1f 44 (by decide) (fromMarked ⟨44,21,2,14,1,14,true,false⟩ (by decide +kernel)) p5
  have p7 : Certified 23 39 0x7f :=
    @Certified.insert 23 39 0x3f 45 (by decide) (fromMarked ⟨45,22,3,14,1,1,true,true⟩ (by decide +kernel)) p6
  exact p7

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed24 : Certified 24 40 0xff := by
  have p0 : Certified 24 40 0 := .nil
  have p1 : Certified 24 40 0x1 :=
    @Certified.insert 24 40 0x0 40 (by decide) (fromHom ⟨40,16,2,7,1,2,2,1,2⟩ (by decide +kernel)) p0
  have p2 : Certified 24 40 0x3 :=
    @Certified.insert 24 40 0x1 41 (by decide) (fromHom ⟨41,17,2,8,1,2,2,2,1⟩ (by decide +kernel)) p1
  have p3 : Certified 24 40 0x7 :=
    @Certified.insert 24 40 0x3 42 (by decide) (fromHom ⟨42,18,4,6,2,2,1,2,2⟩ (by decide +kernel)) p2
  have p4 : Certified 24 40 0xf :=
    @Certified.insert 24 40 0x7 43 (by decide) (fromHom ⟨43,19,5,5,1,1,2,2,2⟩ (by decide +kernel)) p3
  have p5 : Certified 24 40 0x1f :=
    @Certified.insert 24 40 0xf 44 (by decide) (fromHom ⟨44,20,4,7,2,1,1,2,2⟩ (by decide +kernel)) p4
  have p6 : Certified 24 40 0x3f :=
    @Certified.insert 24 40 0x1f 45 (by decide) (fromHom ⟨45,21,5,7,2,2,2,2,1⟩ (by decide +kernel)) p5
  have p7 : Certified 24 40 0x7f :=
    @Certified.insert 24 40 0x3f 46 (by decide) (fromHom ⟨46,22,5,8,2,2,2,1,1⟩ (by decide +kernel)) p6
  have p8 : Certified 24 40 0xff :=
    @Certified.insert 24 40 0x7f 47 (by decide) (fromHom ⟨47,23,4,6,0,1,2,2,2⟩ (by decide +kernel)) p7
  exact p8

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed25 : Certified 25 42 0x7f := by
  have p0 : Certified 25 42 0 := .nil
  have p1 : Certified 25 42 0x1 :=
    @Certified.insert 25 42 0x0 42 (by decide) (fromMarked ⟨42,17,2,13,2,13,false,false⟩ (by decide +kernel)) p0
  have p2 : Certified 25 42 0x3 :=
    @Certified.insert 25 42 0x1 43 (by decide) (fromMarked ⟨43,18,2,14,0,14,false,false⟩ (by decide +kernel)) p1
  have p3 : Certified 25 42 0x7 :=
    @Certified.insert 25 42 0x3 44 (by decide) (fromMarked ⟨44,19,2,14,1,14,true,false⟩ (by decide +kernel)) p2
  have p4 : Certified 25 42 0xf :=
    @Certified.insert 25 42 0x7 45 (by decide) (fromMarked ⟨45,20,3,14,1,1,true,true⟩ (by decide +kernel)) p3
  have p5 : Certified 25 42 0x1f :=
    @Certified.insert 25 42 0xf 46 (by decide) (fromMarked ⟨46,21,3,11,1,11,true,false⟩ (by decide +kernel)) p4
  have p6 : Certified 25 42 0x3f :=
    @Certified.insert 25 42 0x1f 47 (by decide) (fromMarked ⟨47,22,4,11,1,1,true,true⟩ (by decide +kernel)) p5
  have p7 : Certified 25 42 0x7f :=
    @Certified.insert 25 42 0x3f 48 (by decide) (fromMarked ⟨48,23,2,15,2,15,false,false⟩ (by decide +kernel)) p6
  exact p7

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed26 : Certified 26 44 0x3 := by
  have p0 : Certified 26 44 0 := .nil
  have p1 : Certified 26 44 0x1 :=
    @Certified.insert 26 44 0x0 44 (by decide) (fromHom ⟨44,18,2,7,0,1,2,2,2⟩ (by decide +kernel)) p0
  have p2 : Certified 26 44 0x3 :=
    @Certified.insert 26 44 0x1 45 (by decide) (fromMarked ⟨45,19,2,14,2,14,false,false⟩ (by decide +kernel)) p1
  exact p2

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed27 : Certified 27 45 0x3f := by
  have p0 : Certified 27 45 0 := .nil
  have p1 : Certified 27 45 0x1 :=
    @Certified.insert 27 45 0x0 45 (by decide) (fromMarked ⟨45,18,3,11,0,11,false,false⟩ (by decide +kernel)) p0
  have p2 : Certified 27 45 0x3 :=
    @Certified.insert 27 45 0x1 46 (by decide) (fromMarked ⟨46,19,3,11,1,11,true,false⟩ (by decide +kernel)) p1
  have p3 : Certified 27 45 0x7 :=
    @Certified.insert 27 45 0x3 47 (by decide) (fromMarked ⟨47,20,4,11,1,1,true,true⟩ (by decide +kernel)) p2
  have p4 : Certified 27 45 0xf :=
    @Certified.insert 27 45 0x7 48 (by decide) (fromHom ⟨48,21,1,9,0,1,2,1,2⟩ (by decide +kernel)) p3
  have p5 : Certified 27 45 0x1f :=
    @Certified.insert 27 45 0xf 49 (by decide) (fromMarked ⟨49,22,4,9,3,9,false,false⟩ (by decide +kernel)) p4
  have p6 : Certified 27 45 0x3f :=
    @Certified.insert 27 45 0x1f 50 (by decide) (fromMarked ⟨50,23,4,10,0,9,false,false⟩ (by decide +kernel)) p5
  exact p6

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed30 : Certified 30 50 0x3ff := by
  have p0 : Certified 30 50 0 := .nil
  have p1 : Certified 30 50 0x1 :=
    @Certified.insert 30 50 0x0 50 (by decide) (fromMarked ⟨50,20,6,7,0,7,false,false⟩ (by decide +kernel)) p0
  have p2 : Certified 30 50 0x3 :=
    @Certified.insert 30 50 0x1 51 (by decide) (fromMarked ⟨51,21,6,7,1,7,true,false⟩ (by decide +kernel)) p1
  have p3 : Certified 30 50 0x7 :=
    @Certified.insert 30 50 0x3 52 (by decide) (fromMarked ⟨52,22,7,7,1,1,true,true⟩ (by decide +kernel)) p2
  have p4 : Certified 30 50 0xf :=
    @Certified.insert 30 50 0x7 53 (by decide) (fromHom ⟨53,23,2,8,0,0,2,2,2⟩ (by decide +kernel)) p3
  have p5 : Certified 30 50 0x1f :=
    @Certified.insert 30 50 0xf 54 (by decide) (fromHom ⟨54,24,2,8,0,1,2,2,2⟩ (by decide +kernel)) p4
  have p6 : Certified 30 50 0x3f :=
    @Certified.insert 30 50 0x1f 55 (by decide) (fromHom ⟨55,25,1,9,0,0,2,2,2⟩ (by decide +kernel)) p5
  have p7 : Certified 30 50 0x7f :=
    @Certified.insert 30 50 0x3f 56 (by decide) (fromMarked ⟨56,26,6,7,6,7,false,false⟩ (by decide +kernel)) p6
  have p8 : Certified 30 50 0xff :=
    @Certified.insert 30 50 0x7f 57 (by decide) (fromMarked ⟨57,27,6,8,0,8,false,false⟩ (by decide +kernel)) p7
  have p9 : Certified 30 50 0x1ff :=
    @Certified.insert 30 50 0xff 58 (by decide) (fromMarked ⟨58,28,6,8,1,8,false,false⟩ (by decide +kernel)) p8
  have p10 : Certified 30 50 0x3ff :=
    @Certified.insert 30 50 0x1ff 59 (by decide) (fromMarked ⟨59,29,7,8,1,1,false,true⟩ (by decide +kernel)) p9
  exact p10

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed31 : Certified 31 52 0x3ff := by
  have p0 : Certified 31 52 0 := .nil
  have p1 : Certified 31 52 0x1 :=
    @Certified.insert 31 52 0x0 52 (by decide) (fromMarked ⟨52,21,4,10,1,10,true,false⟩ (by decide +kernel)) p0
  have p2 : Certified 31 52 0x3 :=
    @Certified.insert 31 52 0x1 53 (by decide) (fromMarked ⟨53,22,5,10,1,1,true,true⟩ (by decide +kernel)) p1
  have p3 : Certified 31 52 0x7 :=
    @Certified.insert 31 52 0x3 54 (by decide) (fromMarked ⟨54,23,2,17,2,17,false,false⟩ (by decide +kernel)) p2
  have p4 : Certified 31 52 0xf :=
    @Certified.insert 31 52 0x7 55 (by decide) (fromMarked ⟨55,24,2,18,0,18,false,false⟩ (by decide +kernel)) p3
  have p5 : Certified 31 52 0x1f :=
    @Certified.insert 31 52 0xf 56 (by decide) (fromMarked ⟨56,25,2,18,1,18,true,false⟩ (by decide +kernel)) p4
  have p6 : Certified 31 52 0x3f :=
    @Certified.insert 31 52 0x1f 57 (by decide) (fromMarked ⟨57,26,3,18,1,1,true,true⟩ (by decide +kernel)) p5
  have p7 : Certified 31 52 0x7f :=
    @Certified.insert 31 52 0x3f 58 (by decide) (fromMarked ⟨58,27,3,14,1,14,true,false⟩ (by decide +kernel)) p6
  have p8 : Certified 31 52 0xff :=
    @Certified.insert 31 52 0x7f 59 (by decide) (fromMarked ⟨59,28,4,14,1,1,true,true⟩ (by decide +kernel)) p7
  have p9 : Certified 31 52 0x1ff :=
    @Certified.insert 31 52 0xff 60 (by decide) (fromMarked ⟨60,29,2,19,2,19,false,false⟩ (by decide +kernel)) p8
  have p10 : Certified 31 52 0x3ff :=
    @Certified.insert 31 52 0x1ff 61 (by decide) (fromMarked ⟨61,30,2,20,0,20,false,false⟩ (by decide +kernel)) p9
  exact p10

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed32 : Certified 32 54 0x3ff := by
  have p0 : Certified 32 54 0 := .nil
  have p1 : Certified 32 54 0x1 :=
    @Certified.insert 32 54 0x0 54 (by decide) (fromMarked ⟨54,22,3,17,1,1,true,true⟩ (by decide +kernel)) p0
  have p2 : Certified 32 54 0x3 :=
    @Certified.insert 32 54 0x1 55 (by decide) (fromMarked ⟨55,23,4,11,0,10,false,false⟩ (by decide +kernel)) p1
  have p3 : Certified 32 54 0x7 :=
    @Certified.insert 32 54 0x3 56 (by decide) (fromMarked ⟨56,24,4,11,0,11,false,false⟩ (by decide +kernel)) p2
  have p4 : Certified 32 54 0xf :=
    @Certified.insert 32 54 0x7 57 (by decide) (fromMarked ⟨57,25,2,18,2,18,false,false⟩ (by decide +kernel)) p3
  have p5 : Certified 32 54 0x1f :=
    @Certified.insert 32 54 0xf 58 (by decide) (fromMarked ⟨58,26,2,19,0,19,false,false⟩ (by decide +kernel)) p4
  have p6 : Certified 32 54 0x3f :=
    @Certified.insert 32 54 0x1f 59 (by decide) (fromMarked ⟨59,27,2,19,1,19,true,false⟩ (by decide +kernel)) p5
  have p7 : Certified 32 54 0x7f :=
    @Certified.insert 32 54 0x3f 60 (by decide) (fromMarked ⟨60,28,3,19,1,1,true,true⟩ (by decide +kernel)) p6
  have p8 : Certified 32 54 0xff :=
    @Certified.insert 32 54 0x7f 61 (by decide) (fromHom ⟨61,29,4,7,2,2,2,1,2⟩ (by decide +kernel)) p7
  have p9 : Certified 32 54 0x1ff :=
    @Certified.insert 32 54 0xff 62 (by decide) (fromHom ⟨62,30,3,8,0,1,2,2,2⟩ (by decide +kernel)) p8
  have p10 : Certified 32 54 0x3ff :=
    @Certified.insert 32 54 0x1ff 63 (by decide) (fromMarked ⟨63,31,2,20,2,20,false,false⟩ (by decide +kernel)) p9
  exact p10

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed33 : Certified 33 55 0x7ff := by
  have p0 : Certified 33 55 0 := .nil
  have p1 : Certified 33 55 0x1 :=
    @Certified.insert 33 55 0x0 55 (by decide) (fromMarked ⟨55,22,4,13,1,1,true,true⟩ (by decide +kernel)) p0
  have p2 : Certified 33 55 0x3 :=
    @Certified.insert 33 55 0x1 56 (by decide) (fromMarked ⟨56,23,3,13,3,13,false,false⟩ (by decide +kernel)) p1
  have p3 : Certified 33 55 0x7 :=
    @Certified.insert 33 55 0x3 57 (by decide) (fromMarked ⟨57,24,3,14,0,14,false,false⟩ (by decide +kernel)) p2
  have p4 : Certified 33 55 0xf :=
    @Certified.insert 33 55 0x7 58 (by decide) (fromMarked ⟨58,25,3,14,1,14,true,false⟩ (by decide +kernel)) p3
  have p5 : Certified 33 55 0x1f :=
    @Certified.insert 33 55 0xf 59 (by decide) (fromMarked ⟨59,26,4,14,1,1,true,true⟩ (by decide +kernel)) p4
  have p6 : Certified 33 55 0x3f :=
    @Certified.insert 33 55 0x1f 60 (by decide) (fromHom ⟨60,27,3,8,2,2,2,1,2⟩ (by decide +kernel)) p5
  have p7 : Certified 33 55 0x7f :=
    @Certified.insert 33 55 0x3f 61 (by decide) (fromHom ⟨61,28,4,7,2,2,2,1,2⟩ (by decide +kernel)) p6
  have p8 : Certified 33 55 0xff :=
    @Certified.insert 33 55 0x7f 62 (by decide) (fromHom ⟨62,29,5,6,2,0,2,2,2⟩ (by decide +kernel)) p7
  have p9 : Certified 33 55 0x1ff :=
    @Certified.insert 33 55 0xff 63 (by decide) (fromHom ⟨63,30,3,8,1,1,2,2,2⟩ (by decide +kernel)) p8
  have p10 : Certified 33 55 0x3ff :=
    @Certified.insert 33 55 0x1ff 64 (by decide) (fromMarked ⟨64,31,3,15,3,15,false,false⟩ (by decide +kernel)) p9
  have p11 : Certified 33 55 0x7ff :=
    @Certified.insert 33 55 0x3ff 65 (by decide) (fromMarked ⟨65,32,3,16,0,16,false,false⟩ (by decide +kernel)) p10
  exact p11

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed34 : Certified 34 57 0x79 := by
  have p0 : Certified 34 57 0 := .nil
  have p1 : Certified 34 57 0x1 :=
    @Certified.insert 34 57 0x0 57 (by decide) (fromMarked ⟨57,23,2,18,2,18,false,false⟩ (by decide +kernel)) p0
  have p2 : Certified 34 57 0x9 :=
    @Certified.insert 34 57 0x1 60 (by decide) (fromMarked ⟨60,26,3,19,1,1,true,true⟩ (by decide +kernel)) p1
  have p3 : Certified 34 57 0x19 :=
    @Certified.insert 34 57 0x9 61 (by decide) (fromMarked ⟨61,27,4,12,0,12,false,false⟩ (by decide +kernel)) p2
  have p4 : Certified 34 57 0x39 :=
    @Certified.insert 34 57 0x19 62 (by decide) (fromMarked ⟨62,28,4,12,1,12,true,false⟩ (by decide +kernel)) p3
  have p5 : Certified 34 57 0x79 :=
    @Certified.insert 34 57 0x39 63 (by decide) (fromMarked ⟨63,29,2,20,2,20,false,false⟩ (by decide +kernel)) p4
  exact p5

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed35 : Certified 35 59 0xff := by
  have p0 : Certified 35 59 0 := .nil
  have p1 : Certified 35 59 0x1 :=
    @Certified.insert 35 59 0x0 59 (by decide) (fromHom ⟨59,24,4,7,1,1,2,2,2⟩ (by decide +kernel)) p0
  have p2 : Certified 35 59 0x3 :=
    @Certified.insert 35 59 0x1 60 (by decide) (fromMarked ⟨60,25,2,19,2,19,false,false⟩ (by decide +kernel)) p1
  have p3 : Certified 35 59 0x7 :=
    @Certified.insert 35 59 0x3 61 (by decide) (fromMarked ⟨61,26,2,20,0,20,false,false⟩ (by decide +kernel)) p2
  have p4 : Certified 35 59 0xf :=
    @Certified.insert 35 59 0x7 62 (by decide) (fromMarked ⟨62,27,2,20,1,20,true,false⟩ (by decide +kernel)) p3
  have p5 : Certified 35 59 0x1f :=
    @Certified.insert 35 59 0xf 63 (by decide) (fromMarked ⟨63,28,3,20,1,1,true,true⟩ (by decide +kernel)) p4
  have p6 : Certified 35 59 0x3f :=
    @Certified.insert 35 59 0x1f 64 (by decide) (fromMarked ⟨64,29,3,15,3,15,false,false⟩ (by decide +kernel)) p5
  have p7 : Certified 35 59 0x7f :=
    @Certified.insert 35 59 0x3f 65 (by decide) (fromMarked ⟨65,30,3,16,0,16,false,false⟩ (by decide +kernel)) p6
  have p8 : Certified 35 59 0xff :=
    @Certified.insert 35 59 0x7f 66 (by decide) (fromMarked ⟨66,31,2,21,2,21,false,false⟩ (by decide +kernel)) p7
  exact p8

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed36 : Certified 36 60 0xfff := by
  have p0 : Certified 36 60 0 := .nil
  have p1 : Certified 36 60 0x1 :=
    @Certified.insert 36 60 0x0 60 (by decide) (fromHom ⟨60,24,2,11,0,2,2,1,1⟩ (by decide +kernel)) p0
  have p2 : Certified 36 60 0x3 :=
    @Certified.insert 36 60 0x1 61 (by decide) (fromHom ⟨61,25,3,8,0,0,2,2,2⟩ (by decide +kernel)) p1
  have p3 : Certified 36 60 0x7 :=
    @Certified.insert 36 60 0x3 62 (by decide) (fromHom ⟨62,26,3,8,0,1,2,2,2⟩ (by decide +kernel)) p2
  have p4 : Certified 36 60 0xf :=
    @Certified.insert 36 60 0x7 63 (by decide) (fromHom ⟨63,27,3,8,1,1,2,2,2⟩ (by decide +kernel)) p3
  have p5 : Certified 36 60 0x1f :=
    @Certified.insert 36 60 0xf 64 (by decide) (fromHom ⟨64,28,4,8,1,1,2,1,2⟩ (by decide +kernel)) p4
  have p6 : Certified 36 60 0x3f :=
    @Certified.insert 36 60 0x1f 65 (by decide) (fromMarked ⟨65,29,4,12,4,12,false,false⟩ (by decide +kernel)) p5
  have p7 : Certified 36 60 0x7f :=
    @Certified.insert 36 60 0x3f 66 (by decide) (fromMarked ⟨66,30,4,13,0,13,false,false⟩ (by decide +kernel)) p6
  have p8 : Certified 36 60 0xff :=
    @Certified.insert 36 60 0x7f 67 (by decide) (fromMarked ⟨67,31,4,13,1,13,true,false⟩ (by decide +kernel)) p7
  have p9 : Certified 36 60 0x1ff :=
    @Certified.insert 36 60 0xff 68 (by decide) (fromMarked ⟨68,32,5,13,1,1,true,true⟩ (by decide +kernel)) p8
  have p10 : Certified 36 60 0x3ff :=
    @Certified.insert 36 60 0x1ff 69 (by decide) (fromMarked ⟨69,33,6,9,5,9,false,false⟩ (by decide +kernel)) p9
  have p11 : Certified 36 60 0x7ff :=
    @Certified.insert 36 60 0x3ff 70 (by decide) (fromMarked ⟨70,34,4,13,4,13,false,false⟩ (by decide +kernel)) p10
  have p12 : Certified 36 60 0xfff :=
    @Certified.insert 36 60 0x7ff 71 (by decide) (fromMarked ⟨71,35,4,14,0,14,false,false⟩ (by decide +kernel)) p11
  exact p12

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed37 : Certified 37 62 0x1f := by
  have p0 : Certified 37 62 0 := .nil
  have p1 : Certified 37 62 0x1 :=
    @Certified.insert 37 62 0x0 62 (by decide) (fromMarked ⟨62,25,2,20,1,20,true,false⟩ (by decide +kernel)) p0
  have p2 : Certified 37 62 0x3 :=
    @Certified.insert 37 62 0x1 63 (by decide) (fromMarked ⟨63,26,3,20,1,1,true,true⟩ (by decide +kernel)) p1
  have p3 : Certified 37 62 0x7 :=
    @Certified.insert 37 62 0x3 64 (by decide) (fromMarked ⟨64,27,6,9,0,9,false,false⟩ (by decide +kernel)) p2
  have p4 : Certified 37 62 0xf :=
    @Certified.insert 37 62 0x7 65 (by decide) (fromMarked ⟨65,28,6,9,1,9,true,false⟩ (by decide +kernel)) p3
  have p5 : Certified 37 62 0x1f :=
    @Certified.insert 37 62 0xf 66 (by decide) (fromMarked ⟨66,29,2,21,2,21,false,false⟩ (by decide +kernel)) p4
  exact p5

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed39 : Certified 39 65 0x1c3f := by
  have p0 : Certified 39 65 0 := .nil
  have p1 : Certified 39 65 0x1 :=
    @Certified.insert 39 65 0x0 65 (by decide) (fromMarked ⟨65,26,3,16,0,16,false,false⟩ (by decide +kernel)) p0
  have p2 : Certified 39 65 0x3 :=
    @Certified.insert 39 65 0x1 66 (by decide) (fromMarked ⟨66,27,3,16,1,16,true,false⟩ (by decide +kernel)) p1
  have p3 : Certified 39 65 0x7 :=
    @Certified.insert 39 65 0x3 67 (by decide) (fromMarked ⟨67,28,4,16,1,1,true,true⟩ (by decide +kernel)) p2
  have p4 : Certified 39 65 0xf :=
    @Certified.insert 39 65 0x7 68 (by decide) (fromMarked ⟨68,29,3,16,3,16,false,false⟩ (by decide +kernel)) p3
  have p5 : Certified 39 65 0x1f :=
    @Certified.insert 39 65 0xf 69 (by decide) (fromMarked ⟨69,30,3,17,0,17,false,false⟩ (by decide +kernel)) p4
  have p6 : Certified 39 65 0x3f :=
    @Certified.insert 39 65 0x1f 70 (by decide) (fromMarked ⟨70,31,3,17,1,17,true,false⟩ (by decide +kernel)) p5
  have p7 : Certified 39 65 0x43f :=
    @Certified.insert 39 65 0x3f 75 (by decide) (fromMarked ⟨75,36,8,9,1,1,false,true⟩ (by decide +kernel)) p6
  have p8 : Certified 39 65 0xc3f :=
    @Certified.insert 39 65 0x43f 76 (by decide) (fromMarked ⟨76,37,3,18,3,18,false,false⟩ (by decide +kernel)) p7
  have p9 : Certified 39 65 0x1c3f :=
    @Certified.insert 39 65 0xc3f 77 (by decide) (fromMarked ⟨77,38,3,19,0,19,false,false⟩ (by decide +kernel)) p8
  exact p9

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed42 : Certified 42 70 0x3fff := by
  have p0 : Certified 42 70 0 := .nil
  have p1 : Certified 42 70 0x1 :=
    @Certified.insert 42 70 0x0 70 (by decide) (fromHom ⟨70,28,2,10,1,2,2,1,2⟩ (by decide +kernel)) p0
  have p2 : Certified 42 70 0x3 :=
    @Certified.insert 42 70 0x1 71 (by decide) (fromHom ⟨71,29,3,9,2,2,2,1,2⟩ (by decide +kernel)) p1
  have p3 : Certified 42 70 0x7 :=
    @Certified.insert 42 70 0x3 72 (by decide) (fromHom ⟨72,30,6,7,0,1,2,2,2⟩ (by decide +kernel)) p2
  have p4 : Certified 42 70 0xf :=
    @Certified.insert 42 70 0x7 73 (by decide) (fromHom ⟨73,31,6,7,1,1,2,2,2⟩ (by decide +kernel)) p3
  have p5 : Certified 42 70 0x1f :=
    @Certified.insert 42 70 0xf 74 (by decide) (fromHom ⟨74,32,3,11,2,2,2,2,1⟩ (by decide +kernel)) p4
  have p6 : Certified 42 70 0x3f :=
    @Certified.insert 42 70 0x1f 75 (by decide) (fromHom ⟨75,33,3,12,2,2,2,1,1⟩ (by decide +kernel)) p5
  have p7 : Certified 42 70 0x7f :=
    @Certified.insert 42 70 0x3f 76 (by decide) (fromHom ⟨76,34,4,12,2,1,2,1,1⟩ (by decide +kernel)) p6
  have p8 : Certified 42 70 0xff :=
    @Certified.insert 42 70 0x7f 77 (by decide) (fromHom ⟨77,35,5,8,0,0,2,2,2⟩ (by decide +kernel)) p7
  have p9 : Certified 42 70 0x1ff :=
    @Certified.insert 42 70 0xff 78 (by decide) (fromHom ⟨78,36,5,8,0,1,2,2,2⟩ (by decide +kernel)) p8
  have p10 : Certified 42 70 0x3ff :=
    @Certified.insert 42 70 0x1ff 79 (by decide) (fromMarked ⟨79,37,4,15,3,15,false,false⟩ (by decide +kernel)) p9
  have p11 : Certified 42 70 0x7ff :=
    @Certified.insert 42 70 0x3ff 80 (by decide) (fromMarked ⟨80,38,4,16,0,15,false,false⟩ (by decide +kernel)) p10
  have p12 : Certified 42 70 0xfff :=
    @Certified.insert 42 70 0x7ff 81 (by decide) (fromMarked ⟨81,39,4,16,0,16,false,false⟩ (by decide +kernel)) p11
  have p13 : Certified 42 70 0x1fff :=
    @Certified.insert 42 70 0xfff 82 (by decide) (fromMarked ⟨82,40,4,16,1,16,true,false⟩ (by decide +kernel)) p12
  have p14 : Certified 42 70 0x3fff :=
    @Certified.insert 42 70 0x1fff 83 (by decide) (fromMarked ⟨83,41,5,16,1,1,true,true⟩ (by decide +kernel)) p13
  exact p14

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed43 : Certified 43 72 0x1ff := by
  have p0 : Certified 43 72 0 := .nil
  have p1 : Certified 43 72 0x1 :=
    @Certified.insert 43 72 0x0 72 (by decide) (fromMarked ⟨72,29,2,23,2,23,false,false⟩ (by decide +kernel)) p0
  have p2 : Certified 43 72 0x3 :=
    @Certified.insert 43 72 0x1 73 (by decide) (fromMarked ⟨73,30,2,24,0,24,false,false⟩ (by decide +kernel)) p1
  have p3 : Certified 43 72 0x7 :=
    @Certified.insert 43 72 0x3 74 (by decide) (fromMarked ⟨74,31,2,24,1,24,true,false⟩ (by decide +kernel)) p2
  have p4 : Certified 43 72 0xf :=
    @Certified.insert 43 72 0x7 75 (by decide) (fromMarked ⟨75,32,3,24,1,1,true,true⟩ (by decide +kernel)) p3
  have p5 : Certified 43 72 0x1f :=
    @Certified.insert 43 72 0xf 76 (by decide) (fromMarked ⟨76,33,6,10,6,9,false,false⟩ (by decide +kernel)) p4
  have p6 : Certified 43 72 0x3f :=
    @Certified.insert 43 72 0x1f 77 (by decide) (fromMarked ⟨77,34,6,11,0,10,false,false⟩ (by decide +kernel)) p5
  have p7 : Certified 43 72 0x7f :=
    @Certified.insert 43 72 0x3f 78 (by decide) (fromMarked ⟨78,35,2,25,2,25,false,false⟩ (by decide +kernel)) p6
  have p8 : Certified 43 72 0xff :=
    @Certified.insert 43 72 0x7f 79 (by decide) (fromMarked ⟨79,36,2,26,0,26,false,false⟩ (by decide +kernel)) p7
  have p9 : Certified 43 72 0x1ff :=
    @Certified.insert 43 72 0xff 80 (by decide) (fromMarked ⟨80,37,2,26,1,26,true,false⟩ (by decide +kernel)) p8
  exact p9

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed44 : Certified 44 74 0x3 := by
  have p0 : Certified 44 74 0 := .nil
  have p1 : Certified 44 74 0x1 :=
    @Certified.insert 44 74 0x0 74 (by decide) (fromHom ⟨74,30,3,9,0,1,2,2,2⟩ (by decide +kernel)) p0
  have p2 : Certified 44 74 0x3 :=
    @Certified.insert 44 74 0x1 75 (by decide) (fromMarked ⟨75,31,2,24,2,24,false,false⟩ (by decide +kernel)) p1
  exact p2

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed45 : Certified 45 75 0x7fff := by
  have p0 : Certified 45 75 0 := .nil
  have p1 : Certified 45 75 0x1 :=
    @Certified.insert 45 75 0x0 75 (by decide) (fromHom ⟨75,30,3,9,1,1,2,2,2⟩ (by decide +kernel)) p0
  have p2 : Certified 45 75 0x3 :=
    @Certified.insert 45 75 0x1 76 (by decide) (fromMarked ⟨76,31,3,18,3,18,false,false⟩ (by decide +kernel)) p1
  have p3 : Certified 45 75 0x7 :=
    @Certified.insert 45 75 0x3 77 (by decide) (fromMarked ⟨77,32,3,19,0,19,false,false⟩ (by decide +kernel)) p2
  have p4 : Certified 45 75 0xf :=
    @Certified.insert 45 75 0x7 78 (by decide) (fromMarked ⟨78,33,3,19,1,19,true,false⟩ (by decide +kernel)) p3
  have p5 : Certified 45 75 0x1f :=
    @Certified.insert 45 75 0xf 79 (by decide) (fromMarked ⟨79,34,4,19,1,1,true,true⟩ (by decide +kernel)) p4
  have p6 : Certified 45 75 0x3f :=
    @Certified.insert 45 75 0x1f 80 (by decide) (fromMarked ⟨80,35,3,19,3,19,false,false⟩ (by decide +kernel)) p5
  have p7 : Certified 45 75 0x7f :=
    @Certified.insert 45 75 0x3f 81 (by decide) (fromMarked ⟨81,36,3,20,0,20,false,false⟩ (by decide +kernel)) p6
  have p8 : Certified 45 75 0xff :=
    @Certified.insert 45 75 0x7f 82 (by decide) (fromMarked ⟨82,37,3,20,1,20,true,false⟩ (by decide +kernel)) p7
  have p9 : Certified 45 75 0x1ff :=
    @Certified.insert 45 75 0xff 83 (by decide) (fromMarked ⟨83,38,4,20,1,1,true,true⟩ (by decide +kernel)) p8
  have p10 : Certified 45 75 0x3ff :=
    @Certified.insert 45 75 0x1ff 84 (by decide) (fromMarked ⟨84,39,6,12,0,11,false,false⟩ (by decide +kernel)) p9
  have p11 : Certified 45 75 0x7ff :=
    @Certified.insert 45 75 0x3ff 85 (by decide) (fromMarked ⟨85,40,6,12,0,12,false,false⟩ (by decide +kernel)) p10
  have p12 : Certified 45 75 0xfff :=
    @Certified.insert 45 75 0x7ff 86 (by decide) (fromMarked ⟨86,41,6,12,1,12,true,false⟩ (by decide +kernel)) p11
  have p13 : Certified 45 75 0x1fff :=
    @Certified.insert 45 75 0xfff 87 (by decide) (fromMarked ⟨87,42,7,12,1,1,true,true⟩ (by decide +kernel)) p12
  have p14 : Certified 45 75 0x3fff :=
    @Certified.insert 45 75 0x1fff 88 (by decide) (fromMarked ⟨88,43,3,21,3,21,false,false⟩ (by decide +kernel)) p13
  have p15 : Certified 45 75 0x7fff :=
    @Certified.insert 45 75 0x3fff 89 (by decide) (fromMarked ⟨89,44,3,22,0,22,false,false⟩ (by decide +kernel)) p14
  exact p15

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed47 : Certified 47 79 0x3f := by
  have p0 : Certified 47 79 0 := .nil
  have p1 : Certified 47 79 0x1 :=
    @Certified.insert 47 79 0x0 79 (by decide) (fromMarked ⟨79,32,2,26,0,26,false,false⟩ (by decide +kernel)) p0
  have p2 : Certified 47 79 0x3 :=
    @Certified.insert 47 79 0x1 80 (by decide) (fromMarked ⟨80,33,2,26,1,26,true,false⟩ (by decide +kernel)) p1
  have p3 : Certified 47 79 0x7 :=
    @Certified.insert 47 79 0x3 81 (by decide) (fromMarked ⟨81,34,3,26,1,1,true,true⟩ (by decide +kernel)) p2
  have p4 : Certified 47 79 0xf :=
    @Certified.insert 47 79 0x7 82 (by decide) (fromMarked ⟨82,35,7,10,1,10,false,false⟩ (by decide +kernel)) p3
  have p5 : Certified 47 79 0x1f :=
    @Certified.insert 47 79 0xf 83 (by decide) (fromMarked ⟨83,36,8,10,1,1,false,true⟩ (by decide +kernel)) p4
  have p6 : Certified 47 79 0x3f :=
    @Certified.insert 47 79 0x1f 84 (by decide) (fromMarked ⟨84,37,2,27,2,27,false,false⟩ (by decide +kernel)) p5
  exact p6

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed48 : Certified 48 80 0xf03f := by
  have p0 : Certified 48 80 0 := .nil
  have p1 : Certified 48 80 0x1 :=
    @Certified.insert 48 80 0x0 80 (by decide) (fromMarked ⟨80,32,7,11,1,1,true,true⟩ (by decide +kernel)) p0
  have p2 : Certified 48 80 0x3 :=
    @Certified.insert 48 80 0x1 81 (by decide) (fromMarked ⟨81,33,8,8,8,8,false,false⟩ (by decide +kernel)) p1
  have p3 : Certified 48 80 0x7 :=
    @Certified.insert 48 80 0x3 82 (by decide) (fromMarked ⟨82,34,8,9,0,9,false,false⟩ (by decide +kernel)) p2
  have p4 : Certified 48 80 0xf :=
    @Certified.insert 48 80 0x7 83 (by decide) (fromMarked ⟨83,35,8,9,1,9,false,false⟩ (by decide +kernel)) p3
  have p5 : Certified 48 80 0x1f :=
    @Certified.insert 48 80 0xf 84 (by decide) (fromMarked ⟨84,36,9,9,1,1,false,true⟩ (by decide +kernel)) p4
  have p6 : Certified 48 80 0x3f :=
    @Certified.insert 48 80 0x1f 85 (by decide) (fromMarked ⟨85,37,4,16,4,16,false,false⟩ (by decide +kernel)) p5
  have p7 : Certified 48 80 0x103f :=
    @Certified.insert 48 80 0x3f 92 (by decide) (fromMarked ⟨92,44,6,13,0,13,false,false⟩ (by decide +kernel)) p6
  have p8 : Certified 48 80 0x303f :=
    @Certified.insert 48 80 0x103f 93 (by decide) (fromMarked ⟨93,45,6,13,1,13,true,false⟩ (by decide +kernel)) p7
  have p9 : Certified 48 80 0x703f :=
    @Certified.insert 48 80 0x303f 94 (by decide) (fromMarked ⟨94,46,4,18,3,18,false,false⟩ (by decide +kernel)) p8
  have p10 : Certified 48 80 0xf03f :=
    @Certified.insert 48 80 0x703f 95 (by decide) (fromMarked ⟨95,47,4,19,0,18,false,false⟩ (by decide +kernel)) p9
  exact p10

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed51 : Certified 51 85 0x1ffff := by
  have p0 : Certified 51 85 0 := .nil
  have p1 : Certified 51 85 0x1 :=
    @Certified.insert 51 85 0x0 85 (by decide) (fromHom ⟨85,34,3,12,2,2,2,2,0⟩ (by decide +kernel)) p0
  have p2 : Certified 51 85 0x3 :=
    @Certified.insert 51 85 0x1 86 (by decide) (fromHom ⟨86,35,3,10,0,0,2,2,2⟩ (by decide +kernel)) p1
  have p3 : Certified 51 85 0x7 :=
    @Certified.insert 51 85 0x3 87 (by decide) (fromHom ⟨87,36,3,10,0,1,2,2,2⟩ (by decide +kernel)) p2
  have p4 : Certified 51 85 0xf :=
    @Certified.insert 51 85 0x7 88 (by decide) (fromMarked ⟨88,37,3,21,3,21,false,false⟩ (by decide +kernel)) p3
  have p5 : Certified 51 85 0x1f :=
    @Certified.insert 51 85 0xf 89 (by decide) (fromMarked ⟨89,38,3,22,0,22,false,false⟩ (by decide +kernel)) p4
  have p6 : Certified 51 85 0x3f :=
    @Certified.insert 51 85 0x1f 90 (by decide) (fromMarked ⟨90,39,3,22,1,22,true,false⟩ (by decide +kernel)) p5
  have p7 : Certified 51 85 0x7f :=
    @Certified.insert 51 85 0x3f 91 (by decide) (fromMarked ⟨91,40,4,22,1,1,true,true⟩ (by decide +kernel)) p6
  have p8 : Certified 51 85 0xff :=
    @Certified.insert 51 85 0x7f 92 (by decide) (fromMarked ⟨92,41,3,22,3,22,false,false⟩ (by decide +kernel)) p7
  have p9 : Certified 51 85 0x1ff :=
    @Certified.insert 51 85 0xff 93 (by decide) (fromMarked ⟨93,42,3,23,0,23,false,false⟩ (by decide +kernel)) p8
  have p10 : Certified 51 85 0x3ff :=
    @Certified.insert 51 85 0x1ff 94 (by decide) (fromMarked ⟨94,43,3,23,1,23,true,false⟩ (by decide +kernel)) p9
  have p11 : Certified 51 85 0x7ff :=
    @Certified.insert 51 85 0x3ff 95 (by decide) (fromMarked ⟨95,44,4,23,1,1,true,true⟩ (by decide +kernel)) p10
  have p12 : Certified 51 85 0xfff :=
    @Certified.insert 51 85 0x7ff 96 (by decide) (fromHom ⟨96,45,3,11,2,2,2,1,2⟩ (by decide +kernel)) p11
  have p13 : Certified 51 85 0x1fff :=
    @Certified.insert 51 85 0xfff 97 (by decide) (fromMarked ⟨97,46,6,13,5,13,false,false⟩ (by decide +kernel)) p12
  have p14 : Certified 51 85 0x3fff :=
    @Certified.insert 51 85 0x1fff 98 (by decide) (fromMarked ⟨98,47,6,14,0,13,false,false⟩ (by decide +kernel)) p13
  have p15 : Certified 51 85 0x7fff :=
    @Certified.insert 51 85 0x3fff 99 (by decide) (fromMarked ⟨99,48,6,14,0,14,false,false⟩ (by decide +kernel)) p14
  have p16 : Certified 51 85 0xffff :=
    @Certified.insert 51 85 0x7fff 100 (by decide) (fromMarked ⟨100,49,3,24,3,24,false,false⟩ (by decide +kernel)) p15
  have p17 : Certified 51 85 0x1ffff :=
    @Certified.insert 51 85 0xffff 101 (by decide) (fromMarked ⟨101,50,3,25,0,25,false,false⟩ (by decide +kernel)) p16
  exact p17

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed54 : Certified 54 90 0x3ffff := by
  have p0 : Certified 54 90 0 := .nil
  have p1 : Certified 54 90 0x1 :=
    @Certified.insert 54 90 0x0 90 (by decide) (fromMarked ⟨90,36,7,11,1,11,true,false⟩ (by decide +kernel)) p0
  have p2 : Certified 54 90 0x3 :=
    @Certified.insert 54 90 0x1 91 (by decide) (fromMarked ⟨91,37,6,12,6,12,false,false⟩ (by decide +kernel)) p1
  have p3 : Certified 54 90 0x7 :=
    @Certified.insert 54 90 0x3 92 (by decide) (fromMarked ⟨92,38,6,13,0,13,false,false⟩ (by decide +kernel)) p2
  have p4 : Certified 54 90 0xf :=
    @Certified.insert 54 90 0x7 93 (by decide) (fromMarked ⟨93,39,6,13,1,13,false,false⟩ (by decide +kernel)) p3
  have p5 : Certified 54 90 0x1f :=
    @Certified.insert 54 90 0xf 94 (by decide) (fromMarked ⟨94,40,7,13,0,2,false,false⟩ (by decide +kernel)) p4
  have p6 : Certified 54 90 0x3f :=
    @Certified.insert 54 90 0x1f 95 (by decide) (fromMarked ⟨95,41,4,18,4,18,false,false⟩ (by decide +kernel)) p5
  have p7 : Certified 54 90 0x7f :=
    @Certified.insert 54 90 0x3f 96 (by decide) (fromMarked ⟨96,42,4,19,0,19,false,false⟩ (by decide +kernel)) p6
  have p8 : Certified 54 90 0xff :=
    @Certified.insert 54 90 0x7f 97 (by decide) (fromMarked ⟨97,43,4,19,1,19,true,false⟩ (by decide +kernel)) p7
  have p9 : Certified 54 90 0x1ff :=
    @Certified.insert 54 90 0xff 98 (by decide) (fromMarked ⟨98,44,5,19,1,1,true,true⟩ (by decide +kernel)) p8
  have p10 : Certified 54 90 0x3ff :=
    @Certified.insert 54 90 0x1ff 99 (by decide) (fromHom ⟨99,45,6,8,2,2,2,1,2⟩ (by decide +kernel)) p9
  have p11 : Certified 54 90 0x7ff :=
    @Certified.insert 54 90 0x3ff 100 (by decide) (fromMarked ⟨100,46,4,19,4,19,false,false⟩ (by decide +kernel)) p10
  have p12 : Certified 54 90 0xfff :=
    @Certified.insert 54 90 0x7ff 101 (by decide) (fromMarked ⟨101,47,4,20,0,20,false,false⟩ (by decide +kernel)) p11
  have p13 : Certified 54 90 0x1fff :=
    @Certified.insert 54 90 0xfff 102 (by decide) (fromMarked ⟨102,48,4,20,1,20,false,false⟩ (by decide +kernel)) p12
  have p14 : Certified 54 90 0x3fff :=
    @Certified.insert 54 90 0x1fff 103 (by decide) (fromMarked ⟨103,49,5,20,1,1,false,true⟩ (by decide +kernel)) p13
  have p15 : Certified 54 90 0x7fff :=
    @Certified.insert 54 90 0x3fff 104 (by decide) (fromHom ⟨104,50,2,12,0,1,2,2,2⟩ (by decide +kernel)) p14
  have p16 : Certified 54 90 0xffff :=
    @Certified.insert 54 90 0x7fff 105 (by decide) (fromMarked ⟨105,51,6,14,6,14,false,false⟩ (by decide +kernel)) p15
  have p17 : Certified 54 90 0x1ffff :=
    @Certified.insert 54 90 0xffff 106 (by decide) (fromMarked ⟨106,52,6,15,0,15,false,false⟩ (by decide +kernel)) p16
  have p18 : Certified 54 90 0x3ffff :=
    @Certified.insert 54 90 0x1ffff 107 (by decide) (fromMarked ⟨107,53,6,15,1,15,true,false⟩ (by decide +kernel)) p17
  exact p18

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed55 : Certified 55 92 0x7ff := by
  have p0 : Certified 55 92 0 := .nil
  have p1 : Certified 55 92 0x1 :=
    @Certified.insert 55 92 0x0 92 (by decide) (fromMarked ⟨92,37,2,30,1,30,true,false⟩ (by decide +kernel)) p0
  have p2 : Certified 55 92 0x3 :=
    @Certified.insert 55 92 0x1 93 (by decide) (fromMarked ⟨93,38,3,30,1,1,true,true⟩ (by decide +kernel)) p1
  have p3 : Certified 55 92 0x7 :=
    @Certified.insert 55 92 0x3 94 (by decide) (fromMarked ⟨94,39,3,23,1,23,true,false⟩ (by decide +kernel)) p2
  have p4 : Certified 55 92 0xf :=
    @Certified.insert 55 92 0x7 95 (by decide) (fromMarked ⟨95,40,4,23,1,1,true,true⟩ (by decide +kernel)) p3
  have p5 : Certified 55 92 0x1f :=
    @Certified.insert 55 92 0xf 96 (by decide) (fromMarked ⟨96,41,2,31,2,31,false,false⟩ (by decide +kernel)) p4
  have p6 : Certified 55 92 0x3f :=
    @Certified.insert 55 92 0x1f 97 (by decide) (fromMarked ⟨97,42,2,32,0,32,false,false⟩ (by decide +kernel)) p5
  have p7 : Certified 55 92 0x7f :=
    @Certified.insert 55 92 0x3f 98 (by decide) (fromMarked ⟨98,43,2,32,1,32,true,false⟩ (by decide +kernel)) p6
  have p8 : Certified 55 92 0xff :=
    @Certified.insert 55 92 0x7f 99 (by decide) (fromMarked ⟨99,44,3,32,1,1,true,true⟩ (by decide +kernel)) p7
  have p9 : Certified 55 92 0x1ff :=
    @Certified.insert 55 92 0xff 100 (by decide) (fromMarked ⟨100,45,6,14,1,14,true,false⟩ (by decide +kernel)) p8
  have p10 : Certified 55 92 0x3ff :=
    @Certified.insert 55 92 0x1ff 101 (by decide) (fromMarked ⟨101,46,5,16,4,16,false,false⟩ (by decide +kernel)) p9
  have p11 : Certified 55 92 0x7ff :=
    @Certified.insert 55 92 0x3ff 102 (by decide) (fromMarked ⟨102,47,2,33,2,33,false,false⟩ (by decide +kernel)) p10
  exact p11

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed56 : Certified 56 96 0xf := by
  have p0 : Certified 56 96 0 := .nil
  have p1 : Certified 56 96 0x1 :=
    @Certified.insert 56 96 0x0 96 (by decide) (fromMarked ⟨96,40,3,31,1,1,true,true⟩ (by decide +kernel)) p0
  have p2 : Certified 56 96 0x3 :=
    @Certified.insert 56 96 0x1 97 (by decide) (fromHom ⟨97,41,2,14,1,2,2,1,1⟩ (by decide +kernel)) p1
  have p3 : Certified 56 96 0x7 :=
    @Certified.insert 56 96 0x3 98 (by decide) (fromHom ⟨98,42,3,13,2,2,2,2,0⟩ (by decide +kernel)) p2
  have p4 : Certified 56 96 0xf :=
    @Certified.insert 56 96 0x7 99 (by decide) (fromMarked ⟨99,43,2,32,2,32,false,false⟩ (by decide +kernel)) p3
  exact p4

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed57 : Certified 57 95 0xffff := by
  have p0 : Certified 57 95 0 := .nil
  have p1 : Certified 57 95 0x1 :=
    @Certified.insert 57 95 0x0 95 (by decide) (fromMarked ⟨95,38,4,23,1,1,true,true⟩ (by decide +kernel)) p0
  have p2 : Certified 57 95 0x3 :=
    @Certified.insert 57 95 0x1 96 (by decide) (fromMarked ⟨96,39,7,12,0,11,false,false⟩ (by decide +kernel)) p1
  have p3 : Certified 57 95 0x7 :=
    @Certified.insert 57 95 0x3 97 (by decide) (fromMarked ⟨97,40,7,12,0,12,false,false⟩ (by decide +kernel)) p2
  have p4 : Certified 57 95 0xf :=
    @Certified.insert 57 95 0x7 98 (by decide) (fromMarked ⟨98,41,6,13,6,13,false,false⟩ (by decide +kernel)) p3
  have p5 : Certified 57 95 0x1f :=
    @Certified.insert 57 95 0xf 99 (by decide) (fromMarked ⟨99,42,6,14,0,14,false,false⟩ (by decide +kernel)) p4
  have p6 : Certified 57 95 0x3f :=
    @Certified.insert 57 95 0x1f 100 (by decide) (fromMarked ⟨100,43,3,24,3,24,false,false⟩ (by decide +kernel)) p5
  have p7 : Certified 57 95 0x7f :=
    @Certified.insert 57 95 0x3f 101 (by decide) (fromMarked ⟨101,44,3,25,0,25,false,false⟩ (by decide +kernel)) p6
  have p8 : Certified 57 95 0xff :=
    @Certified.insert 57 95 0x7f 102 (by decide) (fromMarked ⟨102,45,3,25,1,25,true,false⟩ (by decide +kernel)) p7
  have p9 : Certified 57 95 0x1ff :=
    @Certified.insert 57 95 0xff 103 (by decide) (fromMarked ⟨103,46,4,25,1,1,true,true⟩ (by decide +kernel)) p8
  have p10 : Certified 57 95 0x3ff :=
    @Certified.insert 57 95 0x1ff 104 (by decide) (fromMarked ⟨104,47,3,25,3,25,false,false⟩ (by decide +kernel)) p9
  have p11 : Certified 57 95 0x7ff :=
    @Certified.insert 57 95 0x3ff 105 (by decide) (fromMarked ⟨105,48,3,26,0,26,false,false⟩ (by decide +kernel)) p10
  have p12 : Certified 57 95 0xfff :=
    @Certified.insert 57 95 0x7ff 106 (by decide) (fromMarked ⟨106,49,3,26,1,26,true,false⟩ (by decide +kernel)) p11
  have p13 : Certified 57 95 0x1fff :=
    @Certified.insert 57 95 0xfff 107 (by decide) (fromMarked ⟨107,50,4,26,1,1,true,true⟩ (by decide +kernel)) p12
  have p14 : Certified 57 95 0x3fff :=
    @Certified.insert 57 95 0x1fff 108 (by decide) (fromMarked ⟨108,51,8,11,8,11,false,false⟩ (by decide +kernel)) p13
  have p15 : Certified 57 95 0x7fff :=
    @Certified.insert 57 95 0x3fff 109 (by decide) (fromMarked ⟨109,52,8,12,0,12,false,false⟩ (by decide +kernel)) p14
  have p16 : Certified 57 95 0xffff :=
    @Certified.insert 57 95 0x7fff 110 (by decide) (fromMarked ⟨110,53,4,21,4,21,false,false⟩ (by decide +kernel)) p15
  exact p16

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed58 : Certified 58 97 0x7 := by
  have p0 : Certified 58 97 0 := .nil
  have p1 : Certified 58 97 0x1 :=
    @Certified.insert 58 97 0x0 97 (by decide) (fromMarked ⟨97,39,4,19,1,19,true,false⟩ (by decide +kernel)) p0
  have p2 : Certified 58 97 0x3 :=
    @Certified.insert 58 97 0x1 98 (by decide) (fromMarked ⟨98,40,5,19,1,1,true,false⟩ (by decide +kernel)) p1
  have p3 : Certified 58 97 0x7 :=
    @Certified.insert 58 97 0x3 99 (by decide) (fromMarked ⟨99,41,2,32,2,32,false,false⟩ (by decide +kernel)) p2
  exact p3

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed59 : Certified 59 99 0xf := by
  have p0 : Certified 59 99 0 := .nil
  have p1 : Certified 59 99 0x1 :=
    @Certified.insert 59 99 0x0 99 (by decide) (fromMarked ⟨99,40,3,32,1,1,true,true⟩ (by decide +kernel)) p0
  have p2 : Certified 59 99 0x3 :=
    @Certified.insert 59 99 0x1 100 (by decide) (fromMarked ⟨100,41,3,24,3,24,false,false⟩ (by decide +kernel)) p1
  have p3 : Certified 59 99 0x7 :=
    @Certified.insert 59 99 0x3 101 (by decide) (fromMarked ⟨101,42,3,25,0,25,false,false⟩ (by decide +kernel)) p2
  have p4 : Certified 59 99 0xf :=
    @Certified.insert 59 99 0x7 102 (by decide) (fromMarked ⟨102,43,2,33,2,33,false,false⟩ (by decide +kernel)) p3
  exact p4

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed60 : Certified 60 100 0xfffff := by
  have p0 : Certified 60 100 0 := .nil
  have p1 : Certified 60 100 0x1 :=
    @Certified.insert 60 100 0x0 100 (by decide) (fromMarked ⟨100,40,6,14,1,14,true,false⟩ (by decide +kernel)) p0
  have p2 : Certified 60 100 0x3 :=
    @Certified.insert 60 100 0x1 101 (by decide) (fromMarked ⟨101,41,7,14,1,1,true,true⟩ (by decide +kernel)) p1
  have p3 : Certified 60 100 0x7 :=
    @Certified.insert 60 100 0x3 102 (by decide) (fromMarked ⟨102,42,9,11,1,1,true,true⟩ (by decide +kernel)) p2
  have p4 : Certified 60 100 0xf :=
    @Certified.insert 60 100 0x7 103 (by decide) (fromHom ⟨103,43,4,13,2,2,2,2,1⟩ (by decide +kernel)) p3
  have p5 : Certified 60 100 0x1f :=
    @Certified.insert 60 100 0xf 104 (by decide) (fromHom ⟨104,44,4,14,2,2,2,1,1⟩ (by decide +kernel)) p4
  have p6 : Certified 60 100 0x3f :=
    @Certified.insert 60 100 0x1f 105 (by decide) (fromHom ⟨105,45,5,14,2,1,2,1,1⟩ (by decide +kernel)) p5
  have p7 : Certified 60 100 0x7f :=
    @Certified.insert 60 100 0x3f 106 (by decide) (.three (by unfold ThreeExceptional; decide +kernel)) p6
  have p8 : Certified 60 100 0xff :=
    @Certified.insert 60 100 0x7f 107 (by decide) (.three (by unfold ThreeExceptional; decide +kernel)) p7
  have p9 : Certified 60 100 0x1ff :=
    @Certified.insert 60 100 0xff 108 (by decide) (.three (by unfold ThreeExceptional; decide +kernel)) p8
  have p10 : Certified 60 100 0x3ff :=
    @Certified.insert 60 100 0x1ff 109 (by decide) (fromHom ⟨109,49,7,9,0,0,2,2,2⟩ (by decide +kernel)) p9
  have p11 : Certified 60 100 0x7ff :=
    @Certified.insert 60 100 0x3ff 110 (by decide) (fromHom ⟨110,50,7,9,0,1,2,2,2⟩ (by decide +kernel)) p10
  have p12 : Certified 60 100 0xfff :=
    @Certified.insert 60 100 0x7ff 111 (by decide) (fromHom ⟨111,51,4,11,0,0,2,2,2⟩ (by decide +kernel)) p11
  have p13 : Certified 60 100 0x1fff :=
    @Certified.insert 60 100 0xfff 112 (by decide) (fromHom ⟨112,52,4,11,0,1,2,2,2⟩ (by decide +kernel)) p12
  have p14 : Certified 60 100 0x3fff :=
    @Certified.insert 60 100 0x1fff 113 (by decide) (fromHom ⟨113,53,4,11,1,1,2,2,2⟩ (by decide +kernel)) p13
  have p15 : Certified 60 100 0x7fff :=
    @Certified.insert 60 100 0x3fff 114 (by decide) (fromHom ⟨114,54,5,11,1,1,2,1,2⟩ (by decide +kernel)) p14
  have p16 : Certified 60 100 0xffff :=
    @Certified.insert 60 100 0x7fff 115 (by decide) (fromHom ⟨115,55,7,12,2,2,1,1,2⟩ (by decide +kernel)) p15
  have p17 : Certified 60 100 0x1ffff :=
    @Certified.insert 60 100 0xffff 116 (by decide) (fromHom ⟨116,56,6,14,2,1,1,2,2⟩ (by decide +kernel)) p16
  have p18 : Certified 60 100 0x3ffff :=
    @Certified.insert 60 100 0x1ffff 117 (by decide) (fromMarked ⟨117,57,6,16,4,16,false,false⟩ (by decide +kernel)) p17
  have p19 : Certified 60 100 0x7ffff :=
    @Certified.insert 60 100 0x3ffff 118 (by decide) (fromMarked ⟨118,58,6,17,0,15,false,false⟩ (by decide +kernel)) p18
  have p20 : Certified 60 100 0xfffff :=
    @Certified.insert 60 100 0x7ffff 119 (by decide) (fromMarked ⟨119,59,6,17,0,16,false,false⟩ (by decide +kernel)) p19
  exact p20

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed61 : Certified 61 102 0x1 := by
  have p0 : Certified 61 102 0 := .nil
  have p1 : Certified 61 102 0x1 :=
    @Certified.insert 61 102 0x0 102 (by decide) (fromMarked ⟨102,41,2,33,2,33,false,false⟩ (by decide +kernel)) p0
  exact p1

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed63 : Certified 63 105 0x1fc03f := by
  have p0 : Certified 63 105 0 := .nil
  have p1 : Certified 63 105 0x1 :=
    @Certified.insert 63 105 0x0 105 (by decide) (fromMarked ⟨105,42,3,26,0,26,false,false⟩ (by decide +kernel)) p0
  have p2 : Certified 63 105 0x3 :=
    @Certified.insert 63 105 0x1 106 (by decide) (fromMarked ⟨106,43,3,26,1,26,true,false⟩ (by decide +kernel)) p1
  have p3 : Certified 63 105 0x7 :=
    @Certified.insert 63 105 0x3 107 (by decide) (fromMarked ⟨107,44,4,26,1,1,true,true⟩ (by decide +kernel)) p2
  have p4 : Certified 63 105 0xf :=
    @Certified.insert 63 105 0x7 108 (by decide) (fromHom ⟨108,45,1,14,0,1,2,1,2⟩ (by decide +kernel)) p3
  have p5 : Certified 63 105 0x1f :=
    @Certified.insert 63 105 0xf 109 (by decide) (fromMarked ⟨109,46,4,21,3,21,false,false⟩ (by decide +kernel)) p4
  have p6 : Certified 63 105 0x3f :=
    @Certified.insert 63 105 0x1f 110 (by decide) (fromMarked ⟨110,47,4,22,0,21,false,false⟩ (by decide +kernel)) p5
  have p7 : Certified 63 105 0x403f :=
    @Certified.insert 63 105 0x3f 119 (by decide) (fromMarked ⟨119,56,4,29,1,1,true,true⟩ (by decide +kernel)) p6
  have p8 : Certified 63 105 0xc03f :=
    @Certified.insert 63 105 0x403f 120 (by decide) (fromMarked ⟨120,57,7,14,7,14,false,false⟩ (by decide +kernel)) p7
  have p9 : Certified 63 105 0x1c03f :=
    @Certified.insert 63 105 0xc03f 121 (by decide) (fromMarked ⟨121,58,7,15,0,15,false,false⟩ (by decide +kernel)) p8
  have p10 : Certified 63 105 0x3c03f :=
    @Certified.insert 63 105 0x1c03f 122 (by decide) (fromMarked ⟨122,59,7,15,1,15,false,false⟩ (by decide +kernel)) p9
  have p11 : Certified 63 105 0x7c03f :=
    @Certified.insert 63 105 0x3c03f 123 (by decide) (fromMarked ⟨123,60,7,15,2,15,false,false⟩ (by decide +kernel)) p10
  have p12 : Certified 63 105 0xfc03f :=
    @Certified.insert 63 105 0x7c03f 124 (by decide) (fromMarked ⟨124,61,3,30,3,30,false,false⟩ (by decide +kernel)) p11
  have p13 : Certified 63 105 0x1fc03f :=
    @Certified.insert 63 105 0xfc03f 125 (by decide) (fromMarked ⟨125,62,3,31,0,31,false,false⟩ (by decide +kernel)) p12
  exact p13

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed66 : Certified 66 110 0x3f := by
  have p0 : Certified 66 110 0 := .nil
  have p1 : Certified 66 110 0x1 :=
    @Certified.insert 66 110 0x0 110 (by decide) (fromHom ⟨110,44,3,12,2,2,2,1,2⟩ (by decide +kernel)) p0
  have p2 : Certified 66 110 0x3 :=
    @Certified.insert 66 110 0x1 111 (by decide) (fromHom ⟨111,45,4,11,2,2,2,1,2⟩ (by decide +kernel)) p1
  have p3 : Certified 66 110 0x7 :=
    @Certified.insert 66 110 0x3 112 (by decide) (fromMarked ⟨112,46,6,15,6,15,false,false⟩ (by decide +kernel)) p2
  have p4 : Certified 66 110 0xf :=
    @Certified.insert 66 110 0x7 113 (by decide) (fromMarked ⟨113,47,6,16,0,16,false,false⟩ (by decide +kernel)) p3
  have p5 : Certified 66 110 0x1f :=
    @Certified.insert 66 110 0xf 114 (by decide) (fromMarked ⟨114,48,6,16,1,16,false,false⟩ (by decide +kernel)) p4
  have p6 : Certified 66 110 0x3f :=
    @Certified.insert 66 110 0x1f 115 (by decide) (fromMarked ⟨115,49,4,22,4,22,false,false⟩ (by decide +kernel)) p5
  exact p6

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed67 : Certified 67 119 0x3 := by
  have p0 : Certified 67 119 0 := .nil
  have p1 : Certified 67 119 0x1 :=
    @Certified.insert 67 119 0x0 119 (by decide) (fromMarked ⟨119,52,4,29,1,1,true,true⟩ (by decide +kernel)) p0
  have p2 : Certified 67 119 0x3 :=
    @Certified.insert 67 119 0x1 120 (by decide) (fromMarked ⟨120,53,2,39,2,39,false,false⟩ (by decide +kernel)) p1
  exact p2

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed68 : Certified 68 114 0x3 := by
  have p0 : Certified 68 114 0 := .nil
  have p1 : Certified 68 114 0x1 :=
    @Certified.insert 68 114 0x0 114 (by decide) (fromMarked ⟨114,46,3,37,1,1,true,true⟩ (by decide +kernel)) p0
  have p2 : Certified 68 114 0x3 :=
    @Certified.insert 68 114 0x1 115 (by decide) (fromMarked ⟨115,47,4,23,0,22,false,false⟩ (by decide +kernel)) p1
  exact p2

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed69 : Certified 69 119 0xfff := by
  have p0 : Certified 69 119 0 := .nil
  have p1 : Certified 69 119 0x1 :=
    @Certified.insert 69 119 0x0 119 (by decide) (fromMarked ⟨119,50,4,29,1,1,true,true⟩ (by decide +kernel)) p0
  have p2 : Certified 69 119 0x3 :=
    @Certified.insert 69 119 0x1 120 (by decide) (fromMarked ⟨120,51,7,14,7,14,false,false⟩ (by decide +kernel)) p1
  have p3 : Certified 69 119 0x7 :=
    @Certified.insert 69 119 0x3 121 (by decide) (fromMarked ⟨121,52,7,15,0,15,false,false⟩ (by decide +kernel)) p2
  have p4 : Certified 69 119 0xf :=
    @Certified.insert 69 119 0x7 122 (by decide) (fromMarked ⟨122,53,7,15,1,15,true,false⟩ (by decide +kernel)) p3
  have p5 : Certified 69 119 0x1f :=
    @Certified.insert 69 119 0xf 123 (by decide) (fromMarked ⟨123,54,8,15,1,1,true,true⟩ (by decide +kernel)) p4
  have p6 : Certified 69 119 0x3f :=
    @Certified.insert 69 119 0x1f 124 (by decide) (fromMarked ⟨124,55,3,30,3,30,false,false⟩ (by decide +kernel)) p5
  have p7 : Certified 69 119 0x7f :=
    @Certified.insert 69 119 0x3f 125 (by decide) (fromMarked ⟨125,56,3,31,0,31,false,false⟩ (by decide +kernel)) p6
  have p8 : Certified 69 119 0xff :=
    @Certified.insert 69 119 0x7f 126 (by decide) (fromMarked ⟨126,57,3,31,1,31,true,false⟩ (by decide +kernel)) p7
  have p9 : Certified 69 119 0x1ff :=
    @Certified.insert 69 119 0xff 127 (by decide) (fromMarked ⟨127,58,4,31,1,1,true,true⟩ (by decide +kernel)) p8
  have p10 : Certified 69 119 0x3ff :=
    @Certified.insert 69 119 0x1ff 128 (by decide) (fromMarked ⟨128,59,3,31,3,31,false,false⟩ (by decide +kernel)) p9
  have p11 : Certified 69 119 0x7ff :=
    @Certified.insert 69 119 0x3ff 129 (by decide) (fromMarked ⟨129,60,3,32,0,32,false,false⟩ (by decide +kernel)) p10
  have p12 : Certified 69 119 0xfff :=
    @Certified.insert 69 119 0x7ff 130 (by decide) (fromMarked ⟨130,61,3,32,1,32,true,false⟩ (by decide +kernel)) p11
  exact p12

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed70 : Certified 70 117 0x1 := by
  have p0 : Certified 70 117 0 := .nil
  have p1 : Certified 70 117 0x1 :=
    @Certified.insert 70 117 0x0 117 (by decide) (fromMarked ⟨117,47,2,38,2,38,false,false⟩ (by decide +kernel)) p0
  exact p1

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed71 : Certified 71 119 0x3 := by
  have p0 : Certified 71 119 0 := .nil
  have p1 : Certified 71 119 0x1 :=
    @Certified.insert 71 119 0x0 119 (by decide) (fromMarked ⟨119,48,8,13,1,13,false,false⟩ (by decide +kernel)) p0
  have p2 : Certified 71 119 0x3 :=
    @Certified.insert 71 119 0x1 120 (by decide) (fromMarked ⟨120,49,2,39,2,39,false,false⟩ (by decide +kernel)) p1
  exact p2

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed72 : Certified 72 120 0xffffff := by
  have p0 : Certified 72 120 0 := .nil
  have p1 : Certified 72 120 0x1 :=
    @Certified.insert 72 120 0x0 120 (by decide) (fromMarked ⟨120,48,6,17,0,17,false,false⟩ (by decide +kernel)) p0
  have p2 : Certified 72 120 0x3 :=
    @Certified.insert 72 120 0x1 121 (by decide) (fromMarked ⟨121,49,6,17,1,17,true,false⟩ (by decide +kernel)) p1
  have p3 : Certified 72 120 0x7 :=
    @Certified.insert 72 120 0x3 122 (by decide) (fromMarked ⟨122,50,7,17,1,1,true,true⟩ (by decide +kernel)) p2
  have p4 : Certified 72 120 0xf :=
    @Certified.insert 72 120 0x7 123 (by decide) (fromHom ⟨123,51,1,15,0,1,2,1,2⟩ (by decide +kernel)) p3
  have p5 : Certified 72 120 0x1f :=
    @Certified.insert 72 120 0xf 124 (by decide) (fromHom ⟨124,52,2,14,1,2,2,1,2⟩ (by decide +kernel)) p4
  have p6 : Certified 72 120 0x3f :=
    @Certified.insert 72 120 0x1f 125 (by decide) (fromMarked ⟨125,53,4,24,4,24,false,false⟩ (by decide +kernel)) p5
  have p7 : Certified 72 120 0x7f :=
    @Certified.insert 72 120 0x3f 126 (by decide) (fromMarked ⟨126,54,4,25,0,25,false,false⟩ (by decide +kernel)) p6
  have p8 : Certified 72 120 0xff :=
    @Certified.insert 72 120 0x7f 127 (by decide) (fromMarked ⟨127,55,4,25,1,25,true,false⟩ (by decide +kernel)) p7
  have p9 : Certified 72 120 0x1ff :=
    @Certified.insert 72 120 0xff 128 (by decide) (fromMarked ⟨128,56,5,25,1,1,true,true⟩ (by decide +kernel)) p8
  have p10 : Certified 72 120 0x3ff :=
    @Certified.insert 72 120 0x1ff 129 (by decide) (fromMarked ⟨129,57,9,12,8,12,false,false⟩ (by decide +kernel)) p9
  have p11 : Certified 72 120 0x7ff :=
    @Certified.insert 72 120 0x3ff 130 (by decide) (fromMarked ⟨130,58,4,25,4,25,false,false⟩ (by decide +kernel)) p10
  have p12 : Certified 72 120 0xfff :=
    @Certified.insert 72 120 0x7ff 131 (by decide) (fromMarked ⟨131,59,4,26,0,26,false,false⟩ (by decide +kernel)) p11
  have p13 : Certified 72 120 0x1fff :=
    @Certified.insert 72 120 0xfff 132 (by decide) (fromMarked ⟨132,60,4,26,1,26,false,false⟩ (by decide +kernel)) p12
  have p14 : Certified 72 120 0x3fff :=
    @Certified.insert 72 120 0x1fff 133 (by decide) (fromMarked ⟨133,61,5,26,1,1,false,true⟩ (by decide +kernel)) p13
  have p15 : Certified 72 120 0x7fff :=
    @Certified.insert 72 120 0x3fff 134 (by decide) (fromMarked ⟨134,62,6,19,0,19,false,false⟩ (by decide +kernel)) p14
  have p16 : Certified 72 120 0xffff :=
    @Certified.insert 72 120 0x7fff 135 (by decide) (fromMarked ⟨135,63,6,19,1,19,false,false⟩ (by decide +kernel)) p15
  have p17 : Certified 72 120 0x1ffff :=
    @Certified.insert 72 120 0xffff 136 (by decide) (fromMarked ⟨136,64,6,19,2,19,false,false⟩ (by decide +kernel)) p16
  have p18 : Certified 72 120 0x3ffff :=
    @Certified.insert 72 120 0x1ffff 137 (by decide) (fromMarked ⟨137,65,7,19,2,1,false,true⟩ (by decide +kernel)) p17
  have p19 : Certified 72 120 0x7ffff :=
    @Certified.insert 72 120 0x3ffff 138 (by decide) (fromHom ⟨138,66,0,17,0,0,2,1,0⟩ (by decide +kernel)) p18
  have p20 : Certified 72 120 0xfffff :=
    @Certified.insert 72 120 0x7ffff 139 (by decide) (fromMarked ⟨139,67,9,13,8,13,false,false⟩ (by decide +kernel)) p19
  have p21 : Certified 72 120 0x1fffff :=
    @Certified.insert 72 120 0xfffff 140 (by decide) (fromMarked ⟨140,68,9,14,0,13,false,false⟩ (by decide +kernel)) p20
  have p22 : Certified 72 120 0x3fffff :=
    @Certified.insert 72 120 0x1fffff 141 (by decide) (fromMarked ⟨141,69,9,14,0,14,false,false⟩ (by decide +kernel)) p21
  have p23 : Certified 72 120 0x7fffff :=
    @Certified.insert 72 120 0x3fffff 142 (by decide) (fromMarked ⟨142,70,9,14,1,14,false,false⟩ (by decide +kernel)) p22
  have p24 : Certified 72 120 0xffffff :=
    @Certified.insert 72 120 0x7fffff 143 (by decide) (fromMarked ⟨143,71,10,14,1,1,false,true⟩ (by decide +kernel)) p23
  exact p24

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed75 : Certified 75 125 0x1ffffff := by
  have p0 : Certified 75 125 0 := .nil
  have p1 : Certified 75 125 0x1 :=
    @Certified.insert 75 125 0x0 125 (by decide) (fromMarked ⟨125,50,3,31,0,31,false,false⟩ (by decide +kernel)) p0
  have p2 : Certified 75 125 0x3 :=
    @Certified.insert 75 125 0x1 126 (by decide) (fromMarked ⟨126,51,3,31,1,31,true,false⟩ (by decide +kernel)) p1
  have p3 : Certified 75 125 0x7 :=
    @Certified.insert 75 125 0x3 127 (by decide) (fromMarked ⟨127,52,4,31,1,1,true,true⟩ (by decide +kernel)) p2
  have p4 : Certified 75 125 0xf :=
    @Certified.insert 75 125 0x7 128 (by decide) (fromMarked ⟨128,53,3,31,3,31,false,false⟩ (by decide +kernel)) p3
  have p5 : Certified 75 125 0x1f :=
    @Certified.insert 75 125 0xf 129 (by decide) (fromMarked ⟨129,54,3,32,0,32,false,false⟩ (by decide +kernel)) p4
  have p6 : Certified 75 125 0x3f :=
    @Certified.insert 75 125 0x1f 130 (by decide) (fromMarked ⟨130,55,3,32,1,32,true,false⟩ (by decide +kernel)) p5
  have p7 : Certified 75 125 0x7f :=
    @Certified.insert 75 125 0x3f 131 (by decide) (fromMarked ⟨131,56,4,32,1,1,true,true⟩ (by decide +kernel)) p6
  have p8 : Certified 75 125 0xff :=
    @Certified.insert 75 125 0x7f 132 (by decide) (fromMarked ⟨132,57,6,18,6,17,false,false⟩ (by decide +kernel)) p7
  have p9 : Certified 75 125 0x1ff :=
    @Certified.insert 75 125 0xff 133 (by decide) (fromMarked ⟨133,58,6,19,0,18,false,false⟩ (by decide +kernel)) p8
  have p10 : Certified 75 125 0x3ff :=
    @Certified.insert 75 125 0x1ff 134 (by decide) (fromMarked ⟨134,59,6,19,0,19,false,false⟩ (by decide +kernel)) p9
  have p11 : Certified 75 125 0x7ff :=
    @Certified.insert 75 125 0x3ff 135 (by decide) (fromMarked ⟨135,60,6,19,1,19,false,false⟩ (by decide +kernel)) p10
  have p12 : Certified 75 125 0xfff :=
    @Certified.insert 75 125 0x7ff 136 (by decide) (fromMarked ⟨136,61,3,33,3,33,false,false⟩ (by decide +kernel)) p11
  have p13 : Certified 75 125 0x1fff :=
    @Certified.insert 75 125 0xfff 137 (by decide) (fromMarked ⟨137,62,3,34,0,34,false,false⟩ (by decide +kernel)) p12
  have p14 : Certified 75 125 0x3fff :=
    @Certified.insert 75 125 0x1fff 138 (by decide) (fromMarked ⟨138,63,3,34,1,34,true,false⟩ (by decide +kernel)) p13
  have p15 : Certified 75 125 0x7fff :=
    @Certified.insert 75 125 0x3fff 139 (by decide) (fromMarked ⟨139,64,4,34,1,1,true,true⟩ (by decide +kernel)) p14
  have p16 : Certified 75 125 0xffff :=
    @Certified.insert 75 125 0x7fff 140 (by decide) (fromMarked ⟨140,65,3,34,3,34,false,false⟩ (by decide +kernel)) p15
  have p17 : Certified 75 125 0x1ffff :=
    @Certified.insert 75 125 0xffff 141 (by decide) (fromMarked ⟨141,66,3,35,0,35,false,false⟩ (by decide +kernel)) p16
  have p18 : Certified 75 125 0x3ffff :=
    @Certified.insert 75 125 0x1ffff 142 (by decide) (fromMarked ⟨142,67,3,35,1,35,true,false⟩ (by decide +kernel)) p17
  have p19 : Certified 75 125 0x7ffff :=
    @Certified.insert 75 125 0x3ffff 143 (by decide) (fromMarked ⟨143,68,4,35,1,1,true,true⟩ (by decide +kernel)) p18
  have p20 : Certified 75 125 0xfffff :=
    @Certified.insert 75 125 0x7ffff 144 (by decide) (fromMarked ⟨144,69,7,17,7,17,false,false⟩ (by decide +kernel)) p19
  have p21 : Certified 75 125 0x1fffff :=
    @Certified.insert 75 125 0xfffff 145 (by decide) (fromMarked ⟨145,70,7,18,0,18,false,false⟩ (by decide +kernel)) p20
  have p22 : Certified 75 125 0x3fffff :=
    @Certified.insert 75 125 0x1fffff 146 (by decide) (fromMarked ⟨146,71,7,18,1,18,true,false⟩ (by decide +kernel)) p21
  have p23 : Certified 75 125 0x7fffff :=
    @Certified.insert 75 125 0x3fffff 147 (by decide) (fromMarked ⟨147,72,8,18,1,1,true,true⟩ (by decide +kernel)) p22
  have p24 : Certified 75 125 0xffffff :=
    @Certified.insert 75 125 0x7fffff 148 (by decide) (fromMarked ⟨148,73,3,36,3,36,false,false⟩ (by decide +kernel)) p23
  have p25 : Certified 75 125 0x1ffffff :=
    @Certified.insert 75 125 0xffffff 149 (by decide) (fromMarked ⟨149,74,3,37,0,37,false,false⟩ (by decide +kernel)) p24
  exact p25

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed78 : Certified 78 130 0xffff := by
  have p0 : Certified 78 130 0 := .nil
  have p1 : Certified 78 130 0x1 :=
    @Certified.insert 78 130 0x0 130 (by decide) (fromHom ⟨130,52,5,12,1,1,2,1,2⟩ (by decide +kernel)) p0
  have p2 : Certified 78 130 0x3 :=
    @Certified.insert 78 130 0x1 131 (by decide) (fromHom ⟨131,53,4,15,2,2,2,2,0⟩ (by decide +kernel)) p1
  have p3 : Certified 78 130 0x7 :=
    @Certified.insert 78 130 0x3 132 (by decide) (fromHom ⟨132,54,4,15,2,2,2,2,1⟩ (by decide +kernel)) p2
  have p4 : Certified 78 130 0xf :=
    @Certified.insert 78 130 0x7 133 (by decide) (fromHom ⟨133,55,4,16,2,2,2,1,1⟩ (by decide +kernel)) p3
  have p5 : Certified 78 130 0x1f :=
    @Certified.insert 78 130 0xf 134 (by decide) (fromHom ⟨134,56,5,16,2,1,2,1,1⟩ (by decide +kernel)) p4
  have p6 : Certified 78 130 0x3f :=
    @Certified.insert 78 130 0x1f 135 (by decide) (fromMarked ⟨135,57,7,16,6,16,false,false⟩ (by decide +kernel)) p5
  have p7 : Certified 78 130 0x7f :=
    @Certified.insert 78 130 0x3f 136 (by decide) (fromMarked ⟨136,58,7,17,0,16,false,false⟩ (by decide +kernel)) p6
  have p8 : Certified 78 130 0xff :=
    @Certified.insert 78 130 0x7f 137 (by decide) (fromMarked ⟨137,59,7,17,0,17,false,false⟩ (by decide +kernel)) p7
  have p9 : Certified 78 130 0x1ff :=
    @Certified.insert 78 130 0xff 138 (by decide) (fromMarked ⟨138,60,7,17,1,17,false,false⟩ (by decide +kernel)) p8
  have p10 : Certified 78 130 0x3ff :=
    @Certified.insert 78 130 0x1ff 139 (by decide) (fromMarked ⟨139,61,4,27,3,27,false,false⟩ (by decide +kernel)) p9
  have p11 : Certified 78 130 0x7ff :=
    @Certified.insert 78 130 0x3ff 140 (by decide) (fromMarked ⟨140,62,4,28,0,27,false,false⟩ (by decide +kernel)) p10
  have p12 : Certified 78 130 0xfff :=
    @Certified.insert 78 130 0x7ff 141 (by decide) (fromMarked ⟨141,63,4,28,0,28,false,false⟩ (by decide +kernel)) p11
  have p13 : Certified 78 130 0x1fff :=
    @Certified.insert 78 130 0xfff 142 (by decide) (fromMarked ⟨142,64,4,28,1,28,true,false⟩ (by decide +kernel)) p12
  have p14 : Certified 78 130 0x3fff :=
    @Certified.insert 78 130 0x1fff 143 (by decide) (fromMarked ⟨143,65,5,28,1,1,true,true⟩ (by decide +kernel)) p13
  have p15 : Certified 78 130 0x7fff :=
    @Certified.insert 78 130 0x3fff 144 (by decide) (fromHom ⟨144,66,6,11,2,2,2,1,2⟩ (by decide +kernel)) p14
  have p16 : Certified 78 130 0xffff :=
    @Certified.insert 78 130 0x7fff 145 (by decide) (fromMarked ⟨145,67,4,28,4,28,false,false⟩ (by decide +kernel)) p15
  exact p16

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed79 : Certified 79 132 0x7f := by
  have p0 : Certified 79 132 0 := .nil
  have p1 : Certified 79 132 0x1 :=
    @Certified.insert 79 132 0x0 132 (by decide) (fromMarked ⟨132,53,2,43,2,43,false,false⟩ (by decide +kernel)) p0
  have p2 : Certified 79 132 0x3 :=
    @Certified.insert 79 132 0x1 133 (by decide) (fromMarked ⟨133,54,2,44,0,44,false,false⟩ (by decide +kernel)) p1
  have p3 : Certified 79 132 0x7 :=
    @Certified.insert 79 132 0x3 134 (by decide) (fromMarked ⟨134,55,2,44,1,44,true,false⟩ (by decide +kernel)) p2
  have p4 : Certified 79 132 0xf :=
    @Certified.insert 79 132 0x7 135 (by decide) (fromMarked ⟨135,56,3,44,1,1,true,true⟩ (by decide +kernel)) p3
  have p5 : Certified 79 132 0x1f :=
    @Certified.insert 79 132 0xf 136 (by decide) (fromMarked ⟨136,57,7,16,7,16,false,false⟩ (by decide +kernel)) p4
  have p6 : Certified 79 132 0x3f :=
    @Certified.insert 79 132 0x1f 137 (by decide) (fromMarked ⟨137,58,5,22,4,22,false,false⟩ (by decide +kernel)) p5
  have p7 : Certified 79 132 0x7f :=
    @Certified.insert 79 132 0x3f 138 (by decide) (fromMarked ⟨138,59,2,45,2,45,false,false⟩ (by decide +kernel)) p6
  exact p7

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed80 : Certified 80 134 0x3 := by
  have p0 : Certified 80 134 0 := .nil
  have p1 : Certified 80 134 0x1 :=
    @Certified.insert 80 134 0x0 134 (by decide) (fromMarked ⟨134,54,6,19,0,19,false,false⟩ (by decide +kernel)) p0
  have p2 : Certified 80 134 0x3 :=
    @Certified.insert 80 134 0x1 135 (by decide) (fromMarked ⟨135,55,2,44,2,44,false,false⟩ (by decide +kernel)) p1
  exact p2

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed81 : Certified 81 135 0xf003f := by
  have p0 : Certified 81 135 0 := .nil
  have p1 : Certified 81 135 0x1 :=
    @Certified.insert 81 135 0x0 135 (by decide) (fromMarked ⟨135,54,10,12,2,12,false,false⟩ (by decide +kernel)) p0
  have p2 : Certified 81 135 0x3 :=
    @Certified.insert 81 135 0x1 136 (by decide) (fromMarked ⟨136,55,3,33,3,33,false,false⟩ (by decide +kernel)) p1
  have p3 : Certified 81 135 0x7 :=
    @Certified.insert 81 135 0x3 137 (by decide) (fromMarked ⟨137,56,3,34,0,34,false,false⟩ (by decide +kernel)) p2
  have p4 : Certified 81 135 0xf :=
    @Certified.insert 81 135 0x7 138 (by decide) (fromMarked ⟨138,57,3,34,1,34,true,false⟩ (by decide +kernel)) p3
  have p5 : Certified 81 135 0x1f :=
    @Certified.insert 81 135 0xf 139 (by decide) (fromMarked ⟨139,58,4,34,1,1,true,true⟩ (by decide +kernel)) p4
  have p6 : Certified 81 135 0x3f :=
    @Certified.insert 81 135 0x1f 140 (by decide) (fromMarked ⟨140,59,3,34,3,34,false,false⟩ (by decide +kernel)) p5
  have p7 : Certified 81 135 0x1003f :=
    @Certified.insert 81 135 0x3f 151 (by decide) (fromMarked ⟨151,70,4,37,1,1,true,true⟩ (by decide +kernel)) p6
  have p8 : Certified 81 135 0x3003f :=
    @Certified.insert 81 135 0x1003f 152 (by decide) (fromMarked ⟨152,71,3,37,3,37,false,false⟩ (by decide +kernel)) p7
  have p9 : Certified 81 135 0x7003f :=
    @Certified.insert 81 135 0x3003f 153 (by decide) (fromMarked ⟨153,72,3,38,0,38,false,false⟩ (by decide +kernel)) p8
  have p10 : Certified 81 135 0xf003f :=
    @Certified.insert 81 135 0x7003f 154 (by decide) (fromMarked ⟨154,73,3,38,1,38,true,false⟩ (by decide +kernel)) p9
  exact p10

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed84 : Certified 84 140 0xc00003f := by
  have p0 : Certified 84 140 0 := .nil
  have p1 : Certified 84 140 0x1 :=
    @Certified.insert 84 140 0x0 140 (by decide) (fromHom ⟨140,56,2,15,1,2,2,1,2⟩ (by decide +kernel)) p0
  have p2 : Certified 84 140 0x3 :=
    @Certified.insert 84 140 0x1 141 (by decide) (fromMarked ⟨141,57,10,12,8,12,false,false⟩ (by decide +kernel)) p1
  have p3 : Certified 84 140 0x7 :=
    @Certified.insert 84 140 0x3 142 (by decide) (fromMarked ⟨142,58,10,13,0,11,false,false⟩ (by decide +kernel)) p2
  have p4 : Certified 84 140 0xf :=
    @Certified.insert 84 140 0x7 143 (by decide) (fromMarked ⟨143,59,10,13,0,12,false,false⟩ (by decide +kernel)) p3
  have p5 : Certified 84 140 0x1f :=
    @Certified.insert 84 140 0xf 144 (by decide) (fromMarked ⟨144,60,10,13,0,13,false,false⟩ (by decide +kernel)) p4
  have p6 : Certified 84 140 0x3f :=
    @Certified.insert 84 140 0x1f 145 (by decide) (fromMarked ⟨145,61,4,28,4,28,false,false⟩ (by decide +kernel)) p5
  have p7 : Certified 84 140 0x400003f :=
    @Certified.insert 84 140 0x3f 166 (by decide) (fromHom ⟨166,82,3,15,0,0,2,2,2⟩ (by decide +kernel)) p6
  have p8 : Certified 84 140 0xc00003f :=
    @Certified.insert 84 140 0x400003f 167 (by decide) (fromHom ⟨167,83,3,15,0,1,2,2,2⟩ (by decide +kernel)) p7
  exact p8

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed87 : Certified 87 151 0xf := by
  have p0 : Certified 87 151 0 := .nil
  have p1 : Certified 87 151 0x1 :=
    @Certified.insert 87 151 0x0 151 (by decide) (fromMarked ⟨151,64,4,37,1,1,true,true⟩ (by decide +kernel)) p0
  have p2 : Certified 87 151 0x3 :=
    @Certified.insert 87 151 0x1 152 (by decide) (fromMarked ⟨152,65,3,37,3,37,false,false⟩ (by decide +kernel)) p1
  have p3 : Certified 87 151 0x7 :=
    @Certified.insert 87 151 0x3 153 (by decide) (fromMarked ⟨153,66,3,38,0,38,false,false⟩ (by decide +kernel)) p2
  have p4 : Certified 87 151 0xf :=
    @Certified.insert 87 151 0x7 154 (by decide) (fromMarked ⟨154,67,3,38,1,38,true,false⟩ (by decide +kernel)) p3
  exact p4

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed90 : Certified 90 150 0x3ff00fff := by
  have p0 : Certified 90 150 0 := .nil
  have p1 : Certified 90 150 0x1 :=
    @Certified.insert 90 150 0x0 150 (by decide) (fromHom ⟨150,60,3,14,1,1,2,2,2⟩ (by decide +kernel)) p0
  have p2 : Certified 90 150 0x3 :=
    @Certified.insert 90 150 0x1 151 (by decide) (fromMarked ⟨151,61,7,18,6,18,false,false⟩ (by decide +kernel)) p1
  have p3 : Certified 90 150 0x7 :=
    @Certified.insert 90 150 0x3 152 (by decide) (fromMarked ⟨152,62,7,19,0,18,false,false⟩ (by decide +kernel)) p2
  have p4 : Certified 90 150 0xf :=
    @Certified.insert 90 150 0x7 153 (by decide) (fromMarked ⟨153,63,7,19,0,19,false,false⟩ (by decide +kernel)) p3
  have p5 : Certified 90 150 0x1f :=
    @Certified.insert 90 150 0xf 154 (by decide) (fromMarked ⟨154,64,7,19,1,19,true,false⟩ (by decide +kernel)) p4
  have p6 : Certified 90 150 0x3f :=
    @Certified.insert 90 150 0x1f 155 (by decide) (fromMarked ⟨155,65,8,19,1,1,true,true⟩ (by decide +kernel)) p5
  have p7 : Certified 90 150 0x7f :=
    @Certified.insert 90 150 0x3f 156 (by decide) (fromHom ⟨156,66,1,17,0,1,2,1,2⟩ (by decide +kernel)) p6
  have p8 : Certified 90 150 0xff :=
    @Certified.insert 90 150 0x7f 157 (by decide) (fromHom ⟨157,67,2,16,1,2,2,1,2⟩ (by decide +kernel)) p7
  have p9 : Certified 90 150 0x1ff :=
    @Certified.insert 90 150 0xff 158 (by decide) (fromHom ⟨158,68,5,13,0,1,2,2,2⟩ (by decide +kernel)) p8
  have p10 : Certified 90 150 0x3ff :=
    @Certified.insert 90 150 0x1ff 159 (by decide) (fromHom ⟨159,69,5,13,1,1,2,2,2⟩ (by decide +kernel)) p9
  have p11 : Certified 90 150 0x7ff :=
    @Certified.insert 90 150 0x3ff 160 (by decide) (fromHom ⟨160,70,6,13,1,1,2,1,2⟩ (by decide +kernel)) p10
  have p12 : Certified 90 150 0xfff :=
    @Certified.insert 90 150 0x7ff 161 (by decide) (fromMarked ⟨161,71,6,22,6,22,false,false⟩ (by decide +kernel)) p11
  have p13 : Certified 90 150 0x100fff :=
    @Certified.insert 90 150 0xfff 170 (by decide) (fromMarked ⟨170,80,12,13,0,13,false,false⟩ (by decide +kernel)) p12
  have p14 : Certified 90 150 0x300fff :=
    @Certified.insert 90 150 0x100fff 171 (by decide) (fromMarked ⟨171,81,12,13,1,13,true,false⟩ (by decide +kernel)) p13
  have p15 : Certified 90 150 0x700fff :=
    @Certified.insert 90 150 0x300fff 172 (by decide) (fromMarked ⟨172,82,13,13,1,1,true,true⟩ (by decide +kernel)) p14
  have p16 : Certified 90 150 0xf00fff :=
    @Certified.insert 90 150 0x700fff 173 (by decide) (fromHom ⟨173,83,0,19,0,0,2,1,0⟩ (by decide +kernel)) p15
  have p17 : Certified 90 150 0x1f00fff :=
    @Certified.insert 90 150 0xf00fff 174 (by decide) (fromHom ⟨174,84,1,18,0,1,2,1,2⟩ (by decide +kernel)) p16
  have p18 : Certified 90 150 0x3f00fff :=
    @Certified.insert 90 150 0x1f00fff 175 (by decide) (fromMarked ⟨175,85,10,15,9,15,false,false⟩ (by decide +kernel)) p17
  have p19 : Certified 90 150 0x7f00fff :=
    @Certified.insert 90 150 0x3f00fff 176 (by decide) (fromMarked ⟨176,86,7,21,7,21,false,false⟩ (by decide +kernel)) p18
  have p20 : Certified 90 150 0xff00fff :=
    @Certified.insert 90 150 0x7f00fff 177 (by decide) (fromMarked ⟨177,87,7,22,0,22,false,false⟩ (by decide +kernel)) p19
  have p21 : Certified 90 150 0x1ff00fff :=
    @Certified.insert 90 150 0xff00fff 178 (by decide) (fromMarked ⟨178,88,7,22,1,22,false,false⟩ (by decide +kernel)) p20
  have p22 : Certified 90 150 0x3ff00fff :=
    @Certified.insert 90 150 0x1ff00fff 179 (by decide) (fromMarked ⟨179,89,8,22,1,1,false,false⟩ (by decide +kernel)) p21
  exact p22

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed91 : Certified 91 152 0x1f := by
  have p0 : Certified 91 152 0 := .nil
  have p1 : Certified 91 152 0x1 :=
    @Certified.insert 91 152 0x0 152 (by decide) (fromMarked ⟨152,61,2,50,1,50,true,false⟩ (by decide +kernel)) p0
  have p2 : Certified 91 152 0x3 :=
    @Certified.insert 91 152 0x1 153 (by decide) (fromMarked ⟨153,62,3,50,1,1,true,true⟩ (by decide +kernel)) p1
  have p3 : Certified 91 152 0x7 :=
    @Certified.insert 91 152 0x3 154 (by decide) (fromMarked ⟨154,63,3,38,1,38,true,false⟩ (by decide +kernel)) p2
  have p4 : Certified 91 152 0xf :=
    @Certified.insert 91 152 0x7 155 (by decide) (fromMarked ⟨155,64,4,38,1,1,true,true⟩ (by decide +kernel)) p3
  have p5 : Certified 91 152 0x1f :=
    @Certified.insert 91 152 0xf 156 (by decide) (fromMarked ⟨156,65,2,51,2,51,false,false⟩ (by decide +kernel)) p4
  exact p5

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed93 : Certified 93 163 0xff := by
  have p0 : Certified 93 163 0 := .nil
  have p1 : Certified 93 163 0x1 :=
    @Certified.insert 93 163 0x0 163 (by decide) (fromMarked ⟨163,70,4,40,1,1,true,true⟩ (by decide +kernel)) p0
  have p2 : Certified 93 163 0x3 :=
    @Certified.insert 93 163 0x1 164 (by decide) (fromMarked ⟨164,71,3,40,3,40,false,false⟩ (by decide +kernel)) p1
  have p3 : Certified 93 163 0x7 :=
    @Certified.insert 93 163 0x3 165 (by decide) (fromMarked ⟨165,72,3,41,0,41,false,false⟩ (by decide +kernel)) p2
  have p4 : Certified 93 163 0xf :=
    @Certified.insert 93 163 0x7 166 (by decide) (fromMarked ⟨166,73,3,41,1,41,true,false⟩ (by decide +kernel)) p3
  have p5 : Certified 93 163 0x1f :=
    @Certified.insert 93 163 0xf 167 (by decide) (fromMarked ⟨167,74,4,41,1,1,true,true⟩ (by decide +kernel)) p4
  have p6 : Certified 93 163 0x3f :=
    @Certified.insert 93 163 0x1f 168 (by decide) (fromMarked ⟨168,75,11,14,0,13,false,false⟩ (by decide +kernel)) p5
  have p7 : Certified 93 163 0x7f :=
    @Certified.insert 93 163 0x3f 169 (by decide) (fromMarked ⟨169,76,11,14,0,14,false,false⟩ (by decide +kernel)) p6
  have p8 : Certified 93 163 0xff :=
    @Certified.insert 93 163 0x7f 170 (by decide) (fromMarked ⟨170,77,4,33,4,33,false,false⟩ (by decide +kernel)) p7
  exact p8

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed96 : Certified 96 160 0xffff := by
  have p0 : Certified 96 160 0 := .nil
  have p1 : Certified 96 160 0x1 :=
    @Certified.insert 96 160 0x0 160 (by decide) (fromHom ⟨160,64,5,13,2,2,2,1,2⟩ (by decide +kernel)) p0
  have p2 : Certified 96 160 0x3 :=
    @Certified.insert 96 160 0x1 161 (by decide) (fromHom ⟨161,65,6,12,2,2,2,1,2⟩ (by decide +kernel)) p1
  have p3 : Certified 96 160 0x7 :=
    @Certified.insert 96 160 0x3 162 (by decide) (fromHom ⟨162,66,7,11,2,2,2,1,2⟩ (by decide +kernel)) p2
  have p4 : Certified 96 160 0xf :=
    @Certified.insert 96 160 0x7 163 (by decide) (fromMarked ⟨163,67,10,14,8,14,false,false⟩ (by decide +kernel)) p3
  have p5 : Certified 96 160 0x1f :=
    @Certified.insert 96 160 0xf 164 (by decide) (fromMarked ⟨164,68,10,15,0,13,false,false⟩ (by decide +kernel)) p4
  have p6 : Certified 96 160 0x3f :=
    @Certified.insert 96 160 0x1f 165 (by decide) (fromMarked ⟨165,69,10,15,0,14,false,false⟩ (by decide +kernel)) p5
  have p7 : Certified 96 160 0x7f :=
    @Certified.insert 96 160 0x3f 166 (by decide) (fromMarked ⟨166,70,10,15,0,15,false,false⟩ (by decide +kernel)) p6
  have p8 : Certified 96 160 0xff :=
    @Certified.insert 96 160 0x7f 167 (by decide) (fromMarked ⟨167,71,10,15,1,15,true,false⟩ (by decide +kernel)) p7
  have p9 : Certified 96 160 0x1ff :=
    @Certified.insert 96 160 0xff 168 (by decide) (fromMarked ⟨168,72,11,15,1,1,true,true⟩ (by decide +kernel)) p8
  have p10 : Certified 96 160 0x3ff :=
    @Certified.insert 96 160 0x1ff 169 (by decide) (fromMarked ⟨169,73,4,33,3,33,false,false⟩ (by decide +kernel)) p9
  have p11 : Certified 96 160 0x7ff :=
    @Certified.insert 96 160 0x3ff 170 (by decide) (fromMarked ⟨170,74,4,34,0,33,false,false⟩ (by decide +kernel)) p10
  have p12 : Certified 96 160 0xfff :=
    @Certified.insert 96 160 0x7ff 171 (by decide) (fromMarked ⟨171,75,4,34,0,34,false,false⟩ (by decide +kernel)) p11
  have p13 : Certified 96 160 0x1fff :=
    @Certified.insert 96 160 0xfff 172 (by decide) (fromMarked ⟨172,76,4,34,1,34,true,false⟩ (by decide +kernel)) p12
  have p14 : Certified 96 160 0x3fff :=
    @Certified.insert 96 160 0x1fff 173 (by decide) (fromMarked ⟨173,77,5,34,1,1,true,true⟩ (by decide +kernel)) p13
  have p15 : Certified 96 160 0x7fff :=
    @Certified.insert 96 160 0x3fff 174 (by decide) (fromMarked ⟨174,78,13,13,1,3,true,false⟩ (by decide +kernel)) p14
  have p16 : Certified 96 160 0xffff :=
    @Certified.insert 96 160 0x7fff 175 (by decide) (fromMarked ⟨175,79,4,34,4,34,false,false⟩ (by decide +kernel)) p15
  exact p16

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed99 : Certified 99 165 0x3fc003f := by
  have p0 : Certified 99 165 0 := .nil
  have p1 : Certified 99 165 0x1 :=
    @Certified.insert 99 165 0x0 165 (by decide) (fromMarked ⟨165,66,3,41,0,41,false,false⟩ (by decide +kernel)) p0
  have p2 : Certified 99 165 0x3 :=
    @Certified.insert 99 165 0x1 166 (by decide) (fromMarked ⟨166,67,3,41,1,41,true,false⟩ (by decide +kernel)) p1
  have p3 : Certified 99 165 0x7 :=
    @Certified.insert 99 165 0x3 167 (by decide) (fromMarked ⟨167,68,4,41,1,1,true,true⟩ (by decide +kernel)) p2
  have p4 : Certified 99 165 0xf :=
    @Certified.insert 99 165 0x7 168 (by decide) (fromMarked ⟨168,69,7,20,7,20,false,false⟩ (by decide +kernel)) p3
  have p5 : Certified 99 165 0x1f :=
    @Certified.insert 99 165 0xf 169 (by decide) (fromMarked ⟨169,70,4,33,3,33,false,false⟩ (by decide +kernel)) p4
  have p6 : Certified 99 165 0x3f :=
    @Certified.insert 99 165 0x1f 170 (by decide) (fromMarked ⟨170,71,4,33,4,33,false,false⟩ (by decide +kernel)) p5
  have p7 : Certified 99 165 0x4003f :=
    @Certified.insert 99 165 0x3f 183 (by decide) (fromMarked ⟨183,84,6,26,0,26,false,false⟩ (by decide +kernel)) p6
  have p8 : Certified 99 165 0xc003f :=
    @Certified.insert 99 165 0x4003f 184 (by decide) (fromMarked ⟨184,85,3,45,3,45,false,false⟩ (by decide +kernel)) p7
  have p9 : Certified 99 165 0x1c003f :=
    @Certified.insert 99 165 0xc003f 185 (by decide) (fromMarked ⟨185,86,3,46,0,46,false,false⟩ (by decide +kernel)) p8
  have p10 : Certified 99 165 0x3c003f :=
    @Certified.insert 99 165 0x1c003f 186 (by decide) (fromMarked ⟨186,87,3,46,1,46,true,false⟩ (by decide +kernel)) p9
  have p11 : Certified 99 165 0x7c003f :=
    @Certified.insert 99 165 0x3c003f 187 (by decide) (fromMarked ⟨187,88,4,46,1,1,true,true⟩ (by decide +kernel)) p10
  have p12 : Certified 99 165 0xfc003f :=
    @Certified.insert 99 165 0x7c003f 188 (by decide) (fromMarked ⟨188,89,3,46,3,46,false,false⟩ (by decide +kernel)) p11
  have p13 : Certified 99 165 0x1fc003f :=
    @Certified.insert 99 165 0xfc003f 189 (by decide) (fromMarked ⟨189,90,3,47,0,47,false,false⟩ (by decide +kernel)) p12
  have p14 : Certified 99 165 0x3fc003f :=
    @Certified.insert 99 165 0x1fc003f 190 (by decide) (fromMarked ⟨190,91,3,47,1,47,true,false⟩ (by decide +kernel)) p13
  exact p14

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed102 : Certified 102 170 0x3f000003f := by
  have p0 : Certified 102 170 0 := .nil
  have p1 : Certified 102 170 0x1 :=
    @Certified.insert 102 170 0x0 170 (by decide) (fromMarked ⟨170,68,12,13,0,13,false,false⟩ (by decide +kernel)) p0
  have p2 : Certified 102 170 0x3 :=
    @Certified.insert 102 170 0x1 171 (by decide) (fromMarked ⟨171,69,8,18,8,18,false,false⟩ (by decide +kernel)) p1
  have p3 : Certified 102 170 0x7 :=
    @Certified.insert 102 170 0x3 172 (by decide) (fromMarked ⟨172,70,8,19,0,19,false,false⟩ (by decide +kernel)) p2
  have p4 : Certified 102 170 0xf :=
    @Certified.insert 102 170 0x7 173 (by decide) (fromMarked ⟨173,71,8,19,1,19,true,false⟩ (by decide +kernel)) p3
  have p5 : Certified 102 170 0x1f :=
    @Certified.insert 102 170 0xf 174 (by decide) (fromMarked ⟨174,72,9,19,1,1,true,true⟩ (by decide +kernel)) p4
  have p6 : Certified 102 170 0x3f :=
    @Certified.insert 102 170 0x1f 175 (by decide) (fromMarked ⟨175,73,4,34,4,34,false,false⟩ (by decide +kernel)) p5
  have p7 : Certified 102 170 0x1000003f :=
    @Certified.insert 102 170 0x3f 198 (by decide) (fromMarked ⟨198,96,6,28,1,28,true,false⟩ (by decide +kernel)) p6
  have p8 : Certified 102 170 0x3000003f :=
    @Certified.insert 102 170 0x1000003f 199 (by decide) (fromMarked ⟨199,97,4,39,3,39,false,false⟩ (by decide +kernel)) p7
  have p9 : Certified 102 170 0x7000003f :=
    @Certified.insert 102 170 0x3000003f 200 (by decide) (fromMarked ⟨200,98,4,40,0,39,false,false⟩ (by decide +kernel)) p8
  have p10 : Certified 102 170 0xf000003f :=
    @Certified.insert 102 170 0x7000003f 201 (by decide) (fromMarked ⟨201,99,4,40,0,40,false,false⟩ (by decide +kernel)) p9
  have p11 : Certified 102 170 0x1f000003f :=
    @Certified.insert 102 170 0xf000003f 202 (by decide) (fromMarked ⟨202,100,4,40,1,40,true,false⟩ (by decide +kernel)) p10
  have p12 : Certified 102 170 0x3f000003f :=
    @Certified.insert 102 170 0x1f000003f 203 (by decide) (fromMarked ⟨203,101,5,40,1,1,true,true⟩ (by decide +kernel)) p11
  exact p12

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed105 : Certified 105 175 0x3ffffff03 := by
  have p0 : Certified 105 175 0 := .nil
  have p1 : Certified 105 175 0x1 :=
    @Certified.insert 105 175 0x0 175 (by decide) (fromMarked ⟨175,70,4,43,1,1,true,true⟩ (by decide +kernel)) p0
  have p2 : Certified 105 175 0x3 :=
    @Certified.insert 105 175 0x1 176 (by decide) (fromMarked ⟨176,71,3,43,3,43,false,false⟩ (by decide +kernel)) p1
  have p3 : Certified 105 175 0x103 :=
    @Certified.insert 105 175 0x3 183 (by decide) (fromHom ⟨183,78,13,13,2,2,2,2,0⟩ (by decide +kernel)) p2
  have p4 : Certified 105 175 0x303 :=
    @Certified.insert 105 175 0x103 184 (by decide) (fromMarked ⟨184,79,3,45,3,45,false,false⟩ (by decide +kernel)) p3
  have p5 : Certified 105 175 0x703 :=
    @Certified.insert 105 175 0x303 185 (by decide) (fromMarked ⟨185,80,3,46,0,46,false,false⟩ (by decide +kernel)) p4
  have p6 : Certified 105 175 0xf03 :=
    @Certified.insert 105 175 0x703 186 (by decide) (fromMarked ⟨186,81,3,46,1,46,true,false⟩ (by decide +kernel)) p5
  have p7 : Certified 105 175 0x1f03 :=
    @Certified.insert 105 175 0xf03 187 (by decide) (fromMarked ⟨187,82,4,46,1,1,true,true⟩ (by decide +kernel)) p6
  have p8 : Certified 105 175 0x3f03 :=
    @Certified.insert 105 175 0x1f03 188 (by decide) (fromMarked ⟨188,83,3,46,3,46,false,false⟩ (by decide +kernel)) p7
  have p9 : Certified 105 175 0x7f03 :=
    @Certified.insert 105 175 0x3f03 189 (by decide) (fromMarked ⟨189,84,3,47,0,47,false,false⟩ (by decide +kernel)) p8
  have p10 : Certified 105 175 0xff03 :=
    @Certified.insert 105 175 0x7f03 190 (by decide) (fromMarked ⟨190,85,3,47,1,47,true,false⟩ (by decide +kernel)) p9
  have p11 : Certified 105 175 0x1ff03 :=
    @Certified.insert 105 175 0xff03 191 (by decide) (fromMarked ⟨191,86,4,47,1,1,true,true⟩ (by decide +kernel)) p10
  have p12 : Certified 105 175 0x3ff03 :=
    @Certified.insert 105 175 0x1ff03 192 (by decide) (fromMarked ⟨192,87,7,24,0,23,false,false⟩ (by decide +kernel)) p11
  have p13 : Certified 105 175 0x7ff03 :=
    @Certified.insert 105 175 0x3ff03 193 (by decide) (fromMarked ⟨193,88,7,24,0,24,false,false⟩ (by decide +kernel)) p12
  have p14 : Certified 105 175 0xfff03 :=
    @Certified.insert 105 175 0x7ff03 194 (by decide) (fromMarked ⟨194,89,7,24,1,24,true,false⟩ (by decide +kernel)) p13
  have p15 : Certified 105 175 0x1fff03 :=
    @Certified.insert 105 175 0xfff03 195 (by decide) (fromMarked ⟨195,90,8,24,1,1,true,true⟩ (by decide +kernel)) p14
  have p16 : Certified 105 175 0x3fff03 :=
    @Certified.insert 105 175 0x1fff03 196 (by decide) (fromMarked ⟨196,91,3,48,3,48,false,false⟩ (by decide +kernel)) p15
  have p17 : Certified 105 175 0x7fff03 :=
    @Certified.insert 105 175 0x3fff03 197 (by decide) (fromMarked ⟨197,92,3,49,0,49,false,false⟩ (by decide +kernel)) p16
  have p18 : Certified 105 175 0xffff03 :=
    @Certified.insert 105 175 0x7fff03 198 (by decide) (fromMarked ⟨198,93,3,49,1,49,true,false⟩ (by decide +kernel)) p17
  have p19 : Certified 105 175 0x1ffff03 :=
    @Certified.insert 105 175 0xffff03 199 (by decide) (fromMarked ⟨199,94,4,49,1,1,true,true⟩ (by decide +kernel)) p18
  have p20 : Certified 105 175 0x3ffff03 :=
    @Certified.insert 105 175 0x1ffff03 200 (by decide) (fromMarked ⟨200,95,3,49,3,49,false,false⟩ (by decide +kernel)) p19
  have p21 : Certified 105 175 0x7ffff03 :=
    @Certified.insert 105 175 0x3ffff03 201 (by decide) (fromMarked ⟨201,96,3,50,0,50,false,false⟩ (by decide +kernel)) p20
  have p22 : Certified 105 175 0xfffff03 :=
    @Certified.insert 105 175 0x7ffff03 202 (by decide) (fromMarked ⟨202,97,3,50,1,50,true,false⟩ (by decide +kernel)) p21
  have p23 : Certified 105 175 0x1fffff03 :=
    @Certified.insert 105 175 0xfffff03 203 (by decide) (fromMarked ⟨203,98,4,50,1,1,true,true⟩ (by decide +kernel)) p22
  have p24 : Certified 105 175 0x3fffff03 :=
    @Certified.insert 105 175 0x1fffff03 204 (by decide) (fromHom ⟨204,99,7,14,0,0,2,2,2⟩ (by decide +kernel)) p23
  have p25 : Certified 105 175 0x7fffff03 :=
    @Certified.insert 105 175 0x3fffff03 205 (by decide) (fromHom ⟨205,100,7,14,0,1,2,2,2⟩ (by decide +kernel)) p24
  have p26 : Certified 105 175 0xffffff03 :=
    @Certified.insert 105 175 0x7fffff03 206 (by decide) (fromMarked ⟨206,101,12,15,10,15,false,false⟩ (by decide +kernel)) p25
  have p27 : Certified 105 175 0x1ffffff03 :=
    @Certified.insert 105 175 0xffffff03 207 (by decide) (fromMarked ⟨207,102,12,16,0,14,false,false⟩ (by decide +kernel)) p26
  have p28 : Certified 105 175 0x3ffffff03 :=
    @Certified.insert 105 175 0x1ffffff03 208 (by decide) (fromMarked ⟨208,103,3,51,3,51,false,false⟩ (by decide +kernel)) p27
  exact p28

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed108 : Certified 108 198 0xff := by
  have p0 : Certified 108 198 0 := .nil
  have p1 : Certified 108 198 0x1 :=
    @Certified.insert 108 198 0x0 198 (by decide) (fromMarked ⟨198,90,13,15,1,1,true,true⟩ (by decide +kernel)) p0
  have p2 : Certified 108 198 0x3 :=
    @Certified.insert 108 198 0x1 199 (by decide) (fromHom ⟨199,91,7,13,2,2,2,1,2⟩ (by decide +kernel)) p1
  have p3 : Certified 108 198 0x7 :=
    @Certified.insert 108 198 0x3 200 (by decide) (fromMarked ⟨200,92,9,19,9,19,false,false⟩ (by decide +kernel)) p2
  have p4 : Certified 108 198 0xf :=
    @Certified.insert 108 198 0x7 201 (by decide) (fromMarked ⟨201,93,9,20,0,20,false,false⟩ (by decide +kernel)) p3
  have p5 : Certified 108 198 0x1f :=
    @Certified.insert 108 198 0xf 202 (by decide) (fromMarked ⟨202,94,9,20,1,20,false,false⟩ (by decide +kernel)) p4
  have p6 : Certified 108 198 0x3f :=
    @Certified.insert 108 198 0x1f 203 (by decide) (fromMarked ⟨203,95,9,20,2,20,false,false⟩ (by decide +kernel)) p5
  have p7 : Certified 108 198 0x7f :=
    @Certified.insert 108 198 0x3f 204 (by decide) (fromMarked ⟨204,96,10,20,0,3,false,false⟩ (by decide +kernel)) p6
  have p8 : Certified 108 198 0xff :=
    @Certified.insert 108 198 0x7f 205 (by decide) (fromMarked ⟨205,97,4,40,4,40,false,false⟩ (by decide +kernel)) p7
  exact p8

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed111 : Certified 111 185 0xfc000fc3f := by
  have p0 : Certified 111 185 0 := .nil
  have p1 : Certified 111 185 0x1 :=
    @Certified.insert 111 185 0x0 185 (by decide) (fromMarked ⟨185,74,3,46,0,46,false,false⟩ (by decide +kernel)) p0
  have p2 : Certified 111 185 0x3 :=
    @Certified.insert 111 185 0x1 186 (by decide) (fromMarked ⟨186,75,3,46,1,46,true,false⟩ (by decide +kernel)) p1
  have p3 : Certified 111 185 0x7 :=
    @Certified.insert 111 185 0x3 187 (by decide) (fromMarked ⟨187,76,4,46,1,1,true,true⟩ (by decide +kernel)) p2
  have p4 : Certified 111 185 0xf :=
    @Certified.insert 111 185 0x7 188 (by decide) (fromMarked ⟨188,77,3,46,3,46,false,false⟩ (by decide +kernel)) p3
  have p5 : Certified 111 185 0x1f :=
    @Certified.insert 111 185 0xf 189 (by decide) (fromMarked ⟨189,78,3,47,0,47,false,false⟩ (by decide +kernel)) p4
  have p6 : Certified 111 185 0x3f :=
    @Certified.insert 111 185 0x1f 190 (by decide) (fromMarked ⟨190,79,3,47,1,47,true,false⟩ (by decide +kernel)) p5
  have p7 : Certified 111 185 0x43f :=
    @Certified.insert 111 185 0x3f 195 (by decide) (fromMarked ⟨195,84,7,24,2,24,false,false⟩ (by decide +kernel)) p6
  have p8 : Certified 111 185 0xc3f :=
    @Certified.insert 111 185 0x43f 196 (by decide) (fromMarked ⟨196,85,3,48,3,48,false,false⟩ (by decide +kernel)) p7
  have p9 : Certified 111 185 0x1c3f :=
    @Certified.insert 111 185 0xc3f 197 (by decide) (fromMarked ⟨197,86,3,49,0,49,false,false⟩ (by decide +kernel)) p8
  have p10 : Certified 111 185 0x3c3f :=
    @Certified.insert 111 185 0x1c3f 198 (by decide) (fromMarked ⟨198,87,3,49,1,49,true,false⟩ (by decide +kernel)) p9
  have p11 : Certified 111 185 0x7c3f :=
    @Certified.insert 111 185 0x3c3f 199 (by decide) (fromMarked ⟨199,88,4,49,1,1,true,true⟩ (by decide +kernel)) p10
  have p12 : Certified 111 185 0xfc3f :=
    @Certified.insert 111 185 0x7c3f 200 (by decide) (fromMarked ⟨200,89,3,49,3,49,false,false⟩ (by decide +kernel)) p11
  have p13 : Certified 111 185 0x4000fc3f :=
    @Certified.insert 111 185 0xfc3f 215 (by decide) (fromMarked ⟨215,104,4,53,1,1,true,true⟩ (by decide +kernel)) p12
  have p14 : Certified 111 185 0xc000fc3f :=
    @Certified.insert 111 185 0x4000fc3f 216 (by decide) (fromHom ⟨216,105,4,17,2,2,2,1,2⟩ (by decide +kernel)) p13
  have p15 : Certified 111 185 0x1c000fc3f :=
    @Certified.insert 111 185 0xc000fc3f 217 (by decide) (fromMarked ⟨217,106,6,30,6,30,false,false⟩ (by decide +kernel)) p14
  have p16 : Certified 111 185 0x3c000fc3f :=
    @Certified.insert 111 185 0x1c000fc3f 218 (by decide) (fromMarked ⟨218,107,6,31,0,31,false,false⟩ (by decide +kernel)) p15
  have p17 : Certified 111 185 0x7c000fc3f :=
    @Certified.insert 111 185 0x3c000fc3f 219 (by decide) (fromMarked ⟨219,108,6,31,1,31,false,false⟩ (by decide +kernel)) p16
  have p18 : Certified 111 185 0xfc000fc3f :=
    @Certified.insert 111 185 0x7c000fc3f 220 (by decide) (fromMarked ⟨220,109,3,54,3,54,false,false⟩ (by decide +kernel)) p17
  exact p18

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed114 : Certified 114 190 0x3fff := by
  have p0 : Certified 114 190 0 := .nil
  have p1 : Certified 114 190 0x1 :=
    @Certified.insert 114 190 0x0 190 (by decide) (fromMarked ⟨190,76,11,17,1,1,false,true⟩ (by decide +kernel)) p0
  have p2 : Certified 114 190 0x3 :=
    @Certified.insert 114 190 0x1 191 (by decide) (fromHom ⟨191,77,0,19,0,0,2,2,0⟩ (by decide +kernel)) p1
  have p3 : Certified 114 190 0x7 :=
    @Certified.insert 114 190 0x3 192 (by decide) (fromHom ⟨192,78,0,20,0,0,2,1,0⟩ (by decide +kernel)) p2
  have p4 : Certified 114 190 0xf :=
    @Certified.insert 114 190 0x7 193 (by decide) (fromHom ⟨193,79,1,19,0,1,2,1,2⟩ (by decide +kernel)) p3
  have p5 : Certified 114 190 0x1f :=
    @Certified.insert 114 190 0xf 194 (by decide) (fromHom ⟨194,80,2,19,0,2,2,2,1⟩ (by decide +kernel)) p4
  have p6 : Certified 114 190 0x3f :=
    @Certified.insert 114 190 0x1f 195 (by decide) (fromHom ⟨195,81,2,20,0,2,2,1,1⟩ (by decide +kernel)) p5
  have p7 : Certified 114 190 0x7f :=
    @Certified.insert 114 190 0x3f 196 (by decide) (fromMarked ⟨196,82,6,27,6,27,false,false⟩ (by decide +kernel)) p6
  have p8 : Certified 114 190 0xff :=
    @Certified.insert 114 190 0x7f 197 (by decide) (fromMarked ⟨197,83,6,28,0,28,false,false⟩ (by decide +kernel)) p7
  have p9 : Certified 114 190 0x1ff :=
    @Certified.insert 114 190 0xff 198 (by decide) (fromMarked ⟨198,84,6,28,1,28,false,false⟩ (by decide +kernel)) p8
  have p10 : Certified 114 190 0x3ff :=
    @Certified.insert 114 190 0x1ff 199 (by decide) (fromMarked ⟨199,85,4,39,3,39,false,false⟩ (by decide +kernel)) p9
  have p11 : Certified 114 190 0x7ff :=
    @Certified.insert 114 190 0x3ff 200 (by decide) (fromMarked ⟨200,86,4,39,4,39,false,false⟩ (by decide +kernel)) p10
  have p12 : Certified 114 190 0xfff :=
    @Certified.insert 114 190 0x7ff 201 (by decide) (fromMarked ⟨201,87,4,40,0,40,false,false⟩ (by decide +kernel)) p11
  have p13 : Certified 114 190 0x1fff :=
    @Certified.insert 114 190 0xfff 202 (by decide) (fromMarked ⟨202,88,4,40,1,40,true,false⟩ (by decide +kernel)) p12
  have p14 : Certified 114 190 0x3fff :=
    @Certified.insert 114 190 0x1fff 203 (by decide) (fromMarked ⟨203,89,5,40,1,1,true,true⟩ (by decide +kernel)) p13
  exact p14

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed115 : Certified 115 192 0x1 := by
  have p0 : Certified 115 192 0 := .nil
  have p1 : Certified 115 192 0x1 :=
    @Certified.insert 115 192 0x0 192 (by decide) (fromMarked ⟨192,77,2,63,2,63,false,false⟩ (by decide +kernel)) p0
  exact p1

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed117 : Certified 117 195 0x3f00003 := by
  have p0 : Certified 117 195 0 := .nil
  have p1 : Certified 117 195 0x1 :=
    @Certified.insert 117 195 0x0 195 (by decide) (fromHom ⟨195,78,3,17,2,2,2,1,2⟩ (by decide +kernel)) p0
  have p2 : Certified 117 195 0x3 :=
    @Certified.insert 117 195 0x1 196 (by decide) (fromMarked ⟨196,79,3,48,3,48,false,false⟩ (by decide +kernel)) p1
  have p3 : Certified 117 195 0x100003 :=
    @Certified.insert 117 195 0x3 215 (by decide) (fromMarked ⟨215,98,4,53,1,1,true,true⟩ (by decide +kernel)) p2
  have p4 : Certified 117 195 0x300003 :=
    @Certified.insert 117 195 0x100003 216 (by decide) (fromMarked ⟨216,99,4,43,0,43,false,false⟩ (by decide +kernel)) p3
  have p5 : Certified 117 195 0x700003 :=
    @Certified.insert 117 195 0x300003 217 (by decide) (fromMarked ⟨217,100,4,43,1,43,true,false⟩ (by decide +kernel)) p4
  have p6 : Certified 117 195 0xf00003 :=
    @Certified.insert 117 195 0x700003 218 (by decide) (fromMarked ⟨218,101,5,43,1,1,true,true⟩ (by decide +kernel)) p5
  have p7 : Certified 117 195 0x1f00003 :=
    @Certified.insert 117 195 0xf00003 219 (by decide) (fromMarked ⟨219,102,8,27,1,1,true,true⟩ (by decide +kernel)) p6
  have p8 : Certified 117 195 0x3f00003 :=
    @Certified.insert 117 195 0x1f00003 220 (by decide) (fromMarked ⟨220,103,3,54,3,54,false,false⟩ (by decide +kernel)) p7
  exact p8

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed120 : Certified 120 200 0xfff003c00f := by
  have p0 : Certified 120 200 0 := .nil
  have p1 : Certified 120 200 0x1 :=
    @Certified.insert 120 200 0x0 200 (by decide) (fromHom ⟨200,80,8,12,2,2,2,1,2⟩ (by decide +kernel)) p0
  have p2 : Certified 120 200 0x3 :=
    @Certified.insert 120 200 0x1 201 (by decide) (fromHom ⟨201,81,4,16,0,0,2,2,2⟩ (by decide +kernel)) p1
  have p3 : Certified 120 200 0x7 :=
    @Certified.insert 120 200 0x3 202 (by decide) (fromMarked ⟨202,82,6,28,5,28,false,false⟩ (by decide +kernel)) p2
  have p4 : Certified 120 200 0xf :=
    @Certified.insert 120 200 0x7 203 (by decide) (fromMarked ⟨203,83,6,29,0,28,false,false⟩ (by decide +kernel)) p3
  have p5 : Certified 120 200 0x400f :=
    @Certified.insert 120 200 0xf 214 (by decide) (fromHom ⟨214,94,1,21,0,1,2,1,1⟩ (by decide +kernel)) p4
  have p6 : Certified 120 200 0xc00f :=
    @Certified.insert 120 200 0x400f 215 (by decide) (fromHom ⟨215,95,2,20,1,2,2,2,1⟩ (by decide +kernel)) p5
  have p7 : Certified 120 200 0x1c00f :=
    @Certified.insert 120 200 0xc00f 216 (by decide) (fromHom ⟨216,96,2,21,1,2,2,1,1⟩ (by decide +kernel)) p6
  have p8 : Certified 120 200 0x3c00f :=
    @Certified.insert 120 200 0x1c00f 217 (by decide) (fromMarked ⟨217,97,6,30,6,30,false,false⟩ (by decide +kernel)) p7
  have p9 : Certified 120 200 0x1003c00f :=
    @Certified.insert 120 200 0x3c00f 228 (by decide) (fromHom ⟨228,108,3,18,1,1,2,2,2⟩ (by decide +kernel)) p8
  have p10 : Certified 120 200 0x3003c00f :=
    @Certified.insert 120 200 0x1003c00f 229 (by decide) (fromHom ⟨229,109,2,19,0,0,2,2,2⟩ (by decide +kernel)) p9
  have p11 : Certified 120 200 0x7003c00f :=
    @Certified.insert 120 200 0x3003c00f 230 (by decide) (fromHom ⟨230,110,2,19,0,1,2,2,2⟩ (by decide +kernel)) p10
  have p12 : Certified 120 200 0xf003c00f :=
    @Certified.insert 120 200 0x7003c00f 231 (by decide) (fromMarked ⟨231,111,6,32,6,32,false,false⟩ (by decide +kernel)) p11
  have p13 : Certified 120 200 0x1f003c00f :=
    @Certified.insert 120 200 0xf003c00f 232 (by decide) (fromMarked ⟨232,112,6,33,0,33,false,false⟩ (by decide +kernel)) p12
  have p14 : Certified 120 200 0x3f003c00f :=
    @Certified.insert 120 200 0x1f003c00f 233 (by decide) (fromMarked ⟨233,113,6,33,1,33,true,false⟩ (by decide +kernel)) p13
  have p15 : Certified 120 200 0x7f003c00f :=
    @Certified.insert 120 200 0x3f003c00f 234 (by decide) (fromMarked ⟨234,114,7,33,1,1,true,true⟩ (by decide +kernel)) p14
  have p16 : Certified 120 200 0xff003c00f :=
    @Certified.insert 120 200 0x7f003c00f 235 (by decide) (fromMarked ⟨235,115,12,18,0,18,false,false⟩ (by decide +kernel)) p15
  have p17 : Certified 120 200 0x1ff003c00f :=
    @Certified.insert 120 200 0xff003c00f 236 (by decide) (fromMarked ⟨236,116,12,18,1,18,false,false⟩ (by decide +kernel)) p16
  have p18 : Certified 120 200 0x3ff003c00f :=
    @Certified.insert 120 200 0x1ff003c00f 237 (by decide) (fromMarked ⟨237,117,6,33,5,33,false,false⟩ (by decide +kernel)) p17
  have p19 : Certified 120 200 0x7ff003c00f :=
    @Certified.insert 120 200 0x3ff003c00f 238 (by decide) (fromMarked ⟨238,118,6,34,0,33,false,false⟩ (by decide +kernel)) p18
  have p20 : Certified 120 200 0xfff003c00f :=
    @Certified.insert 120 200 0x7ff003c00f 239 (by decide) (fromMarked ⟨239,119,6,34,0,34,false,false⟩ (by decide +kernel)) p19
  exact p20

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed123 : Certified 123 215 0x3f := by
  have p0 : Certified 123 215 0 := .nil
  have p1 : Certified 123 215 0x1 :=
    @Certified.insert 123 215 0x0 215 (by decide) (fromMarked ⟨215,92,4,53,1,1,true,true⟩ (by decide +kernel)) p0
  have p2 : Certified 123 215 0x3 :=
    @Certified.insert 123 215 0x1 216 (by decide) (fromMarked ⟨216,93,6,30,6,29,false,false⟩ (by decide +kernel)) p1
  have p3 : Certified 123 215 0x7 :=
    @Certified.insert 123 215 0x3 217 (by decide) (fromMarked ⟨217,94,6,31,0,30,false,false⟩ (by decide +kernel)) p2
  have p4 : Certified 123 215 0xf :=
    @Certified.insert 123 215 0x7 218 (by decide) (fromMarked ⟨218,95,6,31,0,31,false,false⟩ (by decide +kernel)) p3
  have p5 : Certified 123 215 0x1f :=
    @Certified.insert 123 215 0xf 219 (by decide) (fromMarked ⟨219,96,6,31,1,31,true,false⟩ (by decide +kernel)) p4
  have p6 : Certified 123 215 0x3f :=
    @Certified.insert 123 215 0x1f 220 (by decide) (fromMarked ⟨220,97,3,54,3,54,false,false⟩ (by decide +kernel)) p5
  exact p6

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed126 : Certified 126 230 0x3f := by
  have p0 : Certified 126 230 0 := .nil
  have p1 : Certified 126 230 0x1 :=
    @Certified.insert 126 230 0x0 230 (by decide) (fromHom ⟨230,104,9,20,2,1,2,1,1⟩ (by decide +kernel)) p0
  have p2 : Certified 126 230 0x3 :=
    @Certified.insert 126 230 0x1 231 (by decide) (fromHom ⟨231,105,4,44,2,2,0,2,2⟩ (by decide +kernel)) p1
  have p3 : Certified 126 230 0x7 :=
    @Certified.insert 126 230 0x3 232 (by decide) (fromMarked ⟨232,106,7,28,7,28,false,false⟩ (by decide +kernel)) p2
  have p4 : Certified 126 230 0xf :=
    @Certified.insert 126 230 0x7 233 (by decide) (fromMarked ⟨233,107,7,29,0,29,false,false⟩ (by decide +kernel)) p3
  have p5 : Certified 126 230 0x1f :=
    @Certified.insert 126 230 0xf 234 (by decide) (fromMarked ⟨234,108,7,29,1,29,false,false⟩ (by decide +kernel)) p4
  have p6 : Certified 126 230 0x3f :=
    @Certified.insert 126 230 0x1f 235 (by decide) (fromMarked ⟨235,109,4,46,4,46,false,false⟩ (by decide +kernel)) p5
  exact p6

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed129 : Certified 129 215 0x3f := by
  have p0 : Certified 129 215 0 := .nil
  have p1 : Certified 129 215 0x1 :=
    @Certified.insert 129 215 0x0 215 (by decide) (fromMarked ⟨215,86,4,53,1,1,true,true⟩ (by decide +kernel)) p0
  have p2 : Certified 129 215 0x3 :=
    @Certified.insert 129 215 0x1 216 (by decide) (fromMarked ⟨216,87,7,27,0,26,false,false⟩ (by decide +kernel)) p1
  have p3 : Certified 129 215 0x7 :=
    @Certified.insert 129 215 0x3 217 (by decide) (fromMarked ⟨217,88,7,27,0,27,false,false⟩ (by decide +kernel)) p2
  have p4 : Certified 129 215 0xf :=
    @Certified.insert 129 215 0x7 218 (by decide) (fromMarked ⟨218,89,7,27,1,27,true,false⟩ (by decide +kernel)) p3
  have p5 : Certified 129 215 0x1f :=
    @Certified.insert 129 215 0xf 219 (by decide) (fromMarked ⟨219,90,8,27,1,1,true,true⟩ (by decide +kernel)) p4
  have p6 : Certified 129 215 0x3f :=
    @Certified.insert 129 215 0x1f 220 (by decide) (fromMarked ⟨220,91,3,54,3,54,false,false⟩ (by decide +kernel)) p5
  exact p6

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed132 : Certified 132 220 0xffff := by
  have p0 : Certified 132 220 0 := .nil
  have p1 : Certified 132 220 0x1 :=
    @Certified.insert 132 220 0x0 220 (by decide) (fromHom ⟨220,88,6,16,1,1,2,1,2⟩ (by decide +kernel)) p0
  have p2 : Certified 132 220 0x3 :=
    @Certified.insert 132 220 0x1 221 (by decide) (fromMarked ⟨221,89,12,16,12,16,false,false⟩ (by decide +kernel)) p1
  have p3 : Certified 132 220 0x7 :=
    @Certified.insert 132 220 0x3 222 (by decide) (fromMarked ⟨222,90,12,17,0,17,false,false⟩ (by decide +kernel)) p2
  have p4 : Certified 132 220 0xf :=
    @Certified.insert 132 220 0x7 223 (by decide) (fromMarked ⟨223,91,12,17,1,17,true,false⟩ (by decide +kernel)) p3
  have p5 : Certified 132 220 0x1f :=
    @Certified.insert 132 220 0xf 224 (by decide) (fromMarked ⟨224,92,13,17,1,1,true,true⟩ (by decide +kernel)) p4
  have p6 : Certified 132 220 0x3f :=
    @Certified.insert 132 220 0x1f 225 (by decide) (fromMarked ⟨225,93,8,24,8,24,false,false⟩ (by decide +kernel)) p5
  have p7 : Certified 132 220 0x7f :=
    @Certified.insert 132 220 0x3f 226 (by decide) (fromMarked ⟨226,94,8,25,0,25,false,false⟩ (by decide +kernel)) p6
  have p8 : Certified 132 220 0xff :=
    @Certified.insert 132 220 0x7f 227 (by decide) (fromMarked ⟨227,95,8,25,1,25,false,false⟩ (by decide +kernel)) p7
  have p9 : Certified 132 220 0x1ff :=
    @Certified.insert 132 220 0xff 228 (by decide) (fromMarked ⟨228,96,9,25,1,1,false,true⟩ (by decide +kernel)) p8
  have p10 : Certified 132 220 0x3ff :=
    @Certified.insert 132 220 0x1ff 229 (by decide) (fromMarked ⟨229,97,4,45,3,45,false,false⟩ (by decide +kernel)) p9
  have p11 : Certified 132 220 0x7ff :=
    @Certified.insert 132 220 0x3ff 230 (by decide) (fromMarked ⟨230,98,4,46,0,45,false,false⟩ (by decide +kernel)) p10
  have p12 : Certified 132 220 0xfff :=
    @Certified.insert 132 220 0x7ff 231 (by decide) (fromMarked ⟨231,99,4,46,0,46,false,false⟩ (by decide +kernel)) p11
  have p13 : Certified 132 220 0x1fff :=
    @Certified.insert 132 220 0xfff 232 (by decide) (fromMarked ⟨232,100,4,46,1,46,true,false⟩ (by decide +kernel)) p12
  have p14 : Certified 132 220 0x3fff :=
    @Certified.insert 132 220 0x1fff 233 (by decide) (fromMarked ⟨233,101,5,46,1,1,true,true⟩ (by decide +kernel)) p13
  have p15 : Certified 132 220 0x7fff :=
    @Certified.insert 132 220 0x3fff 234 (by decide) (fromHom ⟨234,102,1,21,0,1,2,1,2⟩ (by decide +kernel)) p14
  have p16 : Certified 132 220 0xffff :=
    @Certified.insert 132 220 0x7fff 235 (by decide) (fromMarked ⟨235,103,4,46,4,46,false,false⟩ (by decide +kernel)) p15
  exact p16

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed135 : Certified 135 225 0x3fffc003fff := by
  have p0 : Certified 135 225 0 := .nil
  have p1 : Certified 135 225 0x1 :=
    @Certified.insert 135 225 0x0 225 (by decide) (fromMarked ⟨225,90,3,56,0,56,false,false⟩ (by decide +kernel)) p0
  have p2 : Certified 135 225 0x3 :=
    @Certified.insert 135 225 0x1 226 (by decide) (fromMarked ⟨226,91,3,56,1,56,true,false⟩ (by decide +kernel)) p1
  have p3 : Certified 135 225 0x7 :=
    @Certified.insert 135 225 0x3 227 (by decide) (fromMarked ⟨227,92,4,56,1,1,true,true⟩ (by decide +kernel)) p2
  have p4 : Certified 135 225 0xf :=
    @Certified.insert 135 225 0x7 228 (by decide) (fromMarked ⟨228,93,11,19,0,18,false,false⟩ (by decide +kernel)) p3
  have p5 : Certified 135 225 0x1f :=
    @Certified.insert 135 225 0xf 229 (by decide) (fromMarked ⟨229,94,11,19,0,19,false,false⟩ (by decide +kernel)) p4
  have p6 : Certified 135 225 0x3f :=
    @Certified.insert 135 225 0x1f 230 (by decide) (fromMarked ⟨230,95,11,19,1,19,false,false⟩ (by decide +kernel)) p5
  have p7 : Certified 135 225 0x7f :=
    @Certified.insert 135 225 0x3f 231 (by decide) (fromMarked ⟨231,96,12,19,0,2,false,false⟩ (by decide +kernel)) p6
  have p8 : Certified 135 225 0xff :=
    @Certified.insert 135 225 0x7f 232 (by decide) (fromMarked ⟨232,97,3,57,3,57,false,false⟩ (by decide +kernel)) p7
  have p9 : Certified 135 225 0x1ff :=
    @Certified.insert 135 225 0xff 233 (by decide) (fromMarked ⟨233,98,3,58,0,58,false,false⟩ (by decide +kernel)) p8
  have p10 : Certified 135 225 0x3ff :=
    @Certified.insert 135 225 0x1ff 234 (by decide) (fromMarked ⟨234,99,3,58,1,58,true,false⟩ (by decide +kernel)) p9
  have p11 : Certified 135 225 0x7ff :=
    @Certified.insert 135 225 0x3ff 235 (by decide) (fromMarked ⟨235,100,4,58,1,1,true,true⟩ (by decide +kernel)) p10
  have p12 : Certified 135 225 0xfff :=
    @Certified.insert 135 225 0x7ff 236 (by decide) (fromMarked ⟨236,101,3,58,3,58,false,false⟩ (by decide +kernel)) p11
  have p13 : Certified 135 225 0x1fff :=
    @Certified.insert 135 225 0xfff 237 (by decide) (fromMarked ⟨237,102,3,59,0,59,false,false⟩ (by decide +kernel)) p12
  have p14 : Certified 135 225 0x3fff :=
    @Certified.insert 135 225 0x1fff 238 (by decide) (fromMarked ⟨238,103,3,59,1,59,true,false⟩ (by decide +kernel)) p13
  have p15 : Certified 135 225 0x4003fff :=
    @Certified.insert 135 225 0x3fff 251 (by decide) (fromMarked ⟨251,116,4,62,1,1,true,true⟩ (by decide +kernel)) p14
  have p16 : Certified 135 225 0xc003fff :=
    @Certified.insert 135 225 0x4003fff 252 (by decide) (fromMarked ⟨252,117,6,35,6,35,false,false⟩ (by decide +kernel)) p15
  have p17 : Certified 135 225 0x1c003fff :=
    @Certified.insert 135 225 0xc003fff 253 (by decide) (fromMarked ⟨253,118,6,36,0,36,false,false⟩ (by decide +kernel)) p16
  have p18 : Certified 135 225 0x3c003fff :=
    @Certified.insert 135 225 0x1c003fff 254 (by decide) (fromMarked ⟨254,119,6,36,1,36,false,false⟩ (by decide +kernel)) p17
  have p19 : Certified 135 225 0x7c003fff :=
    @Certified.insert 135 225 0x3c003fff 255 (by decide) (fromMarked ⟨255,120,6,36,2,36,false,false⟩ (by decide +kernel)) p18
  have p20 : Certified 135 225 0xfc003fff :=
    @Certified.insert 135 225 0x7c003fff 256 (by decide) (fromMarked ⟨256,121,3,63,3,63,false,false⟩ (by decide +kernel)) p19
  have p21 : Certified 135 225 0x1fc003fff :=
    @Certified.insert 135 225 0xfc003fff 257 (by decide) (fromMarked ⟨257,122,3,64,0,64,false,false⟩ (by decide +kernel)) p20
  have p22 : Certified 135 225 0x3fc003fff :=
    @Certified.insert 135 225 0x1fc003fff 258 (by decide) (fromMarked ⟨258,123,3,64,1,64,true,false⟩ (by decide +kernel)) p21
  have p23 : Certified 135 225 0x7fc003fff :=
    @Certified.insert 135 225 0x3fc003fff 259 (by decide) (fromMarked ⟨259,124,4,64,1,1,true,true⟩ (by decide +kernel)) p22
  have p24 : Certified 135 225 0xffc003fff :=
    @Certified.insert 135 225 0x7fc003fff 260 (by decide) (fromMarked ⟨260,125,3,64,3,64,false,false⟩ (by decide +kernel)) p23
  have p25 : Certified 135 225 0x1ffc003fff :=
    @Certified.insert 135 225 0xffc003fff 261 (by decide) (fromMarked ⟨261,126,3,65,0,65,false,false⟩ (by decide +kernel)) p24
  have p26 : Certified 135 225 0x3ffc003fff :=
    @Certified.insert 135 225 0x1ffc003fff 262 (by decide) (fromMarked ⟨262,127,3,65,1,65,true,false⟩ (by decide +kernel)) p25
  have p27 : Certified 135 225 0x7ffc003fff :=
    @Certified.insert 135 225 0x3ffc003fff 263 (by decide) (fromMarked ⟨263,128,4,65,1,1,true,true⟩ (by decide +kernel)) p26
  have p28 : Certified 135 225 0xfffc003fff :=
    @Certified.insert 135 225 0x7ffc003fff 264 (by decide) (fromMarked ⟨264,129,7,32,7,32,false,false⟩ (by decide +kernel)) p27
  have p29 : Certified 135 225 0x1fffc003fff :=
    @Certified.insert 135 225 0xfffc003fff 265 (by decide) (fromMarked ⟨265,130,7,33,0,33,false,false⟩ (by decide +kernel)) p28
  have p30 : Certified 135 225 0x3fffc003fff :=
    @Certified.insert 135 225 0x1fffc003fff 266 (by decide) (fromMarked ⟨266,131,6,37,6,37,false,false⟩ (by decide +kernel)) p29
  exact p30

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed138 : Certified 138 230 0x3f := by
  have p0 : Certified 138 230 0 := .nil
  have p1 : Certified 138 230 0x1 :=
    @Certified.insert 138 230 0x0 230 (by decide) (fromMarked ⟨230,92,10,20,9,20,false,false⟩ (by decide +kernel)) p0
  have p2 : Certified 138 230 0x3 :=
    @Certified.insert 138 230 0x1 231 (by decide) (fromMarked ⟨231,93,7,28,6,28,false,false⟩ (by decide +kernel)) p1
  have p3 : Certified 138 230 0x7 :=
    @Certified.insert 138 230 0x3 232 (by decide) (fromMarked ⟨232,94,7,29,0,28,false,false⟩ (by decide +kernel)) p2
  have p4 : Certified 138 230 0xf :=
    @Certified.insert 138 230 0x7 233 (by decide) (fromMarked ⟨233,95,7,29,0,29,false,false⟩ (by decide +kernel)) p3
  have p5 : Certified 138 230 0x1f :=
    @Certified.insert 138 230 0xf 234 (by decide) (fromMarked ⟨234,96,7,29,1,29,true,false⟩ (by decide +kernel)) p4
  have p6 : Certified 138 230 0x3f :=
    @Certified.insert 138 230 0x1f 235 (by decide) (fromMarked ⟨235,97,4,46,4,46,false,false⟩ (by decide +kernel)) p5
  exact p6

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed141 : Certified 141 279 0x3 := by
  have p0 : Certified 141 279 0 := .nil
  have p1 : Certified 141 279 0x1 :=
    @Certified.insert 141 279 0x0 279 (by decide) (fromMarked ⟨279,138,13,20,0,18,false,false⟩ (by decide +kernel)) p0
  have p2 : Certified 141 279 0x3 :=
    @Certified.insert 141 279 0x1 280 (by decide) (fromMarked ⟨280,139,3,69,3,69,false,false⟩ (by decide +kernel)) p1
  exact p2

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed144 : Certified 144 262 0xf := by
  have p0 : Certified 144 262 0 := .nil
  have p1 : Certified 144 262 0x1 :=
    @Certified.insert 144 262 0x0 262 (by decide) (fromMarked ⟨262,118,9,26,1,26,true,false⟩ (by decide +kernel)) p0
  have p2 : Certified 144 262 0x3 :=
    @Certified.insert 144 262 0x1 263 (by decide) (fromMarked ⟨263,119,10,26,1,1,true,true⟩ (by decide +kernel)) p1
  have p3 : Certified 144 262 0x7 :=
    @Certified.insert 144 262 0x3 264 (by decide) (fromHom ⟨264,120,9,14,2,2,2,1,2⟩ (by decide +kernel)) p2
  have p4 : Certified 144 262 0xf :=
    @Certified.insert 144 262 0x7 265 (by decide) (fromMarked ⟨265,121,4,52,4,52,false,false⟩ (by decide +kernel)) p3
  exact p4

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed147 : Certified 147 247 0x30000000f := by
  have p0 : Certified 147 247 0 := .nil
  have p1 : Certified 147 247 0x1 :=
    @Certified.insert 147 247 0x0 247 (by decide) (fromMarked ⟨247,100,4,61,1,1,true,true⟩ (by decide +kernel)) p0
  have p2 : Certified 147 247 0x3 :=
    @Certified.insert 147 247 0x1 248 (by decide) (fromMarked ⟨248,101,3,61,3,61,false,false⟩ (by decide +kernel)) p1
  have p3 : Certified 147 247 0x7 :=
    @Certified.insert 147 247 0x3 249 (by decide) (fromMarked ⟨249,102,3,62,0,62,false,false⟩ (by decide +kernel)) p2
  have p4 : Certified 147 247 0xf :=
    @Certified.insert 147 247 0x7 250 (by decide) (fromMarked ⟨250,103,3,62,1,62,true,false⟩ (by decide +kernel)) p3
  have p5 : Certified 147 247 0x10000000f :=
    @Certified.insert 147 247 0xf 279 (by decide) (fromMarked ⟨279,132,12,23,1,1,true,true⟩ (by decide +kernel)) p4
  have p6 : Certified 147 247 0x30000000f :=
    @Certified.insert 147 247 0x10000000f 280 (by decide) (fromMarked ⟨280,133,3,69,3,69,false,false⟩ (by decide +kernel)) p5
  exact p6

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed150 : Certified 150 250 0x3fffc0000f := by
  have p0 : Certified 150 250 0 := .nil
  have p1 : Certified 150 250 0x1 :=
    @Certified.insert 150 250 0x0 250 (by decide) (fromMarked ⟨250,100,13,19,1,1,true,true⟩ (by decide +kernel)) p0
  have p2 : Certified 150 250 0x3 :=
    @Certified.insert 150 250 0x1 251 (by decide) (fromHom ⟨251,101,2,20,0,0,2,2,2⟩ (by decide +kernel)) p1
  have p3 : Certified 150 250 0x7 :=
    @Certified.insert 150 250 0x3 252 (by decide) (fromHom ⟨252,102,2,20,0,1,2,2,2⟩ (by decide +kernel)) p2
  have p4 : Certified 150 250 0xf :=
    @Certified.insert 150 250 0x7 253 (by decide) (fromMarked ⟨253,103,10,22,10,22,false,false⟩ (by decide +kernel)) p3
  have p5 : Certified 150 250 0x40000f :=
    @Certified.insert 150 250 0xf 272 (by decide) (fromMarked ⟨272,122,6,39,0,37,false,false⟩ (by decide +kernel)) p4
  have p6 : Certified 150 250 0xc0000f :=
    @Certified.insert 150 250 0x40000f 273 (by decide) (fromMarked ⟨273,123,6,39,0,38,false,false⟩ (by decide +kernel)) p5
  have p7 : Certified 150 250 0x1c0000f :=
    @Certified.insert 150 250 0xc0000f 274 (by decide) (fromMarked ⟨274,124,6,39,0,39,false,false⟩ (by decide +kernel)) p6
  have p8 : Certified 150 250 0x3c0000f :=
    @Certified.insert 150 250 0x1c0000f 275 (by decide) (fromMarked ⟨275,125,6,39,1,39,true,false⟩ (by decide +kernel)) p7
  have p9 : Certified 150 250 0x7c0000f :=
    @Certified.insert 150 250 0x3c0000f 276 (by decide) (fromMarked ⟨276,126,7,39,1,1,true,true⟩ (by decide +kernel)) p8
  have p10 : Certified 150 250 0xfc0000f :=
    @Certified.insert 150 250 0x7c0000f 277 (by decide) (fromMarked ⟨277,127,13,21,1,2,true,false⟩ (by decide +kernel)) p9
  have p11 : Certified 150 250 0x1fc0000f :=
    @Certified.insert 150 250 0xfc0000f 278 (by decide) (fromHom ⟨278,128,0,24,0,0,2,1,0⟩ (by decide +kernel)) p10
  have p12 : Certified 150 250 0x3fc0000f :=
    @Certified.insert 150 250 0x1fc0000f 279 (by decide) (fromMarked ⟨279,129,8,30,8,30,false,false⟩ (by decide +kernel)) p11
  have p13 : Certified 150 250 0x7fc0000f :=
    @Certified.insert 150 250 0x3fc0000f 280 (by decide) (fromMarked ⟨280,130,8,31,0,31,false,false⟩ (by decide +kernel)) p12
  have p14 : Certified 150 250 0xffc0000f :=
    @Certified.insert 150 250 0x7fc0000f 281 (by decide) (fromMarked ⟨281,131,8,31,1,31,true,false⟩ (by decide +kernel)) p13
  have p15 : Certified 150 250 0x1ffc0000f :=
    @Certified.insert 150 250 0xffc0000f 282 (by decide) (fromMarked ⟨282,132,9,31,1,1,true,true⟩ (by decide +kernel)) p14
  have p16 : Certified 150 250 0x3ffc0000f :=
    @Certified.insert 150 250 0x1ffc0000f 283 (by decide) (fromHom ⟨283,133,5,19,2,2,2,1,2⟩ (by decide +kernel)) p15
  have p17 : Certified 150 250 0x7ffc0000f :=
    @Certified.insert 150 250 0x3ffc0000f 284 (by decide) (fromHom ⟨284,134,6,18,2,2,2,1,2⟩ (by decide +kernel)) p16
  have p18 : Certified 150 250 0xfffc0000f :=
    @Certified.insert 150 250 0x7ffc0000f 285 (by decide) (fromHom ⟨285,135,7,17,2,2,2,1,2⟩ (by decide +kernel)) p17
  have p19 : Certified 150 250 0x1fffc0000f :=
    @Certified.insert 150 250 0xfffc0000f 286 (by decide) (fromMarked ⟨286,136,15,17,15,15,false,false⟩ (by decide +kernel)) p18
  have p20 : Certified 150 250 0x3fffc0000f :=
    @Certified.insert 150 250 0x1fffc0000f 287 (by decide) (fromMarked ⟨287,137,6,40,6,40,false,false⟩ (by decide +kernel)) p19
  exact p20

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed153 : Certified 153 255 0x300003f := by
  have p0 : Certified 153 255 0 := .nil
  have p1 : Certified 153 255 0x1 :=
    @Certified.insert 153 255 0x0 255 (by decide) (fromMarked ⟨255,102,15,16,0,14,false,false⟩ (by decide +kernel)) p0
  have p2 : Certified 153 255 0x3 :=
    @Certified.insert 153 255 0x1 256 (by decide) (fromMarked ⟨256,103,3,63,3,63,false,false⟩ (by decide +kernel)) p1
  have p3 : Certified 153 255 0x7 :=
    @Certified.insert 153 255 0x3 257 (by decide) (fromMarked ⟨257,104,3,64,0,64,false,false⟩ (by decide +kernel)) p2
  have p4 : Certified 153 255 0xf :=
    @Certified.insert 153 255 0x7 258 (by decide) (fromMarked ⟨258,105,3,64,1,64,true,false⟩ (by decide +kernel)) p3
  have p5 : Certified 153 255 0x1f :=
    @Certified.insert 153 255 0xf 259 (by decide) (fromMarked ⟨259,106,4,64,1,1,true,true⟩ (by decide +kernel)) p4
  have p6 : Certified 153 255 0x3f :=
    @Certified.insert 153 255 0x1f 260 (by decide) (fromMarked ⟨260,107,3,64,3,64,false,false⟩ (by decide +kernel)) p5
  have p7 : Certified 153 255 0x100003f :=
    @Certified.insert 153 255 0x3f 279 (by decide) (fromMarked ⟨279,126,11,25,0,3,false,false⟩ (by decide +kernel)) p6
  have p8 : Certified 153 255 0x300003f :=
    @Certified.insert 153 255 0x100003f 280 (by decide) (fromMarked ⟨280,127,3,69,3,69,false,false⟩ (by decide +kernel)) p7
  exact p8

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed156 : Certified 156 260 0x3f := by
  have p0 : Certified 156 260 0 := .nil
  have p1 : Certified 156 260 0x1 :=
    @Certified.insert 156 260 0x0 260 (by decide) (fromMarked ⟨260,104,6,37,0,37,false,false⟩ (by decide +kernel)) p0
  have p2 : Certified 156 260 0x3 :=
    @Certified.insert 156 260 0x1 261 (by decide) (fromMarked ⟨261,105,6,37,1,37,true,false⟩ (by decide +kernel)) p1
  have p3 : Certified 156 260 0x7 :=
    @Certified.insert 156 260 0x3 262 (by decide) (fromMarked ⟨262,106,7,37,1,1,true,true⟩ (by decide +kernel)) p2
  have p4 : Certified 156 260 0xf :=
    @Certified.insert 156 260 0x7 263 (by decide) (fromHom ⟨263,107,12,14,1,1,2,1,2⟩ (by decide +kernel)) p3
  have p5 : Certified 156 260 0x1f :=
    @Certified.insert 156 260 0xf 264 (by decide) (fromHom ⟨264,108,4,22,2,2,2,2,0⟩ (by decide +kernel)) p4
  have p6 : Certified 156 260 0x3f :=
    @Certified.insert 156 260 0x1f 265 (by decide) (fromMarked ⟨265,109,4,52,4,52,false,false⟩ (by decide +kernel)) p5
  exact p6

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed159 : Certified 159 279 0x3 := by
  have p0 : Certified 159 279 0 := .nil
  have p1 : Certified 159 279 0x1 :=
    @Certified.insert 159 279 0x0 279 (by decide) (fromHom ⟨279,120,1,23,0,1,2,1,2⟩ (by decide +kernel)) p0
  have p2 : Certified 159 279 0x3 :=
    @Certified.insert 159 279 0x1 280 (by decide) (fromMarked ⟨280,121,3,69,3,69,false,false⟩ (by decide +kernel)) p1
  exact p2

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed165 : Certified 165 279 0x3ffffff := by
  have p0 : Certified 165 279 0 := .nil
  have p1 : Certified 165 279 0x1 :=
    @Certified.insert 165 279 0x0 279 (by decide) (fromMarked ⟨279,114,12,23,1,1,true,true⟩ (by decide +kernel)) p0
  have p2 : Certified 165 279 0x3 :=
    @Certified.insert 165 279 0x1 280 (by decide) (fromMarked ⟨280,115,3,69,3,69,false,false⟩ (by decide +kernel)) p1
  have p3 : Certified 165 279 0x7 :=
    @Certified.insert 165 279 0x3 281 (by decide) (fromMarked ⟨281,116,3,70,0,70,false,false⟩ (by decide +kernel)) p2
  have p4 : Certified 165 279 0xf :=
    @Certified.insert 165 279 0x7 282 (by decide) (fromMarked ⟨282,117,3,70,1,70,true,false⟩ (by decide +kernel)) p3
  have p5 : Certified 165 279 0x1f :=
    @Certified.insert 165 279 0xf 283 (by decide) (fromMarked ⟨283,118,4,70,1,1,true,true⟩ (by decide +kernel)) p4
  have p6 : Certified 165 279 0x3f :=
    @Certified.insert 165 279 0x1f 284 (by decide) (fromMarked ⟨284,119,3,70,3,70,false,false⟩ (by decide +kernel)) p5
  have p7 : Certified 165 279 0x7f :=
    @Certified.insert 165 279 0x3f 285 (by decide) (fromMarked ⟨285,120,3,71,0,71,false,false⟩ (by decide +kernel)) p6
  have p8 : Certified 165 279 0xff :=
    @Certified.insert 165 279 0x7f 286 (by decide) (fromMarked ⟨286,121,3,71,1,71,true,false⟩ (by decide +kernel)) p7
  have p9 : Certified 165 279 0x1ff :=
    @Certified.insert 165 279 0xff 287 (by decide) (fromMarked ⟨287,122,4,71,1,1,true,true⟩ (by decide +kernel)) p8
  have p10 : Certified 165 279 0x3ff :=
    @Certified.insert 165 279 0x1ff 288 (by decide) (fromMarked ⟨288,123,6,41,0,41,false,false⟩ (by decide +kernel)) p9
  have p11 : Certified 165 279 0x7ff :=
    @Certified.insert 165 279 0x3ff 289 (by decide) (fromMarked ⟨289,124,6,41,1,41,true,false⟩ (by decide +kernel)) p10
  have p12 : Certified 165 279 0xfff :=
    @Certified.insert 165 279 0x7ff 290 (by decide) (fromMarked ⟨290,125,7,41,1,1,true,false⟩ (by decide +kernel)) p11
  have p13 : Certified 165 279 0x1fff :=
    @Certified.insert 165 279 0xfff 291 (by decide) (fromMarked ⟨291,126,8,36,1,1,true,true⟩ (by decide +kernel)) p12
  have p14 : Certified 165 279 0x3fff :=
    @Certified.insert 165 279 0x1fff 292 (by decide) (fromMarked ⟨292,127,3,72,3,72,false,false⟩ (by decide +kernel)) p13
  have p15 : Certified 165 279 0x7fff :=
    @Certified.insert 165 279 0x3fff 293 (by decide) (fromMarked ⟨293,128,3,73,0,73,false,false⟩ (by decide +kernel)) p14
  have p16 : Certified 165 279 0xffff :=
    @Certified.insert 165 279 0x7fff 294 (by decide) (fromMarked ⟨294,129,3,73,1,73,true,false⟩ (by decide +kernel)) p15
  have p17 : Certified 165 279 0x1ffff :=
    @Certified.insert 165 279 0xffff 295 (by decide) (fromMarked ⟨295,130,4,73,1,1,true,true⟩ (by decide +kernel)) p16
  have p18 : Certified 165 279 0x3ffff :=
    @Certified.insert 165 279 0x1ffff 296 (by decide) (fromMarked ⟨296,131,3,73,3,73,false,false⟩ (by decide +kernel)) p17
  have p19 : Certified 165 279 0x7ffff :=
    @Certified.insert 165 279 0x3ffff 297 (by decide) (fromMarked ⟨297,132,3,74,0,74,false,false⟩ (by decide +kernel)) p18
  have p20 : Certified 165 279 0xfffff :=
    @Certified.insert 165 279 0x7ffff 298 (by decide) (fromMarked ⟨298,133,3,74,1,74,true,false⟩ (by decide +kernel)) p19
  have p21 : Certified 165 279 0x1fffff :=
    @Certified.insert 165 279 0xfffff 299 (by decide) (fromMarked ⟨299,134,4,74,1,1,true,true⟩ (by decide +kernel)) p20
  have p22 : Certified 165 279 0x3fffff :=
    @Certified.insert 165 279 0x1fffff 300 (by decide) (fromMarked ⟨300,135,12,23,0,23,false,false⟩ (by decide +kernel)) p21
  have p23 : Certified 165 279 0x7fffff :=
    @Certified.insert 165 279 0x3fffff 301 (by decide) (fromMarked ⟨301,136,12,23,1,23,true,false⟩ (by decide +kernel)) p22
  have p24 : Certified 165 279 0xffffff :=
    @Certified.insert 165 279 0x7fffff 302 (by decide) (fromMarked ⟨302,137,13,23,1,1,true,true⟩ (by decide +kernel)) p23
  have p25 : Certified 165 279 0x1ffffff :=
    @Certified.insert 165 279 0xffffff 303 (by decide) (fromMarked ⟨303,138,15,19,0,17,false,false⟩ (by decide +kernel)) p24
  have p26 : Certified 165 279 0x3ffffff :=
    @Certified.insert 165 279 0x1ffffff 304 (by decide) (fromMarked ⟨304,139,3,75,3,75,false,false⟩ (by decide +kernel)) p25
  exact p26

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed168 : Certified 168 294 0x3 := by
  have p0 : Certified 168 294 0 := .nil
  have p1 : Certified 168 294 0x1 :=
    @Certified.insert 168 294 0x0 294 (by decide) (fromMarked ⟨294,126,10,29,1,2,true,false⟩ (by decide +kernel)) p0
  have p2 : Certified 168 294 0x3 :=
    @Certified.insert 168 294 0x1 295 (by decide) (fromMarked ⟨295,127,4,58,4,58,false,false⟩ (by decide +kernel)) p1
  exact p2

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed180 : Certified 180 316 0xf := by
  have p0 : Certified 180 316 0 := .nil
  have p1 : Certified 180 316 0x1 :=
    @Certified.insert 180 316 0x0 316 (by decide) (fromHom ⟨316,136,9,24,2,1,2,1,1⟩ (by decide +kernel)) p0
  have p2 : Certified 180 316 0x3 :=
    @Certified.insert 180 316 0x1 317 (by decide) (fromHom ⟨317,137,7,36,2,2,0,2,2⟩ (by decide +kernel)) p1
  have p3 : Certified 180 316 0x7 :=
    @Certified.insert 180 316 0x3 318 (by decide) (fromHom ⟨318,138,4,21,1,1,2,2,2⟩ (by decide +kernel)) p2
  have p4 : Certified 180 316 0xf :=
    @Certified.insert 180 316 0x7 319 (by decide) (fromMarked ⟨319,139,10,28,10,28,false,false⟩ (by decide +kernel)) p3
  exact p4

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed195 : Certified 195 339 0x7000003003fff := by
  have p0 : Certified 195 339 0 := .nil
  have p1 : Certified 195 339 0x1 :=
    @Certified.insert 195 339 0x0 339 (by decide) (fromMarked ⟨339,144,7,42,2,42,false,false⟩ (by decide +kernel)) p0
  have p2 : Certified 195 339 0x3 :=
    @Certified.insert 195 339 0x1 340 (by decide) (fromMarked ⟨340,145,3,84,3,84,false,false⟩ (by decide +kernel)) p1
  have p3 : Certified 195 339 0x7 :=
    @Certified.insert 195 339 0x3 341 (by decide) (fromMarked ⟨341,146,3,85,0,85,false,false⟩ (by decide +kernel)) p2
  have p4 : Certified 195 339 0xf :=
    @Certified.insert 195 339 0x7 342 (by decide) (fromMarked ⟨342,147,3,85,1,85,true,false⟩ (by decide +kernel)) p3
  have p5 : Certified 195 339 0x1f :=
    @Certified.insert 195 339 0xf 343 (by decide) (fromMarked ⟨343,148,4,85,1,1,true,true⟩ (by decide +kernel)) p4
  have p6 : Certified 195 339 0x3f :=
    @Certified.insert 195 339 0x1f 344 (by decide) (fromMarked ⟨344,149,3,85,3,85,false,false⟩ (by decide +kernel)) p5
  have p7 : Certified 195 339 0x7f :=
    @Certified.insert 195 339 0x3f 345 (by decide) (fromMarked ⟨345,150,3,86,0,86,false,false⟩ (by decide +kernel)) p6
  have p8 : Certified 195 339 0xff :=
    @Certified.insert 195 339 0x7f 346 (by decide) (fromMarked ⟨346,151,3,86,1,86,true,false⟩ (by decide +kernel)) p7
  have p9 : Certified 195 339 0x1ff :=
    @Certified.insert 195 339 0xff 347 (by decide) (fromMarked ⟨347,152,4,86,1,1,true,true⟩ (by decide +kernel)) p8
  have p10 : Certified 195 339 0x3ff :=
    @Certified.insert 195 339 0x1ff 348 (by decide) (fromHom ⟨348,153,14,16,1,1,2,1,2⟩ (by decide +kernel)) p9
  have p11 : Certified 195 339 0x7ff :=
    @Certified.insert 195 339 0x3ff 349 (by decide) (fromHom ⟨349,154,8,43,1,1,1,1,2⟩ (by decide +kernel)) p10
  have p12 : Certified 195 339 0xfff :=
    @Certified.insert 195 339 0x7ff 350 (by decide) (fromMarked ⟨350,155,13,24,13,24,false,false⟩ (by decide +kernel)) p11
  have p13 : Certified 195 339 0x1fff :=
    @Certified.insert 195 339 0xfff 351 (by decide) (fromMarked ⟨351,156,13,25,0,25,false,false⟩ (by decide +kernel)) p12
  have p14 : Certified 195 339 0x3fff :=
    @Certified.insert 195 339 0x1fff 352 (by decide) (fromMarked ⟨352,157,3,87,3,87,false,false⟩ (by decide +kernel)) p13
  have p15 : Certified 195 339 0x1003fff :=
    @Certified.insert 195 339 0x3fff 363 (by decide) (fromMarked ⟨363,168,18,19,1,19,false,false⟩ (by decide +kernel)) p14
  have p16 : Certified 195 339 0x3003fff :=
    @Certified.insert 195 339 0x1003fff 364 (by decide) (fromMarked ⟨364,169,3,90,3,90,false,false⟩ (by decide +kernel)) p15
  have p17 : Certified 195 339 0x1000003003fff :=
    @Certified.insert 195 339 0x3003fff 387 (by decide) (fromHom ⟨387,192,6,22,0,1,2,2,2⟩ (by decide +kernel)) p16
  have p18 : Certified 195 339 0x3000003003fff :=
    @Certified.insert 195 339 0x1000003003fff 388 (by decide) (fromMarked ⟨388,193,3,96,3,96,false,false⟩ (by decide +kernel)) p17
  have p19 : Certified 195 339 0x7000003003fff :=
    @Certified.insert 195 339 0x3000003003fff 389 (by decide) (fromMarked ⟨389,194,3,97,0,97,false,false⟩ (by decide +kernel)) p18
  exact p19

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed210 : Certified 210 350 0x3c03c00fffffff := by
  have p0 : Certified 210 350 0 := .nil
  have p1 : Certified 210 350 0x1 :=
    @Certified.insert 210 350 0x0 350 (by decide) (fromHom ⟨350,140,2,24,0,1,2,2,2⟩ (by decide +kernel)) p0
  have p2 : Certified 210 350 0x3 :=
    @Certified.insert 210 350 0x1 351 (by decide) (fromMarked ⟨351,141,7,43,6,43,false,false⟩ (by decide +kernel)) p1
  have p3 : Certified 210 350 0x7 :=
    @Certified.insert 210 350 0x3 352 (by decide) (fromMarked ⟨352,142,7,44,0,43,false,false⟩ (by decide +kernel)) p2
  have p4 : Certified 210 350 0xf :=
    @Certified.insert 210 350 0x7 353 (by decide) (fromMarked ⟨353,143,7,44,0,44,false,false⟩ (by decide +kernel)) p3
  have p5 : Certified 210 350 0x1f :=
    @Certified.insert 210 350 0xf 354 (by decide) (fromMarked ⟨354,144,7,44,1,44,false,false⟩ (by decide +kernel)) p4
  have p6 : Certified 210 350 0x3f :=
    @Certified.insert 210 350 0x1f 355 (by decide) (fromMarked ⟨355,145,8,44,1,1,false,true⟩ (by decide +kernel)) p5
  have p7 : Certified 210 350 0x7f :=
    @Certified.insert 210 350 0x3f 356 (by decide) (fromHom ⟨356,146,3,24,2,2,2,1,2⟩ (by decide +kernel)) p6
  have p8 : Certified 210 350 0xff :=
    @Certified.insert 210 350 0x7f 357 (by decide) (fromHom ⟨357,147,4,23,2,2,2,1,2⟩ (by decide +kernel)) p7
  have p9 : Certified 210 350 0x1ff :=
    @Certified.insert 210 350 0xff 358 (by decide) (fromHom ⟨358,148,5,22,2,2,2,1,2⟩ (by decide +kernel)) p8
  have p10 : Certified 210 350 0x3ff :=
    @Certified.insert 210 350 0x1ff 359 (by decide) (fromHom ⟨359,149,6,21,2,2,2,1,2⟩ (by decide +kernel)) p9
  have p11 : Certified 210 350 0x7ff :=
    @Certified.insert 210 350 0x3ff 360 (by decide) (fromHom ⟨360,150,7,20,2,2,2,1,2⟩ (by decide +kernel)) p10
  have p12 : Certified 210 350 0xfff :=
    @Certified.insert 210 350 0x7ff 361 (by decide) (fromMarked ⟨361,151,18,18,18,18,false,false⟩ (by decide +kernel)) p11
  have p13 : Certified 210 350 0x1fff :=
    @Certified.insert 210 350 0xfff 362 (by decide) (fromMarked ⟨362,152,18,19,0,19,false,false⟩ (by decide +kernel)) p12
  have p14 : Certified 210 350 0x3fff :=
    @Certified.insert 210 350 0x1fff 363 (by decide) (fromMarked ⟨363,153,18,19,1,19,true,false⟩ (by decide +kernel)) p13
  have p15 : Certified 210 350 0x7fff :=
    @Certified.insert 210 350 0x3fff 364 (by decide) (fromMarked ⟨364,154,19,19,1,1,true,true⟩ (by decide +kernel)) p14
  have p16 : Certified 210 350 0xffff :=
    @Certified.insert 210 350 0x7fff 365 (by decide) (fromHom ⟨365,155,5,22,0,1,2,2,2⟩ (by decide +kernel)) p15
  have p17 : Certified 210 350 0x1ffff :=
    @Certified.insert 210 350 0xffff 366 (by decide) (fromHom ⟨366,156,5,22,1,1,2,2,2⟩ (by decide +kernel)) p16
  have p18 : Certified 210 350 0x3ffff :=
    @Certified.insert 210 350 0x1ffff 367 (by decide) (fromMarked ⟨367,157,7,45,6,45,false,false⟩ (by decide +kernel)) p17
  have p19 : Certified 210 350 0x7ffff :=
    @Certified.insert 210 350 0x3ffff 368 (by decide) (fromMarked ⟨368,158,7,46,0,45,false,false⟩ (by decide +kernel)) p18
  have p20 : Certified 210 350 0xfffff :=
    @Certified.insert 210 350 0x7ffff 369 (by decide) (fromMarked ⟨369,159,7,46,0,46,false,false⟩ (by decide +kernel)) p19
  have p21 : Certified 210 350 0x1fffff :=
    @Certified.insert 210 350 0xfffff 370 (by decide) (fromMarked ⟨370,160,7,46,1,46,false,false⟩ (by decide +kernel)) p20
  have p22 : Certified 210 350 0x3fffff :=
    @Certified.insert 210 350 0x1fffff 371 (by decide) (fromMarked ⟨371,161,8,46,1,1,false,true⟩ (by decide +kernel)) p21
  have p23 : Certified 210 350 0x7fffff :=
    @Certified.insert 210 350 0x3fffff 372 (by decide) (fromMarked ⟨372,162,9,41,1,1,true,true⟩ (by decide +kernel)) p22
  have p24 : Certified 210 350 0xffffff :=
    @Certified.insert 210 350 0x7fffff 373 (by decide) (fromMarked ⟨373,163,10,33,9,33,false,false⟩ (by decide +kernel)) p23
  have p25 : Certified 210 350 0x1ffffff :=
    @Certified.insert 210 350 0xffffff 374 (by decide) (fromMarked ⟨374,164,10,34,0,33,false,false⟩ (by decide +kernel)) p24
  have p26 : Certified 210 350 0x3ffffff :=
    @Certified.insert 210 350 0x1ffffff 375 (by decide) (fromMarked ⟨375,165,10,34,0,34,false,false⟩ (by decide +kernel)) p25
  have p27 : Certified 210 350 0x7ffffff :=
    @Certified.insert 210 350 0x3ffffff 376 (by decide) (fromMarked ⟨376,166,7,46,7,46,false,false⟩ (by decide +kernel)) p26
  have p28 : Certified 210 350 0xfffffff :=
    @Certified.insert 210 350 0x7ffffff 377 (by decide) (fromMarked ⟨377,167,7,47,0,47,false,false⟩ (by decide +kernel)) p27
  have p29 : Certified 210 350 0x400fffffff :=
    @Certified.insert 210 350 0xfffffff 388 (by decide) (fromMarked ⟨388,178,8,43,0,43,false,false⟩ (by decide +kernel)) p28
  have p30 : Certified 210 350 0xc00fffffff :=
    @Certified.insert 210 350 0x400fffffff 389 (by decide) (fromMarked ⟨389,179,8,43,1,43,false,false⟩ (by decide +kernel)) p29
  have p31 : Certified 210 350 0x1c00fffffff :=
    @Certified.insert 210 350 0xc00fffffff 390 (by decide) (fromMarked ⟨390,180,8,43,2,43,false,false⟩ (by decide +kernel)) p30
  have p32 : Certified 210 350 0x3c00fffffff :=
    @Certified.insert 210 350 0x1c00fffffff 391 (by decide) (fromMarked ⟨391,181,9,43,1,2,true,false⟩ (by decide +kernel)) p31
  have p33 : Certified 210 350 0x403c00fffffff :=
    @Certified.insert 210 350 0x3c00fffffff 400 (by decide) (fromHom ⟨400,190,5,24,1,1,2,1,2⟩ (by decide +kernel)) p32
  have p34 : Certified 210 350 0xc03c00fffffff :=
    @Certified.insert 210 350 0x403c00fffffff 401 (by decide) (fromHom ⟨401,191,6,28,2,2,2,1,0⟩ (by decide +kernel)) p33
  have p35 : Certified 210 350 0x1c03c00fffffff :=
    @Certified.insert 210 350 0xc03c00fffffff 402 (by decide) (fromHom ⟨402,192,3,25,0,1,2,2,2⟩ (by decide +kernel)) p34
  have p36 : Certified 210 350 0x3c03c00fffffff :=
    @Certified.insert 210 350 0x1c03c00fffffff 403 (by decide) (fromMarked ⟨403,193,12,30,12,30,false,false⟩ (by decide +kernel)) p35
  exact p36

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed225 : Certified 225 387 0xf0000000003f := by
  have p0 : Certified 225 387 0 := .nil
  have p1 : Certified 225 387 0x1 :=
    @Certified.insert 225 387 0x0 387 (by decide) (fromMarked ⟨387,162,8,48,1,1,true,true⟩ (by decide +kernel)) p0
  have p2 : Certified 225 387 0x3 :=
    @Certified.insert 225 387 0x1 388 (by decide) (fromMarked ⟨388,163,3,96,3,96,false,false⟩ (by decide +kernel)) p1
  have p3 : Certified 225 387 0x7 :=
    @Certified.insert 225 387 0x3 389 (by decide) (fromMarked ⟨389,164,3,97,0,97,false,false⟩ (by decide +kernel)) p2
  have p4 : Certified 225 387 0xf :=
    @Certified.insert 225 387 0x7 390 (by decide) (fromMarked ⟨390,165,3,97,1,97,true,false⟩ (by decide +kernel)) p3
  have p5 : Certified 225 387 0x1f :=
    @Certified.insert 225 387 0xf 391 (by decide) (fromMarked ⟨391,166,4,97,1,1,true,true⟩ (by decide +kernel)) p4
  have p6 : Certified 225 387 0x3f :=
    @Certified.insert 225 387 0x1f 392 (by decide) (fromMarked ⟨392,167,3,97,3,97,false,false⟩ (by decide +kernel)) p5
  have p7 : Certified 225 387 0x10000000003f :=
    @Certified.insert 225 387 0x3f 431 (by decide) (fromMarked ⟨431,206,4,107,1,1,true,true⟩ (by decide +kernel)) p6
  have p8 : Certified 225 387 0x30000000003f :=
    @Certified.insert 225 387 0x10000000003f 432 (by decide) (fromMarked ⟨432,207,7,54,0,53,false,false⟩ (by decide +kernel)) p7
  have p9 : Certified 225 387 0x70000000003f :=
    @Certified.insert 225 387 0x30000000003f 433 (by decide) (fromMarked ⟨433,208,7,54,0,54,false,false⟩ (by decide +kernel)) p8
  have p10 : Certified 225 387 0xf0000000003f :=
    @Certified.insert 225 387 0x70000000003f 434 (by decide) (fromMarked ⟨434,209,6,61,6,61,false,false⟩ (by decide +kernel)) p9
  exact p10

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed240 : Certified 240 400 0x3c000f0000000000ff := by
  have p0 : Certified 240 400 0 := .nil
  have p1 : Certified 240 400 0x1 :=
    @Certified.insert 240 400 0x0 400 (by decide) (fromMarked ⟨400,160,18,21,0,21,false,false⟩ (by decide +kernel)) p0
  have p2 : Certified 240 400 0x3 :=
    @Certified.insert 240 400 0x1 401 (by decide) (fromMarked ⟨401,161,18,21,1,21,true,false⟩ (by decide +kernel)) p1
  have p3 : Certified 240 400 0x7 :=
    @Certified.insert 240 400 0x3 402 (by decide) (fromMarked ⟨402,162,19,21,1,1,true,true⟩ (by decide +kernel)) p2
  have p4 : Certified 240 400 0xf :=
    @Certified.insert 240 400 0x7 403 (by decide) (fromMarked ⟨403,163,12,30,12,30,false,false⟩ (by decide +kernel)) p3
  have p5 : Certified 240 400 0x1f :=
    @Certified.insert 240 400 0xf 404 (by decide) (fromMarked ⟨404,164,12,31,0,31,false,false⟩ (by decide +kernel)) p4
  have p6 : Certified 240 400 0x3f :=
    @Certified.insert 240 400 0x1f 405 (by decide) (fromMarked ⟨405,165,12,31,1,31,false,false⟩ (by decide +kernel)) p5
  have p7 : Certified 240 400 0x7f :=
    @Certified.insert 240 400 0x3f 406 (by decide) (fromMarked ⟨406,166,6,57,6,57,false,false⟩ (by decide +kernel)) p6
  have p8 : Certified 240 400 0xff :=
    @Certified.insert 240 400 0x7f 407 (by decide) (fromMarked ⟨407,167,6,58,0,58,false,false⟩ (by decide +kernel)) p7
  have p9 : Certified 240 400 0x10000000000ff :=
    @Certified.insert 240 400 0xff 448 (by decide) (fromHom ⟨448,208,11,19,2,2,2,1,2⟩ (by decide +kernel)) p8
  have p10 : Certified 240 400 0x30000000000ff :=
    @Certified.insert 240 400 0x10000000000ff 449 (by decide) (fromHom ⟨449,209,12,18,2,2,2,1,2⟩ (by decide +kernel)) p9
  have p11 : Certified 240 400 0x70000000000ff :=
    @Certified.insert 240 400 0x30000000000ff 450 (by decide) (fromHom ⟨450,210,13,17,2,2,2,1,2⟩ (by decide +kernel)) p10
  have p12 : Certified 240 400 0xf0000000000ff :=
    @Certified.insert 240 400 0x70000000000ff 451 (by decide) (fromMarked ⟨451,211,10,40,10,40,false,false⟩ (by decide +kernel)) p11
  have p13 : Certified 240 400 0x4000f0000000000ff :=
    @Certified.insert 240 400 0xf0000000000ff 466 (by decide) (fromHom ⟨466,226,0,30,0,0,2,2,0⟩ (by decide +kernel)) p12
  have p14 : Certified 240 400 0xc000f0000000000ff :=
    @Certified.insert 240 400 0x4000f0000000000ff 467 (by decide) (fromHom ⟨467,227,0,31,0,0,2,1,0⟩ (by decide +kernel)) p13
  have p15 : Certified 240 400 0x1c000f0000000000ff :=
    @Certified.insert 240 400 0xc000f0000000000ff 468 (by decide) (fromHom ⟨468,228,1,30,0,1,2,1,2⟩ (by decide +kernel)) p14
  have p16 : Certified 240 400 0x3c000f0000000000ff :=
    @Certified.insert 240 400 0x1c000f0000000000ff 469 (by decide) (fromMarked ⟨469,229,6,66,6,66,false,false⟩ (by decide +kernel)) p15
  exact p16

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed255 : Certified 255 427 0x3f000000000ff := by
  have p0 : Certified 255 427 0 := .nil
  have p1 : Certified 255 427 0x1 :=
    @Certified.insert 255 427 0x0 427 (by decide) (fromMarked ⟨427,172,4,106,1,1,true,true⟩ (by decide +kernel)) p0
  have p2 : Certified 255 427 0x3 :=
    @Certified.insert 255 427 0x1 428 (by decide) (fromMarked ⟨428,173,3,106,3,106,false,false⟩ (by decide +kernel)) p1
  have p3 : Certified 255 427 0x7 :=
    @Certified.insert 255 427 0x3 429 (by decide) (fromMarked ⟨429,174,3,107,0,107,false,false⟩ (by decide +kernel)) p2
  have p4 : Certified 255 427 0xf :=
    @Certified.insert 255 427 0x7 430 (by decide) (fromMarked ⟨430,175,3,107,1,107,true,false⟩ (by decide +kernel)) p3
  have p5 : Certified 255 427 0x1f :=
    @Certified.insert 255 427 0xf 431 (by decide) (fromMarked ⟨431,176,4,107,1,1,true,true⟩ (by decide +kernel)) p4
  have p6 : Certified 255 427 0x3f :=
    @Certified.insert 255 427 0x1f 432 (by decide) (fromMarked ⟨432,177,7,53,7,53,false,false⟩ (by decide +kernel)) p5
  have p7 : Certified 255 427 0x7f :=
    @Certified.insert 255 427 0x3f 433 (by decide) (fromMarked ⟨433,178,6,61,5,61,false,false⟩ (by decide +kernel)) p6
  have p8 : Certified 255 427 0xff :=
    @Certified.insert 255 427 0x7f 434 (by decide) (fromMarked ⟨434,179,6,62,0,61,false,false⟩ (by decide +kernel)) p7
  have p9 : Certified 255 427 0x1000000000ff :=
    @Certified.insert 255 427 0xff 471 (by decide) (fromMarked ⟨471,216,6,67,1,67,true,false⟩ (by decide +kernel)) p8
  have p10 : Certified 255 427 0x3000000000ff :=
    @Certified.insert 255 427 0x1000000000ff 472 (by decide) (fromMarked ⟨472,217,3,117,3,117,false,false⟩ (by decide +kernel)) p9
  have p11 : Certified 255 427 0x7000000000ff :=
    @Certified.insert 255 427 0x3000000000ff 473 (by decide) (fromMarked ⟨473,218,3,118,0,118,false,false⟩ (by decide +kernel)) p10
  have p12 : Certified 255 427 0xf000000000ff :=
    @Certified.insert 255 427 0x7000000000ff 474 (by decide) (fromMarked ⟨474,219,3,118,1,118,true,false⟩ (by decide +kernel)) p11
  have p13 : Certified 255 427 0x1f000000000ff :=
    @Certified.insert 255 427 0xf000000000ff 475 (by decide) (fromMarked ⟨475,220,4,118,1,1,true,true⟩ (by decide +kernel)) p12
  have p14 : Certified 255 427 0x3f000000000ff :=
    @Certified.insert 255 427 0x1f000000000ff 476 (by decide) (fromMarked ⟨476,221,3,118,3,118,false,false⟩ (by decide +kernel)) p13
  exact p14

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed270 : Certified 270 450 0xf0003 := by
  have p0 : Certified 270 450 0 := .nil
  have p1 : Certified 270 450 0x1 :=
    @Certified.insert 270 450 0x0 450 (by decide) (fromMarked ⟨450,180,6,64,1,64,false,false⟩ (by decide +kernel)) p0
  have p2 : Certified 270 450 0x3 :=
    @Certified.insert 270 450 0x1 451 (by decide) (fromMarked ⟨451,181,7,64,1,1,false,true⟩ (by decide +kernel)) p1
  have p3 : Certified 270 450 0x10003 :=
    @Certified.insert 270 450 0x3 466 (by decide) (fromMarked ⟨466,196,7,58,1,58,true,false⟩ (by decide +kernel)) p2
  have p4 : Certified 270 450 0x30003 :=
    @Certified.insert 270 450 0x10003 467 (by decide) (fromMarked ⟨467,197,8,58,1,1,true,true⟩ (by decide +kernel)) p3
  have p5 : Certified 270 450 0x70003 :=
    @Certified.insert 270 450 0x30003 468 (by decide) (fromHom ⟨468,198,1,30,0,1,2,1,2⟩ (by decide +kernel)) p4
  have p6 : Certified 270 450 0xf0003 :=
    @Certified.insert 270 450 0x70003 469 (by decide) (fromMarked ⟨469,199,6,66,6,66,false,false⟩ (by decide +kernel)) p5
  exact p6

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed285 : Certified 285 475 0x7ff0000000000000f0000003 := by
  have p0 : Certified 285 475 0 := .nil
  have p1 : Certified 285 475 0x1 :=
    @Certified.insert 285 475 0x0 475 (by decide) (fromMarked ⟨475,190,4,118,1,1,true,true⟩ (by decide +kernel)) p0
  have p2 : Certified 285 475 0x3 :=
    @Certified.insert 285 475 0x1 476 (by decide) (fromMarked ⟨476,191,3,118,3,118,false,false⟩ (by decide +kernel)) p1
  have p3 : Certified 285 475 0x10000003 :=
    @Certified.insert 285 475 0x3 503 (by decide) (fromMarked ⟨503,218,4,125,1,1,true,true⟩ (by decide +kernel)) p2
  have p4 : Certified 285 475 0x30000003 :=
    @Certified.insert 285 475 0x10000003 504 (by decide) (fromMarked ⟨504,219,6,72,0,71,false,false⟩ (by decide +kernel)) p3
  have p5 : Certified 285 475 0x70000003 :=
    @Certified.insert 285 475 0x30000003 505 (by decide) (fromMarked ⟨505,220,6,72,0,72,false,false⟩ (by decide +kernel)) p4
  have p6 : Certified 285 475 0xf0000003 :=
    @Certified.insert 285 475 0x70000003 506 (by decide) (fromMarked ⟨506,221,6,72,1,72,true,false⟩ (by decide +kernel)) p5
  have p7 : Certified 285 475 0x10000000000000f0000003 :=
    @Certified.insert 285 475 0xf0000003 559 (by decide) (fromMarked ⟨559,274,4,139,1,1,true,true⟩ (by decide +kernel)) p6
  have p8 : Certified 285 475 0x30000000000000f0000003 :=
    @Certified.insert 285 475 0x10000000000000f0000003 560 (by decide) (fromMarked ⟨560,275,3,139,3,139,false,false⟩ (by decide +kernel)) p7
  have p9 : Certified 285 475 0x70000000000000f0000003 :=
    @Certified.insert 285 475 0x30000000000000f0000003 561 (by decide) (fromMarked ⟨561,276,3,140,0,140,false,false⟩ (by decide +kernel)) p8
  have p10 : Certified 285 475 0xf0000000000000f0000003 :=
    @Certified.insert 285 475 0x70000000000000f0000003 562 (by decide) (fromMarked ⟨562,277,3,140,1,140,true,false⟩ (by decide +kernel)) p9
  have p11 : Certified 285 475 0x1f0000000000000f0000003 :=
    @Certified.insert 285 475 0xf0000000000000f0000003 563 (by decide) (fromMarked ⟨563,278,4,140,1,1,true,true⟩ (by decide +kernel)) p10
  have p12 : Certified 285 475 0x3f0000000000000f0000003 :=
    @Certified.insert 285 475 0x1f0000000000000f0000003 564 (by decide) (fromHom ⟨564,279,14,22,1,1,2,2,2⟩ (by decide +kernel)) p11
  have p13 : Certified 285 475 0x7f0000000000000f0000003 :=
    @Certified.insert 285 475 0x3f0000000000000f0000003 565 (by decide) (fromHom ⟨565,280,15,22,1,1,2,1,2⟩ (by decide +kernel)) p12
  have p14 : Certified 285 475 0xff0000000000000f0000003 :=
    @Certified.insert 285 475 0x7f0000000000000f0000003 566 (by decide) (fromMarked ⟨566,281,20,26,19,26,false,false⟩ (by decide +kernel)) p13
  have p15 : Certified 285 475 0x1ff0000000000000f0000003 :=
    @Certified.insert 285 475 0xff0000000000000f0000003 567 (by decide) (fromMarked ⟨567,282,20,27,0,26,false,false⟩ (by decide +kernel)) p14
  have p16 : Certified 285 475 0x3ff0000000000000f0000003 :=
    @Certified.insert 285 475 0x1ff0000000000000f0000003 568 (by decide) (fromMarked ⟨568,283,3,141,3,141,false,false⟩ (by decide +kernel)) p15
  have p17 : Certified 285 475 0x7ff0000000000000f0000003 :=
    @Certified.insert 285 475 0x3ff0000000000000f0000003 569 (by decide) (fromMarked ⟨569,284,3,142,0,142,false,false⟩ (by decide +kernel)) p16
  exact p17

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed300 : Certified 300 580 0x3 := by
  have p0 : Certified 300 580 0 := .nil
  have p1 : Certified 300 580 0x1 :=
    @Certified.insert 300 580 0x0 580 (by decide) (fromMarked ⟨580,280,16,34,1,34,true,false⟩ (by decide +kernel)) p0
  have p2 : Certified 300 580 0x3 :=
    @Certified.insert 300 580 0x1 581 (by decide) (fromMarked ⟨581,281,6,82,6,82,false,false⟩ (by decide +kernel)) p1
  exact p2

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed315 : Certified 315 525 0x1ffc000000c0000ffffffffffff := by
  have p0 : Certified 315 525 0 := .nil
  have p1 : Certified 315 525 0x1 :=
    @Certified.insert 315 525 0x0 525 (by decide) (fromMarked ⟨525,210,3,131,0,131,false,false⟩ (by decide +kernel)) p0
  have p2 : Certified 315 525 0x3 :=
    @Certified.insert 315 525 0x1 526 (by decide) (fromMarked ⟨526,211,3,131,1,131,true,false⟩ (by decide +kernel)) p1
  have p3 : Certified 315 525 0x7 :=
    @Certified.insert 315 525 0x3 527 (by decide) (fromMarked ⟨527,212,4,131,1,1,true,true⟩ (by decide +kernel)) p2
  have p4 : Certified 315 525 0xf :=
    @Certified.insert 315 525 0x7 528 (by decide) (fromMarked ⟨528,213,7,65,7,65,false,false⟩ (by decide +kernel)) p3
  have p5 : Certified 315 525 0x1f :=
    @Certified.insert 315 525 0xf 529 (by decide) (fromMarked ⟨529,214,7,66,0,66,false,false⟩ (by decide +kernel)) p4
  have p6 : Certified 315 525 0x3f :=
    @Certified.insert 315 525 0x1f 530 (by decide) (fromMarked ⟨530,215,7,66,1,66,false,false⟩ (by decide +kernel)) p5
  have p7 : Certified 315 525 0x7f :=
    @Certified.insert 315 525 0x3f 531 (by decide) (fromMarked ⟨531,216,8,66,1,1,false,true⟩ (by decide +kernel)) p6
  have p8 : Certified 315 525 0xff :=
    @Certified.insert 315 525 0x7f 532 (by decide) (fromMarked ⟨532,217,3,132,3,132,false,false⟩ (by decide +kernel)) p7
  have p9 : Certified 315 525 0x1ff :=
    @Certified.insert 315 525 0xff 533 (by decide) (fromMarked ⟨533,218,3,133,0,133,false,false⟩ (by decide +kernel)) p8
  have p10 : Certified 315 525 0x3ff :=
    @Certified.insert 315 525 0x1ff 534 (by decide) (fromMarked ⟨534,219,3,133,1,133,true,false⟩ (by decide +kernel)) p9
  have p11 : Certified 315 525 0x7ff :=
    @Certified.insert 315 525 0x3ff 535 (by decide) (fromMarked ⟨535,220,4,133,1,1,true,true⟩ (by decide +kernel)) p10
  have p12 : Certified 315 525 0xfff :=
    @Certified.insert 315 525 0x7ff 536 (by decide) (fromMarked ⟨536,221,3,133,3,133,false,false⟩ (by decide +kernel)) p11
  have p13 : Certified 315 525 0x1fff :=
    @Certified.insert 315 525 0xfff 537 (by decide) (fromMarked ⟨537,222,3,134,0,134,false,false⟩ (by decide +kernel)) p12
  have p14 : Certified 315 525 0x3fff :=
    @Certified.insert 315 525 0x1fff 538 (by decide) (fromMarked ⟨538,223,3,134,1,134,true,false⟩ (by decide +kernel)) p13
  have p15 : Certified 315 525 0x7fff :=
    @Certified.insert 315 525 0x3fff 539 (by decide) (fromMarked ⟨539,224,4,134,1,1,true,true⟩ (by decide +kernel)) p14
  have p16 : Certified 315 525 0xffff :=
    @Certified.insert 315 525 0x7fff 540 (by decide) (fromHom ⟨540,225,10,23,2,2,2,1,2⟩ (by decide +kernel)) p15
  have p17 : Certified 315 525 0x1ffff :=
    @Certified.insert 315 525 0xffff 541 (by decide) (fromHom ⟨541,226,11,22,2,2,2,1,2⟩ (by decide +kernel)) p16
  have p18 : Certified 315 525 0x3ffff :=
    @Certified.insert 315 525 0x1ffff 542 (by decide) (fromHom ⟨542,227,12,21,2,2,2,1,2⟩ (by decide +kernel)) p17
  have p19 : Certified 315 525 0x7ffff :=
    @Certified.insert 315 525 0x3ffff 543 (by decide) (fromHom ⟨543,228,13,20,2,2,2,1,2⟩ (by decide +kernel)) p18
  have p20 : Certified 315 525 0xfffff :=
    @Certified.insert 315 525 0x7ffff 544 (by decide) (fromMarked ⟨544,229,3,135,3,135,false,false⟩ (by decide +kernel)) p19
  have p21 : Certified 315 525 0x1fffff :=
    @Certified.insert 315 525 0xfffff 545 (by decide) (fromMarked ⟨545,230,3,136,0,136,false,false⟩ (by decide +kernel)) p20
  have p22 : Certified 315 525 0x3fffff :=
    @Certified.insert 315 525 0x1fffff 546 (by decide) (fromMarked ⟨546,231,3,136,1,136,true,false⟩ (by decide +kernel)) p21
  have p23 : Certified 315 525 0x7fffff :=
    @Certified.insert 315 525 0x3fffff 547 (by decide) (fromMarked ⟨547,232,4,136,1,1,true,true⟩ (by decide +kernel)) p22
  have p24 : Certified 315 525 0xffffff :=
    @Certified.insert 315 525 0x7fffff 548 (by decide) (fromMarked ⟨548,233,3,136,3,136,false,false⟩ (by decide +kernel)) p23
  have p25 : Certified 315 525 0x1ffffff :=
    @Certified.insert 315 525 0xffffff 549 (by decide) (fromMarked ⟨549,234,3,137,0,137,false,false⟩ (by decide +kernel)) p24
  have p26 : Certified 315 525 0x3ffffff :=
    @Certified.insert 315 525 0x1ffffff 550 (by decide) (fromMarked ⟨550,235,3,137,1,137,true,false⟩ (by decide +kernel)) p25
  have p27 : Certified 315 525 0x7ffffff :=
    @Certified.insert 315 525 0x3ffffff 551 (by decide) (fromMarked ⟨551,236,4,137,1,1,true,true⟩ (by decide +kernel)) p26
  have p28 : Certified 315 525 0xfffffff :=
    @Certified.insert 315 525 0x7ffffff 552 (by decide) (fromMarked ⟨552,237,7,68,7,68,false,false⟩ (by decide +kernel)) p27
  have p29 : Certified 315 525 0x1fffffff :=
    @Certified.insert 315 525 0xfffffff 553 (by decide) (fromMarked ⟨553,238,7,69,0,69,false,false⟩ (by decide +kernel)) p28
  have p30 : Certified 315 525 0x3fffffff :=
    @Certified.insert 315 525 0x1fffffff 554 (by decide) (fromMarked ⟨554,239,7,69,1,69,true,false⟩ (by decide +kernel)) p29
  have p31 : Certified 315 525 0x7fffffff :=
    @Certified.insert 315 525 0x3fffffff 555 (by decide) (fromMarked ⟨555,240,8,69,1,1,true,true⟩ (by decide +kernel)) p30
  have p32 : Certified 315 525 0xffffffff :=
    @Certified.insert 315 525 0x7fffffff 556 (by decide) (fromMarked ⟨556,241,3,138,3,138,false,false⟩ (by decide +kernel)) p31
  have p33 : Certified 315 525 0x1ffffffff :=
    @Certified.insert 315 525 0xffffffff 557 (by decide) (fromMarked ⟨557,242,3,139,0,139,false,false⟩ (by decide +kernel)) p32
  have p34 : Certified 315 525 0x3ffffffff :=
    @Certified.insert 315 525 0x1ffffffff 558 (by decide) (fromMarked ⟨558,243,3,139,1,139,true,false⟩ (by decide +kernel)) p33
  have p35 : Certified 315 525 0x7ffffffff :=
    @Certified.insert 315 525 0x3ffffffff 559 (by decide) (fromMarked ⟨559,244,4,139,1,1,true,true⟩ (by decide +kernel)) p34
  have p36 : Certified 315 525 0xfffffffff :=
    @Certified.insert 315 525 0x7ffffffff 560 (by decide) (fromMarked ⟨560,245,3,139,3,139,false,false⟩ (by decide +kernel)) p35
  have p37 : Certified 315 525 0x1fffffffff :=
    @Certified.insert 315 525 0xfffffffff 561 (by decide) (fromMarked ⟨561,246,3,140,0,140,false,false⟩ (by decide +kernel)) p36
  have p38 : Certified 315 525 0x3fffffffff :=
    @Certified.insert 315 525 0x1fffffffff 562 (by decide) (fromMarked ⟨562,247,3,140,1,140,true,false⟩ (by decide +kernel)) p37
  have p39 : Certified 315 525 0x7fffffffff :=
    @Certified.insert 315 525 0x3fffffffff 563 (by decide) (fromMarked ⟨563,248,4,140,1,1,true,true⟩ (by decide +kernel)) p38
  have p40 : Certified 315 525 0xffffffffff :=
    @Certified.insert 315 525 0x7fffffffff 564 (by decide) (fromMarked ⟨564,249,11,46,11,46,false,false⟩ (by decide +kernel)) p39
  have p41 : Certified 315 525 0x1ffffffffff :=
    @Certified.insert 315 525 0xffffffffff 565 (by decide) (fromMarked ⟨565,250,11,47,0,47,false,false⟩ (by decide +kernel)) p40
  have p42 : Certified 315 525 0x3ffffffffff :=
    @Certified.insert 315 525 0x1ffffffffff 566 (by decide) (fromMarked ⟨566,251,11,47,1,47,true,false⟩ (by decide +kernel)) p41
  have p43 : Certified 315 525 0x7ffffffffff :=
    @Certified.insert 315 525 0x3ffffffffff 567 (by decide) (fromMarked ⟨567,252,12,47,1,1,true,true⟩ (by decide +kernel)) p42
  have p44 : Certified 315 525 0xfffffffffff :=
    @Certified.insert 315 525 0x7ffffffffff 568 (by decide) (fromMarked ⟨568,253,3,141,3,141,false,false⟩ (by decide +kernel)) p43
  have p45 : Certified 315 525 0x1fffffffffff :=
    @Certified.insert 315 525 0xfffffffffff 569 (by decide) (fromMarked ⟨569,254,3,142,0,142,false,false⟩ (by decide +kernel)) p44
  have p46 : Certified 315 525 0x3fffffffffff :=
    @Certified.insert 315 525 0x1fffffffffff 570 (by decide) (fromMarked ⟨570,255,3,142,1,142,true,false⟩ (by decide +kernel)) p45
  have p47 : Certified 315 525 0x7fffffffffff :=
    @Certified.insert 315 525 0x3fffffffffff 571 (by decide) (fromMarked ⟨571,256,4,142,1,1,true,true⟩ (by decide +kernel)) p46
  have p48 : Certified 315 525 0xffffffffffff :=
    @Certified.insert 315 525 0x7fffffffffff 572 (by decide) (fromMarked ⟨572,257,3,142,3,142,false,false⟩ (by decide +kernel)) p47
  have p49 : Certified 315 525 0x40000ffffffffffff :=
    @Certified.insert 315 525 0xffffffffffff 591 (by decide) (fromMarked ⟨591,276,18,31,1,31,true,false⟩ (by decide +kernel)) p48
  have p50 : Certified 315 525 0xc0000ffffffffffff :=
    @Certified.insert 315 525 0x40000ffffffffffff 592 (by decide) (fromMarked ⟨592,277,3,147,3,147,false,false⟩ (by decide +kernel)) p49
  have p51 : Certified 315 525 0x4000000c0000ffffffffffff :=
    @Certified.insert 315 525 0xc0000ffffffffffff 619 (by decide) (fromMarked ⟨619,304,4,154,1,1,true,true⟩ (by decide +kernel)) p50
  have p52 : Certified 315 525 0xc000000c0000ffffffffffff :=
    @Certified.insert 315 525 0x4000000c0000ffffffffffff 620 (by decide) (fromMarked ⟨620,305,3,154,3,154,false,false⟩ (by decide +kernel)) p51
  have p53 : Certified 315 525 0x1c000000c0000ffffffffffff :=
    @Certified.insert 315 525 0xc000000c0000ffffffffffff 621 (by decide) (fromMarked ⟨621,306,3,155,0,155,false,false⟩ (by decide +kernel)) p52
  have p54 : Certified 315 525 0x3c000000c0000ffffffffffff :=
    @Certified.insert 315 525 0x1c000000c0000ffffffffffff 622 (by decide) (fromMarked ⟨622,307,3,155,1,155,true,false⟩ (by decide +kernel)) p53
  have p55 : Certified 315 525 0x7c000000c0000ffffffffffff :=
    @Certified.insert 315 525 0x3c000000c0000ffffffffffff 623 (by decide) (fromMarked ⟨623,308,4,155,1,1,true,true⟩ (by decide +kernel)) p54
  have p56 : Certified 315 525 0xfc000000c0000ffffffffffff :=
    @Certified.insert 315 525 0x7c000000c0000ffffffffffff 624 (by decide) (fromMarked ⟨624,309,7,77,7,77,false,false⟩ (by decide +kernel)) p55
  have p57 : Certified 315 525 0x1fc000000c0000ffffffffffff :=
    @Certified.insert 315 525 0xfc000000c0000ffffffffffff 625 (by decide) (fromMarked ⟨625,310,7,78,0,78,false,false⟩ (by decide +kernel)) p56
  have p58 : Certified 315 525 0x3fc000000c0000ffffffffffff :=
    @Certified.insert 315 525 0x1fc000000c0000ffffffffffff 626 (by decide) (fromMarked ⟨626,311,7,78,1,78,true,false⟩ (by decide +kernel)) p57
  have p59 : Certified 315 525 0x7fc000000c0000ffffffffffff :=
    @Certified.insert 315 525 0x3fc000000c0000ffffffffffff 627 (by decide) (fromMarked ⟨627,312,8,78,1,1,true,true⟩ (by decide +kernel)) p58
  have p60 : Certified 315 525 0xffc000000c0000ffffffffffff :=
    @Certified.insert 315 525 0x7fc000000c0000ffffffffffff 628 (by decide) (fromMarked ⟨628,313,3,156,3,156,false,false⟩ (by decide +kernel)) p59
  have p61 : Certified 315 525 0x1ffc000000c0000ffffffffffff :=
    @Certified.insert 315 525 0xffc000000c0000ffffffffffff 629 (by decide) (fromMarked ⟨629,314,3,157,0,157,false,false⟩ (by decide +kernel)) p60
  exact p61

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed330 : Certified 330 580 0xc0000003 := by
  have p0 : Certified 330 580 0 := .nil
  have p1 : Certified 330 580 0x1 :=
    @Certified.insert 330 580 0x0 580 (by decide) (fromHom ⟨580,250,18,29,2,2,2,1,1⟩ (by decide +kernel)) p0
  have p2 : Certified 330 580 0x3 :=
    @Certified.insert 330 580 0x1 581 (by decide) (fromMarked ⟨581,251,6,82,6,82,false,false⟩ (by decide +kernel)) p1
  have p3 : Certified 330 580 0x40000003 :=
    @Certified.insert 330 580 0x3 610 (by decide) (fromMarked ⟨610,280,6,87,0,87,false,false⟩ (by decide +kernel)) p2
  have p4 : Certified 330 580 0xc0000003 :=
    @Certified.insert 330 580 0x40000003 611 (by decide) (fromMarked ⟨611,281,6,87,1,87,true,false⟩ (by decide +kernel)) p3
  exact p4

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed360 : Certified 360 610 0x3 := by
  have p0 : Certified 360 610 0 := .nil
  have p1 : Certified 360 610 0x1 :=
    @Certified.insert 360 610 0x0 610 (by decide) (fromMarked ⟨610,250,20,29,0,29,false,false⟩ (by decide +kernel)) p0
  have p2 : Certified 360 610 0x3 :=
    @Certified.insert 360 610 0x1 611 (by decide) (fromMarked ⟨611,251,12,46,12,46,false,false⟩ (by decide +kernel)) p1
  exact p2

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed375 : Certified 375 719 0xf := by
  have p0 : Certified 375 719 0 := .nil
  have p1 : Certified 375 719 0x1 :=
    @Certified.insert 375 719 0x0 719 (by decide) (fromMarked ⟨719,344,4,179,1,1,true,true⟩ (by decide +kernel)) p0
  have p2 : Certified 375 719 0x3 :=
    @Certified.insert 375 719 0x1 720 (by decide) (fromMarked ⟨720,345,11,59,11,59,false,false⟩ (by decide +kernel)) p1
  have p3 : Certified 375 719 0x7 :=
    @Certified.insert 375 719 0x3 721 (by decide) (fromMarked ⟨721,346,6,102,6,102,false,false⟩ (by decide +kernel)) p2
  have p4 : Certified 375 719 0xf :=
    @Certified.insert 375 719 0x7 722 (by decide) (fromMarked ⟨722,347,6,103,0,103,false,false⟩ (by decide +kernel)) p3
  exact p4

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed405 : Certified 405 779 0x3f := by
  have p0 : Certified 405 779 0 := .nil
  have p1 : Certified 405 779 0x1 :=
    @Certified.insert 405 779 0x0 779 (by decide) (fromMarked ⟨779,374,4,194,1,1,true,true⟩ (by decide +kernel)) p0
  have p2 : Certified 405 779 0x3 :=
    @Certified.insert 405 779 0x1 780 (by decide) (fromMarked ⟨780,375,11,64,11,64,false,false⟩ (by decide +kernel)) p1
  have p3 : Certified 405 779 0x7 :=
    @Certified.insert 405 779 0x3 781 (by decide) (fromMarked ⟨781,376,11,65,0,65,false,false⟩ (by decide +kernel)) p2
  have p4 : Certified 405 779 0xf :=
    @Certified.insert 405 779 0x7 782 (by decide) (fromMarked ⟨782,377,11,65,1,65,true,false⟩ (by decide +kernel)) p3
  have p5 : Certified 405 779 0x1f :=
    @Certified.insert 405 779 0xf 783 (by decide) (fromMarked ⟨783,378,12,65,1,1,true,true⟩ (by decide +kernel)) p4
  have p6 : Certified 405 779 0x3f :=
    @Certified.insert 405 779 0x1f 784 (by decide) (fromMarked ⟨784,379,3,195,3,195,false,false⟩ (by decide +kernel)) p5
  exact p6

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed420 : Certified 420 712 0xff0000000000000000ff0000000ffc03 := by
  have p0 : Certified 420 712 0 := .nil
  have p1 : Certified 420 712 0x1 :=
    @Certified.insert 420 712 0x0 712 (by decide) (fromMarked ⟨712,292,8,79,0,79,false,false⟩ (by decide +kernel)) p0
  have p2 : Certified 420 712 0x3 :=
    @Certified.insert 420 712 0x1 713 (by decide) (fromMarked ⟨713,293,8,79,1,79,true,false⟩ (by decide +kernel)) p1
  have p3 : Certified 420 712 0x403 :=
    @Certified.insert 420 712 0x3 722 (by decide) (fromMarked ⟨722,302,18,38,0,37,false,false⟩ (by decide +kernel)) p2
  have p4 : Certified 420 712 0xc03 :=
    @Certified.insert 420 712 0x403 723 (by decide) (fromMarked ⟨723,303,18,38,0,38,false,false⟩ (by decide +kernel)) p3
  have p5 : Certified 420 712 0x1c03 :=
    @Certified.insert 420 712 0xc03 724 (by decide) (fromMarked ⟨724,304,18,38,1,38,false,false⟩ (by decide +kernel)) p4
  have p6 : Certified 420 712 0x3c03 :=
    @Certified.insert 420 712 0x1c03 725 (by decide) (fromMarked ⟨725,305,19,38,1,1,false,true⟩ (by decide +kernel)) p5
  have p7 : Certified 420 712 0x7c03 :=
    @Certified.insert 420 712 0x3c03 726 (by decide) (fromMarked ⟨726,306,24,29,0,29,false,false⟩ (by decide +kernel)) p6
  have p8 : Certified 420 712 0xfc03 :=
    @Certified.insert 420 712 0x7c03 727 (by decide) (fromMarked ⟨727,307,24,29,1,29,true,false⟩ (by decide +kernel)) p7
  have p9 : Certified 420 712 0x1fc03 :=
    @Certified.insert 420 712 0xfc03 728 (by decide) (fromMarked ⟨728,308,25,29,1,1,true,true⟩ (by decide +kernel)) p8
  have p10 : Certified 420 712 0x3fc03 :=
    @Certified.insert 420 712 0x1fc03 729 (by decide) (fromMarked ⟨729,309,8,80,8,80,false,false⟩ (by decide +kernel)) p9
  have p11 : Certified 420 712 0x7fc03 :=
    @Certified.insert 420 712 0x3fc03 730 (by decide) (fromMarked ⟨730,310,8,81,0,81,false,false⟩ (by decide +kernel)) p10
  have p12 : Certified 420 712 0xffc03 :=
    @Certified.insert 420 712 0x7fc03 731 (by decide) (fromMarked ⟨731,311,8,81,1,81,true,false⟩ (by decide +kernel)) p11
  have p13 : Certified 420 712 0x10000000ffc03 :=
    @Certified.insert 420 712 0xffc03 760 (by decide) (fromMarked ⟨760,340,10,69,0,69,false,false⟩ (by decide +kernel)) p12
  have p14 : Certified 420 712 0x30000000ffc03 :=
    @Certified.insert 420 712 0x10000000ffc03 761 (by decide) (fromMarked ⟨761,341,10,69,1,69,true,false⟩ (by decide +kernel)) p13
  have p15 : Certified 420 712 0x70000000ffc03 :=
    @Certified.insert 420 712 0x30000000ffc03 762 (by decide) (fromMarked ⟨762,342,11,69,1,1,true,true⟩ (by decide +kernel)) p14
  have p16 : Certified 420 712 0xf0000000ffc03 :=
    @Certified.insert 420 712 0x70000000ffc03 763 (by decide) (fromHom ⟨763,343,7,33,1,1,2,1,2⟩ (by decide +kernel)) p15
  have p17 : Certified 420 712 0x1f0000000ffc03 :=
    @Certified.insert 420 712 0xf0000000ffc03 764 (by decide) (fromHom ⟨764,344,6,38,2,2,2,2,1⟩ (by decide +kernel)) p16
  have p18 : Certified 420 712 0x3f0000000ffc03 :=
    @Certified.insert 420 712 0x1f0000000ffc03 765 (by decide) (fromMarked ⟨765,345,12,58,10,58,false,false⟩ (by decide +kernel)) p17
  have p19 : Certified 420 712 0x7f0000000ffc03 :=
    @Certified.insert 420 712 0x3f0000000ffc03 766 (by decide) (fromMarked ⟨766,346,12,59,0,57,false,false⟩ (by decide +kernel)) p18
  have p20 : Certified 420 712 0xff0000000ffc03 :=
    @Certified.insert 420 712 0x7f0000000ffc03 767 (by decide) (fromMarked ⟨767,347,12,59,0,58,false,false⟩ (by decide +kernel)) p19
  have p21 : Certified 420 712 0x10000000000000000ff0000000ffc03 :=
    @Certified.insert 420 712 0xff0000000ffc03 832 (by decide) (fromMarked ⟨832,412,12,64,0,63,false,false⟩ (by decide +kernel)) p20
  have p22 : Certified 420 712 0x30000000000000000ff0000000ffc03 :=
    @Certified.insert 420 712 0x10000000000000000ff0000000ffc03 833 (by decide) (fromMarked ⟨833,413,12,64,0,64,false,false⟩ (by decide +kernel)) p21
  have p23 : Certified 420 712 0x70000000000000000ff0000000ffc03 :=
    @Certified.insert 420 712 0x30000000000000000ff0000000ffc03 834 (by decide) (fromMarked ⟨834,414,12,64,1,64,true,false⟩ (by decide +kernel)) p22
  have p24 : Certified 420 712 0xf0000000000000000ff0000000ffc03 :=
    @Certified.insert 420 712 0x70000000000000000ff0000000ffc03 835 (by decide) (fromMarked ⟨835,415,13,64,1,1,true,true⟩ (by decide +kernel)) p23
  have p25 : Certified 420 712 0x1f0000000000000000ff0000000ffc03 :=
    @Certified.insert 420 712 0xf0000000000000000ff0000000ffc03 836 (by decide) (fromMarked ⟨836,416,17,49,1,1,true,true⟩ (by decide +kernel)) p24
  have p26 : Certified 420 712 0x3f0000000000000000ff0000000ffc03 :=
    @Certified.insert 420 712 0x1f0000000000000000ff0000000ffc03 837 (by decide) (fromMarked ⟨837,417,8,92,8,92,false,false⟩ (by decide +kernel)) p25
  have p27 : Certified 420 712 0x7f0000000000000000ff0000000ffc03 :=
    @Certified.insert 420 712 0x3f0000000000000000ff0000000ffc03 838 (by decide) (fromMarked ⟨838,418,8,93,0,93,false,false⟩ (by decide +kernel)) p26
  have p28 : Certified 420 712 0xff0000000000000000ff0000000ffc03 :=
    @Certified.insert 420 712 0x7f0000000000000000ff0000000ffc03 839 (by decide) (fromMarked ⟨839,419,8,93,1,93,false,false⟩ (by decide +kernel)) p27
  exact p28

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed435 : Certified 435 727 0xf0000000000003 := by
  have p0 : Certified 435 727 0 := .nil
  have p1 : Certified 435 727 0x1 :=
    @Certified.insert 435 727 0x0 727 (by decide) (fromMarked ⟨727,292,4,181,1,1,true,true⟩ (by decide +kernel)) p0
  have p2 : Certified 435 727 0x3 :=
    @Certified.insert 435 727 0x1 728 (by decide) (fromMarked ⟨728,293,3,181,3,181,false,false⟩ (by decide +kernel)) p1
  have p3 : Certified 435 727 0x10000000000003 :=
    @Certified.insert 435 727 0x3 779 (by decide) (fromMarked ⟨779,344,4,194,1,1,true,true⟩ (by decide +kernel)) p2
  have p4 : Certified 435 727 0x30000000000003 :=
    @Certified.insert 435 727 0x10000000000003 780 (by decide) (fromMarked ⟨780,345,11,64,11,64,false,false⟩ (by decide +kernel)) p3
  have p5 : Certified 435 727 0x70000000000003 :=
    @Certified.insert 435 727 0x30000000000003 781 (by decide) (fromMarked ⟨781,346,10,70,10,70,false,false⟩ (by decide +kernel)) p4
  have p6 : Certified 435 727 0xf0000000000003 :=
    @Certified.insert 435 727 0x70000000000003 782 (by decide) (fromMarked ⟨782,347,10,71,0,71,false,false⟩ (by decide +kernel)) p5
  exact p6

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed450 : Certified 450 832 0x3 := by
  have p0 : Certified 450 832 0 := .nil
  have p1 : Certified 450 832 0x1 :=
    @Certified.insert 450 832 0x0 832 (by decide) (fromMarked ⟨832,382,6,119,0,117,false,false⟩ (by decide +kernel)) p0
  have p2 : Certified 450 832 0x3 :=
    @Certified.insert 450 832 0x1 833 (by decide) (fromMarked ⟨833,383,6,119,0,118,false,false⟩ (by decide +kernel)) p1
  exact p2

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed465 : Certified 465 779 0xf := by
  have p0 : Certified 465 779 0 := .nil
  have p1 : Certified 465 779 0x1 :=
    @Certified.insert 465 779 0x0 779 (by decide) (fromMarked ⟨779,314,4,194,1,1,true,true⟩ (by decide +kernel)) p0
  have p2 : Certified 465 779 0x3 :=
    @Certified.insert 465 779 0x1 780 (by decide) (fromMarked ⟨780,315,18,41,0,41,false,false⟩ (by decide +kernel)) p1
  have p3 : Certified 465 779 0x7 :=
    @Certified.insert 465 779 0x3 781 (by decide) (fromMarked ⟨781,316,10,70,10,70,false,false⟩ (by decide +kernel)) p2
  have p4 : Certified 465 779 0xf :=
    @Certified.insert 465 779 0x7 782 (by decide) (fromMarked ⟨782,317,10,71,0,71,false,false⟩ (by decide +kernel)) p3
  exact p4

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed480 : Certified 480 832 0x3 := by
  have p0 : Certified 480 832 0 := .nil
  have p1 : Certified 480 832 0x1 :=
    @Certified.insert 480 832 0x0 832 (by decide) (fromHom ⟨832,352,10,31,2,2,2,1,2⟩ (by decide +kernel)) p0
  have p2 : Certified 480 832 0x3 :=
    @Certified.insert 480 832 0x1 833 (by decide) (fromMarked ⟨833,353,6,118,6,118,false,false⟩ (by decide +kernel)) p1
  exact p2

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed525 : Certified 525 931 0xffff := by
  have p0 : Certified 525 931 0 := .nil
  have p1 : Certified 525 931 0x1 :=
    @Certified.insert 525 931 0x0 931 (by decide) (fromMarked ⟨931,406,4,232,1,1,true,true⟩ (by decide +kernel)) p0
  have p2 : Certified 525 931 0x3 :=
    @Certified.insert 525 931 0x1 932 (by decide) (fromMarked ⟨932,407,3,232,3,232,false,false⟩ (by decide +kernel)) p1
  have p3 : Certified 525 931 0x7 :=
    @Certified.insert 525 931 0x3 933 (by decide) (fromMarked ⟨933,408,3,233,0,233,false,false⟩ (by decide +kernel)) p2
  have p4 : Certified 525 931 0xf :=
    @Certified.insert 525 931 0x7 934 (by decide) (fromMarked ⟨934,409,3,233,1,233,true,false⟩ (by decide +kernel)) p3
  have p5 : Certified 525 931 0x1f :=
    @Certified.insert 525 931 0xf 935 (by decide) (fromMarked ⟨935,410,4,233,1,1,true,true⟩ (by decide +kernel)) p4
  have p6 : Certified 525 931 0x3f :=
    @Certified.insert 525 931 0x1f 936 (by decide) (fromMarked ⟨936,411,7,116,7,116,false,false⟩ (by decide +kernel)) p5
  have p7 : Certified 525 931 0x7f :=
    @Certified.insert 525 931 0x3f 937 (by decide) (fromMarked ⟨937,412,7,117,0,117,false,false⟩ (by decide +kernel)) p6
  have p8 : Certified 525 931 0xff :=
    @Certified.insert 525 931 0x7f 938 (by decide) (fromMarked ⟨938,413,7,117,1,117,true,false⟩ (by decide +kernel)) p7
  have p9 : Certified 525 931 0x1ff :=
    @Certified.insert 525 931 0xff 939 (by decide) (fromMarked ⟨939,414,8,117,1,1,true,true⟩ (by decide +kernel)) p8
  have p10 : Certified 525 931 0x3ff :=
    @Certified.insert 525 931 0x1ff 940 (by decide) (fromMarked ⟨940,415,3,234,3,234,false,false⟩ (by decide +kernel)) p9
  have p11 : Certified 525 931 0x7ff :=
    @Certified.insert 525 931 0x3ff 941 (by decide) (fromMarked ⟨941,416,3,235,0,235,false,false⟩ (by decide +kernel)) p10
  have p12 : Certified 525 931 0xfff :=
    @Certified.insert 525 931 0x7ff 942 (by decide) (fromMarked ⟨942,417,3,235,1,235,true,false⟩ (by decide +kernel)) p11
  have p13 : Certified 525 931 0x1fff :=
    @Certified.insert 525 931 0xfff 943 (by decide) (fromMarked ⟨943,418,4,235,1,1,true,true⟩ (by decide +kernel)) p12
  have p14 : Certified 525 931 0x3fff :=
    @Certified.insert 525 931 0x1fff 944 (by decide) (fromMarked ⟨944,419,3,235,3,235,false,false⟩ (by decide +kernel)) p13
  have p15 : Certified 525 931 0x7fff :=
    @Certified.insert 525 931 0x3fff 945 (by decide) (fromMarked ⟨945,420,3,236,0,236,false,false⟩ (by decide +kernel)) p14
  have p16 : Certified 525 931 0xffff :=
    @Certified.insert 525 931 0x7fff 946 (by decide) (fromMarked ⟨946,421,3,236,1,236,true,false⟩ (by decide +kernel)) p15
  exact p16

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed630 : Certified 630 1054 0x3fc0000000000000000000000000000003c0000000003fff := by
  have p0 : Certified 630 1054 0 := .nil
  have p1 : Certified 630 1054 0x1 :=
    @Certified.insert 630 1054 0x0 1054 (by decide) (fromMarked ⟨1054,424,26,39,0,39,false,false⟩ (by decide +kernel)) p0
  have p2 : Certified 630 1054 0x3 :=
    @Certified.insert 630 1054 0x1 1055 (by decide) (fromMarked ⟨1055,425,15,65,14,65,false,false⟩ (by decide +kernel)) p1
  have p3 : Certified 630 1054 0x7 :=
    @Certified.insert 630 1054 0x3 1056 (by decide) (fromMarked ⟨1056,426,15,66,0,65,false,false⟩ (by decide +kernel)) p2
  have p4 : Certified 630 1054 0xf :=
    @Certified.insert 630 1054 0x7 1057 (by decide) (fromMarked ⟨1057,427,15,66,0,66,false,false⟩ (by decide +kernel)) p3
  have p5 : Certified 630 1054 0x1f :=
    @Certified.insert 630 1054 0xf 1058 (by decide) (fromMarked ⟨1058,428,15,66,1,66,true,false⟩ (by decide +kernel)) p4
  have p6 : Certified 630 1054 0x3f :=
    @Certified.insert 630 1054 0x1f 1059 (by decide) (fromMarked ⟨1059,429,16,66,1,1,true,true⟩ (by decide +kernel)) p5
  have p7 : Certified 630 1054 0x7f :=
    @Certified.insert 630 1054 0x3f 1060 (by decide) (fromMarked ⟨1060,430,22,48,1,2,true,false⟩ (by decide +kernel)) p6
  have p8 : Certified 630 1054 0xff :=
    @Certified.insert 630 1054 0x7f 1061 (by decide) (fromMarked ⟨1061,431,23,46,1,1,true,true⟩ (by decide +kernel)) p7
  have p9 : Certified 630 1054 0x1ff :=
    @Certified.insert 630 1054 0xff 1062 (by decide) (fromMarked ⟨1062,432,32,33,0,5,false,false⟩ (by decide +kernel)) p8
  have p10 : Certified 630 1054 0x3ff :=
    @Certified.insert 630 1054 0x1ff 1063 (by decide) (fromMarked ⟨1063,433,32,33,1,5,true,false⟩ (by decide +kernel)) p9
  have p11 : Certified 630 1054 0x7ff :=
    @Certified.insert 630 1054 0x3ff 1064 (by decide) (fromHom ⟨1064,434,7,40,1,1,2,1,2⟩ (by decide +kernel)) p10
  have p12 : Certified 630 1054 0xfff :=
    @Certified.insert 630 1054 0x7ff 1065 (by decide) (fromMarked ⟨1065,435,12,81,11,81,false,false⟩ (by decide +kernel)) p11
  have p13 : Certified 630 1054 0x1fff :=
    @Certified.insert 630 1054 0xfff 1066 (by decide) (fromMarked ⟨1066,436,10,96,9,96,false,false⟩ (by decide +kernel)) p12
  have p14 : Certified 630 1054 0x3fff :=
    @Certified.insert 630 1054 0x1fff 1067 (by decide) (fromMarked ⟨1067,437,10,97,0,96,false,false⟩ (by decide +kernel)) p13
  have p15 : Certified 630 1054 0x40000000003fff :=
    @Certified.insert 630 1054 0x3fff 1108 (by decide) (fromMarked ⟨1108,478,13,85,1,1,true,true⟩ (by decide +kernel)) p14
  have p16 : Certified 630 1054 0xc0000000003fff :=
    @Certified.insert 630 1054 0x40000000003fff 1109 (by decide) (fromMarked ⟨1109,479,26,41,1,41,false,false⟩ (by decide +kernel)) p15
  have p17 : Certified 630 1054 0x1c0000000003fff :=
    @Certified.insert 630 1054 0xc0000000003fff 1110 (by decide) (fromMarked ⟨1110,480,26,41,2,41,false,false⟩ (by decide +kernel)) p16
  have p18 : Certified 630 1054 0x3c0000000003fff :=
    @Certified.insert 630 1054 0x1c0000000003fff 1111 (by decide) (fromMarked ⟨1111,481,7,138,6,138,false,false⟩ (by decide +kernel)) p17
  have p19 : Certified 630 1054 0x40000000000000000000000000000003c0000000003fff :=
    @Certified.insert 630 1054 0x3c0000000003fff 1236 (by decide) (fromHom ⟨1236,606,13,38,0,0,2,2,2⟩ (by decide +kernel)) p18
  have p20 : Certified 630 1054 0xc0000000000000000000000000000003c0000000003fff :=
    @Certified.insert 630 1054 0x40000000000000000000000000000003c0000000003fff 1237 (by decide) (fromHom ⟨1237,607,13,38,0,1,2,2,2⟩ (by decide +kernel)) p19
  have p21 : Certified 630 1054 0x1c0000000000000000000000000000003c0000000003fff :=
    @Certified.insert 630 1054 0xc0000000000000000000000000000003c0000000003fff 1238 (by decide) (fromHom ⟨1238,608,13,38,1,1,2,2,2⟩ (by decide +kernel)) p20
  have p22 : Certified 630 1054 0x3c0000000000000000000000000000003c0000000003fff :=
    @Certified.insert 630 1054 0x1c0000000000000000000000000000003c0000000003fff 1239 (by decide) (fromHom ⟨1239,609,14,38,1,1,2,1,2⟩ (by decide +kernel)) p21
  have p23 : Certified 630 1054 0x7c0000000000000000000000000000003c0000000003fff :=
    @Certified.insert 630 1054 0x3c0000000000000000000000000000003c0000000003fff 1240 (by decide) (fromMarked ⟨1240,610,30,39,30,39,false,false⟩ (by decide +kernel)) p22
  have p24 : Certified 630 1054 0xfc0000000000000000000000000000003c0000000003fff :=
    @Certified.insert 630 1054 0x7c0000000000000000000000000000003c0000000003fff 1241 (by decide) (fromMarked ⟨1241,611,30,40,0,40,false,false⟩ (by decide +kernel)) p23
  have p25 : Certified 630 1054 0x1fc0000000000000000000000000000003c0000000003fff :=
    @Certified.insert 630 1054 0xfc0000000000000000000000000000003c0000000003fff 1242 (by decide) (fromMarked ⟨1242,612,30,40,1,40,false,false⟩ (by decide +kernel)) p24
  have p26 : Certified 630 1054 0x3fc0000000000000000000000000000003c0000000003fff :=
    @Certified.insert 630 1054 0x1fc0000000000000000000000000000003c0000000003fff 1243 (by decide) (fromMarked ⟨1243,613,10,112,10,112,false,false⟩ (by decide +kernel)) p25
  exact p26

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed735 : Certified 735 1255 0xf := by
  have p0 : Certified 735 1255 0 := .nil
  have p1 : Certified 735 1255 0x1 :=
    @Certified.insert 735 1255 0x0 1255 (by decide) (fromMarked ⟨1255,520,4,313,1,1,true,true⟩ (by decide +kernel)) p0
  have p2 : Certified 735 1255 0x3 :=
    @Certified.insert 735 1255 0x1 1256 (by decide) (fromMarked ⟨1256,521,3,313,3,313,false,false⟩ (by decide +kernel)) p1
  have p3 : Certified 735 1255 0x7 :=
    @Certified.insert 735 1255 0x3 1257 (by decide) (fromMarked ⟨1257,522,3,314,0,314,false,false⟩ (by decide +kernel)) p2
  have p4 : Certified 735 1255 0xf :=
    @Certified.insert 735 1255 0x7 1258 (by decide) (fromMarked ⟨1258,523,3,314,1,314,true,false⟩ (by decide +kernel)) p3
  exact p4

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed840 : Certified 840 1622 0x3ffff := by
  have p0 : Certified 840 1622 0 := .nil
  have p1 : Certified 840 1622 0x1 :=
    @Certified.insert 840 1622 0x0 1622 (by decide) (fromHom ⟨1622,782,24,33,2,2,2,1,2⟩ (by decide +kernel)) p0
  have p2 : Certified 840 1622 0x3 :=
    @Certified.insert 840 1622 0x1 1623 (by decide) (fromHom ⟨1623,783,25,32,2,2,2,1,2⟩ (by decide +kernel)) p1
  have p3 : Certified 840 1622 0x7 :=
    @Certified.insert 840 1622 0x3 1624 (by decide) (fromHom ⟨1624,784,26,31,2,2,2,1,2⟩ (by decide +kernel)) p2
  have p4 : Certified 840 1622 0xf :=
    @Certified.insert 840 1622 0x7 1625 (by decide) (fromMarked ⟨1625,785,12,124,12,124,false,false⟩ (by decide +kernel)) p3
  have p5 : Certified 840 1622 0x1f :=
    @Certified.insert 840 1622 0xf 1626 (by decide) (fromMarked ⟨1626,786,12,125,0,125,false,false⟩ (by decide +kernel)) p4
  have p6 : Certified 840 1622 0x3f :=
    @Certified.insert 840 1622 0x1f 1627 (by decide) (fromMarked ⟨1627,787,8,180,6,180,false,false⟩ (by decide +kernel)) p5
  have p7 : Certified 840 1622 0x7f :=
    @Certified.insert 840 1622 0x3f 1628 (by decide) (fromMarked ⟨1628,788,8,181,0,179,false,false⟩ (by decide +kernel)) p6
  have p8 : Certified 840 1622 0xff :=
    @Certified.insert 840 1622 0x7f 1629 (by decide) (fromMarked ⟨1629,789,8,181,0,180,false,false⟩ (by decide +kernel)) p7
  have p9 : Certified 840 1622 0x1ff :=
    @Certified.insert 840 1622 0xff 1630 (by decide) (fromMarked ⟨1630,790,8,181,0,181,false,false⟩ (by decide +kernel)) p8
  have p10 : Certified 840 1622 0x3ff :=
    @Certified.insert 840 1622 0x1ff 1631 (by decide) (fromMarked ⟨1631,791,8,181,1,181,true,false⟩ (by decide +kernel)) p9
  have p11 : Certified 840 1622 0x7ff :=
    @Certified.insert 840 1622 0x3ff 1632 (by decide) (fromMarked ⟨1632,792,9,181,1,1,true,true⟩ (by decide +kernel)) p10
  have p12 : Certified 840 1622 0xfff :=
    @Certified.insert 840 1622 0x7ff 1633 (by decide) (fromMarked ⟨1633,793,22,74,1,3,true,false⟩ (by decide +kernel)) p11
  have p13 : Certified 840 1622 0x1fff :=
    @Certified.insert 840 1622 0xfff 1634 (by decide) (fromMarked ⟨1634,794,18,85,18,85,false,false⟩ (by decide +kernel)) p12
  have p14 : Certified 840 1622 0x3fff :=
    @Certified.insert 840 1622 0x1fff 1635 (by decide) (fromMarked ⟨1635,795,18,86,0,86,false,false⟩ (by decide +kernel)) p13
  have p15 : Certified 840 1622 0x7fff :=
    @Certified.insert 840 1622 0x3fff 1636 (by decide) (fromMarked ⟨1636,796,18,86,1,86,true,false⟩ (by decide +kernel)) p14
  have p16 : Certified 840 1622 0xffff :=
    @Certified.insert 840 1622 0x7fff 1637 (by decide) (fromMarked ⟨1637,797,19,86,1,1,true,true⟩ (by decide +kernel)) p15
  have p17 : Certified 840 1622 0x1ffff :=
    @Certified.insert 840 1622 0xffff 1638 (by decide) (fromMarked ⟨1638,798,37,43,3,43,false,false⟩ (by decide +kernel)) p16
  have p18 : Certified 840 1622 0x3ffff :=
    @Certified.insert 840 1622 0x1ffff 1639 (by decide) (fromMarked ⟨1639,799,10,148,10,148,false,false⟩ (by decide +kernel)) p17
  exact p18

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed945 : Certified 945 1727 0xfff := by
  have p0 : Certified 945 1727 0 := .nil
  have p1 : Certified 945 1727 0x1 :=
    @Certified.insert 945 1727 0x0 1727 (by decide) (fromMarked ⟨1727,782,4,431,1,1,true,true⟩ (by decide +kernel)) p0
  have p2 : Certified 945 1727 0x3 :=
    @Certified.insert 945 1727 0x1 1728 (by decide) (fromMarked ⟨1728,783,7,216,0,215,false,false⟩ (by decide +kernel)) p1
  have p3 : Certified 945 1727 0x7 :=
    @Certified.insert 945 1727 0x3 1729 (by decide) (fromMarked ⟨1729,784,7,216,0,216,false,false⟩ (by decide +kernel)) p2
  have p4 : Certified 945 1727 0xf :=
    @Certified.insert 945 1727 0x7 1730 (by decide) (fromMarked ⟨1730,785,7,216,1,216,true,false⟩ (by decide +kernel)) p3
  have p5 : Certified 945 1727 0x1f :=
    @Certified.insert 945 1727 0xf 1731 (by decide) (fromMarked ⟨1731,786,8,216,1,1,true,true⟩ (by decide +kernel)) p4
  have p6 : Certified 945 1727 0x3f :=
    @Certified.insert 945 1727 0x1f 1732 (by decide) (fromMarked ⟨1732,787,3,432,3,432,false,false⟩ (by decide +kernel)) p5
  have p7 : Certified 945 1727 0x7f :=
    @Certified.insert 945 1727 0x3f 1733 (by decide) (fromMarked ⟨1733,788,3,433,0,433,false,false⟩ (by decide +kernel)) p6
  have p8 : Certified 945 1727 0xff :=
    @Certified.insert 945 1727 0x7f 1734 (by decide) (fromMarked ⟨1734,789,3,433,1,433,true,false⟩ (by decide +kernel)) p7
  have p9 : Certified 945 1727 0x1ff :=
    @Certified.insert 945 1727 0xff 1735 (by decide) (fromMarked ⟨1735,790,4,433,1,1,true,true⟩ (by decide +kernel)) p8
  have p10 : Certified 945 1727 0x3ff :=
    @Certified.insert 945 1727 0x1ff 1736 (by decide) (fromMarked ⟨1736,791,3,433,3,433,false,false⟩ (by decide +kernel)) p9
  have p11 : Certified 945 1727 0x7ff :=
    @Certified.insert 945 1727 0x3ff 1737 (by decide) (fromMarked ⟨1737,792,3,434,0,434,false,false⟩ (by decide +kernel)) p10
  have p12 : Certified 945 1727 0xfff :=
    @Certified.insert 945 1727 0x7ff 1738 (by decide) (fromMarked ⟨1738,793,3,434,1,434,true,false⟩ (by decide +kernel)) p11
  exact p12

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed1155 : Certified 1155 2051 0xf := by
  have p0 : Certified 1155 2051 0 := .nil
  have p1 : Certified 1155 2051 0x1 :=
    @Certified.insert 1155 2051 0x0 2051 (by decide) (fromMarked ⟨2051,896,4,512,1,1,true,true⟩ (by decide +kernel)) p0
  have p2 : Certified 1155 2051 0x3 :=
    @Certified.insert 1155 2051 0x1 2052 (by decide) (fromMarked ⟨2052,897,8,227,8,227,false,false⟩ (by decide +kernel)) p1
  have p3 : Certified 1155 2051 0x7 :=
    @Certified.insert 1155 2051 0x3 2053 (by decide) (fromMarked ⟨2053,898,8,228,0,228,false,false⟩ (by decide +kernel)) p2
  have p4 : Certified 1155 2051 0xf :=
    @Certified.insert 1155 2051 0x7 2054 (by decide) (fromMarked ⟨2054,899,8,228,1,228,false,false⟩ (by decide +kernel)) p3
  exact p4

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem packed1365 : Certified 1365 2475 0xff := by
  have p0 : Certified 1365 2475 0 := .nil
  have p1 : Certified 1365 2475 0x1 :=
    @Certified.insert 1365 2475 0x0 2475 (by decide) (fromMarked ⟨2475,1110,8,309,1,1,true,true⟩ (by decide +kernel)) p0
  have p2 : Certified 1365 2475 0x3 :=
    @Certified.insert 1365 2475 0x1 2476 (by decide) (fromMarked ⟨2476,1111,3,618,3,618,false,false⟩ (by decide +kernel)) p1
  have p3 : Certified 1365 2475 0x7 :=
    @Certified.insert 1365 2475 0x3 2477 (by decide) (fromMarked ⟨2477,1112,3,619,0,619,false,false⟩ (by decide +kernel)) p2
  have p4 : Certified 1365 2475 0xf :=
    @Certified.insert 1365 2475 0x7 2478 (by decide) (fromMarked ⟨2478,1113,3,619,1,619,true,false⟩ (by decide +kernel)) p3
  have p5 : Certified 1365 2475 0x1f :=
    @Certified.insert 1365 2475 0xf 2479 (by decide) (fromMarked ⟨2479,1114,4,619,1,1,true,true⟩ (by decide +kernel)) p4
  have p6 : Certified 1365 2475 0x3f :=
    @Certified.insert 1365 2475 0x1f 2480 (by decide) (fromMarked ⟨2480,1115,3,619,3,619,false,false⟩ (by decide +kernel)) p5
  have p7 : Certified 1365 2475 0x7f :=
    @Certified.insert 1365 2475 0x3f 2481 (by decide) (fromMarked ⟨2481,1116,3,620,0,620,false,false⟩ (by decide +kernel)) p6
  have p8 : Certified 1365 2475 0xff :=
    @Certified.insert 1365 2475 0x7f 2482 (by decide) (fromMarked ⟨2482,1117,3,620,1,620,true,false⟩ (by decide +kernel)) p7
  exact p8

end EricksonAdjacent.Witness

namespace EricksonAdjacent.Witness

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem keys_outcome {g c m : Nat} (sum : c=m+g) (hit : ResidualKeys.covered g c = true) : Outcome c m := by
  have hm : m=c-g := by omega
  rw [hm]
  unfold ResidualKeys.covered at hit
  split at hit
  · exact fromCovered packed6 hit
  · exact fromCovered packed7 hit
  · exact fromCovered packed8 hit
  · exact fromCovered packed9 hit
  · exact fromCovered packed10 hit
  · exact fromCovered packed11 hit
  · exact fromCovered packed12 hit
  · exact fromCovered packed13 hit
  · exact fromCovered packed14 hit
  · exact fromCovered packed15 hit
  · exact fromCovered packed16 hit
  · exact fromCovered packed17 hit
  · exact fromCovered packed18 hit
  · exact fromCovered packed19 hit
  · exact fromCovered packed20 hit
  · exact fromCovered packed21 hit
  · exact fromCovered packed22 hit
  · exact fromCovered packed23 hit
  · exact fromCovered packed24 hit
  · exact fromCovered packed25 hit
  · exact fromCovered packed26 hit
  · exact fromCovered packed27 hit
  · exact fromCovered packed30 hit
  · exact fromCovered packed31 hit
  · exact fromCovered packed32 hit
  · exact fromCovered packed33 hit
  · exact fromCovered packed34 hit
  · exact fromCovered packed35 hit
  · exact fromCovered packed36 hit
  · exact fromCovered packed37 hit
  · exact fromCovered packed39 hit
  · exact fromCovered packed42 hit
  · exact fromCovered packed43 hit
  · exact fromCovered packed44 hit
  · exact fromCovered packed45 hit
  · exact fromCovered packed47 hit
  · exact fromCovered packed48 hit
  · exact fromCovered packed51 hit
  · exact fromCovered packed54 hit
  · exact fromCovered packed55 hit
  · exact fromCovered packed56 hit
  · exact fromCovered packed57 hit
  · exact fromCovered packed58 hit
  · exact fromCovered packed59 hit
  · exact fromCovered packed60 hit
  · exact fromCovered packed61 hit
  · exact fromCovered packed63 hit
  · exact fromCovered packed66 hit
  · exact fromCovered packed67 hit
  · exact fromCovered packed68 hit
  · exact fromCovered packed69 hit
  · exact fromCovered packed70 hit
  · exact fromCovered packed71 hit
  · exact fromCovered packed72 hit
  · exact fromCovered packed75 hit
  · exact fromCovered packed78 hit
  · exact fromCovered packed79 hit
  · exact fromCovered packed80 hit
  · exact fromCovered packed81 hit
  · exact fromCovered packed84 hit
  · exact fromCovered packed87 hit
  · exact fromCovered packed90 hit
  · exact fromCovered packed91 hit
  · exact fromCovered packed93 hit
  · exact fromCovered packed96 hit
  · exact fromCovered packed99 hit
  · exact fromCovered packed102 hit
  · exact fromCovered packed105 hit
  · exact fromCovered packed108 hit
  · exact fromCovered packed111 hit
  · exact fromCovered packed114 hit
  · exact fromCovered packed115 hit
  · exact fromCovered packed117 hit
  · exact fromCovered packed120 hit
  · exact fromCovered packed123 hit
  · exact fromCovered packed126 hit
  · exact fromCovered packed129 hit
  · exact fromCovered packed132 hit
  · exact fromCovered packed135 hit
  · exact fromCovered packed138 hit
  · exact fromCovered packed141 hit
  · exact fromCovered packed144 hit
  · exact fromCovered packed147 hit
  · exact fromCovered packed150 hit
  · exact fromCovered packed153 hit
  · exact fromCovered packed156 hit
  · exact fromCovered packed159 hit
  · exact fromCovered packed165 hit
  · exact fromCovered packed168 hit
  · exact fromCovered packed180 hit
  · exact fromCovered packed195 hit
  · exact fromCovered packed210 hit
  · exact fromCovered packed225 hit
  · exact fromCovered packed240 hit
  · exact fromCovered packed255 hit
  · exact fromCovered packed270 hit
  · exact fromCovered packed285 hit
  · exact fromCovered packed300 hit
  · exact fromCovered packed315 hit
  · exact fromCovered packed330 hit
  · exact fromCovered packed360 hit
  · exact fromCovered packed375 hit
  · exact fromCovered packed405 hit
  · exact fromCovered packed420 hit
  · exact fromCovered packed435 hit
  · exact fromCovered packed450 hit
  · exact fromCovered packed465 hit
  · exact fromCovered packed480 hit
  · exact fromCovered packed525 hit
  · exact fromCovered packed630 hit
  · exact fromCovered packed735 hit
  · exact fromCovered packed840 hit
  · exact fromCovered packed945 hit
  · exact fromCovered packed1155 hit
  · exact fromCovered packed1365 hit
  · contradiction

end EricksonAdjacent.Witness

namespace EricksonAdjacent.Witness
open OMA.EricksonBoundary
open EricksonInterior

theorem strip_outcome {s : SieveRow} (known : s ∈ EricksonInterior.rows) {g c m : Nat}
    (st : 0 < s.stride) (below : g < max 145 s.threshold) (multiple : s.stride ∣ g)
    (pos : 0 < g) (miss : ¬s.prime ∣ g) (gap : c=m+g) (large : 10 < c)
    (m3 : 3 ≤ m) (left : 2*m < c) (right : 2*c ≤ 5*m) :
    TriangleWitness c m ∨ Outcome c m := by
  rcases strip_residual known st below multiple pos miss gap large m3 left right with triangle | hit
  · exact Or.inl triangle
  · exact Or.inr (keys_outcome gap hit)

theorem eliminate {P : Nat → Nat → Prop}
    (marked : ∀ w : MarkedCase, markedEntry w = true → ¬ P w.c w.m)
    (hom : ∀ w : HomogeneousCase, Residual.good (.hom w) = true → ¬ P w.c w.m)
    (three : ∀ {c m}, ThreeExceptional c m → ¬ P c m)
    {c m : Nat} (result : Outcome c m) : ¬ P c m := by
  cases result with
  | marked w cert => exact marked w cert
  | homogeneous w cert => exact hom w cert
  | three cert => exact three cert

end EricksonAdjacent.Witness

/- This file is a stock-Mathlib assembly component. Include it after W253's
marked graph and two-class palettes, the three-class transfer, and WitnessJoin.
The three-class cases extend @ordinarybob's homogeneous palette construction.
The marked-rectangle test is due to @i-qedaudit. -/
namespace EricksonAdjacent.Witness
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
    (h : EricksonInterior.Residual.good (.hom w) = true) : ¬P w.c w.m := by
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

private theorem three_avoids {c m : Nat} (h : ThreeExceptional c m) : ¬ P c m := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Three.case_15_6
  · exact Three.case_26_11
  · exact Three.case_106_46
  · exact Three.case_107_47
  · exact Three.case_108_48

theorem outcome_avoids {c m : Nat} (w : Outcome c m) : ¬ P c m := by
  apply eliminate (P:=P) ?_ homogeneous_residual three_avoids w
  intro z h hp
  exact marked_parent_impossible z h (EricksonUpper.CanonicalTransfer.required hp)

theorem keys_avoid {c m g : Nat} (sum : c=m+g) (hit : ResidualKeys.covered g c = true) :
    ¬ P c m := outcome_avoids (keys_outcome sum hit)

end EricksonAdjacent.Witness

namespace EricksonAdjacent
open EricksonInterior

def SmallConfig (p N : Nat) : Prop :=
  (p=3 ∧ N=2) ∨ (p=5 ∧ N=6) ∨ (p=7 ∧ N=12) ∨ (p=11 ∧ N=18) ∨
  (p=13 ∧ N=24) ∨ (p=17 ∧ N=30) ∨ (p=19 ∧ N=150) ∨ (p=23 ∧ N=1050)

def Earlier (g p : Nat) : Prop :=
  ∀ q ∈ [3,5,7,11,13,17,19], q<p → q∣g

theorem small_row {g p N : Nat} (earlier : Earlier g p) (cfg : SmallConfig p N) :
    ∃ s ∈ EricksonInterior.rows, s.prime=p ∧ s.threshold=4*p^2*(N+1) ∧
      0<s.stride ∧ s.stride∣g := by
  have s5 (h : 3<p) : 3∣g := earlier 3 (by decide) h
  have s7 (h : 5<p) : 15∣g :=
    (show Nat.Coprime 3 5 by decide).mul_dvd_of_dvd_of_dvd (s5 (by omega)) (earlier 5 (by decide) h)
  have s11 (h : 7<p) : 105∣g :=
    (show Nat.Coprime 15 7 by decide).mul_dvd_of_dvd_of_dvd (s7 (by omega)) (earlier 7 (by decide) h)
  have s13 (h : 11<p) : 1155∣g :=
    (show Nat.Coprime 105 11 by decide).mul_dvd_of_dvd_of_dvd (s11 (by omega)) (earlier 11 (by decide) h)
  have s17 (h : 13<p) : 15015∣g :=
    (show Nat.Coprime 1155 13 by decide).mul_dvd_of_dvd_of_dvd (s13 (by omega)) (earlier 13 (by decide) h)
  have s19 (h : 17<p) : 255255∣g :=
    (show Nat.Coprime 15015 17 by decide).mul_dvd_of_dvd_of_dvd (s17 (by omega)) (earlier 17 (by decide) h)
  have s23 (h : 19<p) : 4849845∣g :=
    (show Nat.Coprime 255255 19 by decide).mul_dvd_of_dvd_of_dvd (s19 (by omega)) (earlier 19 (by decide) h)
  rcases cfg with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨⟨3,1,108⟩,by decide,rfl,rfl,by decide,Nat.one_dvd g⟩
  · exact ⟨⟨5,3,700⟩,by decide,rfl,rfl,by decide,s5 (by decide)⟩
  · exact ⟨⟨7,15,2548⟩,by decide,rfl,rfl,by decide,s7 (by decide)⟩
  · exact ⟨⟨11,105,9196⟩,by decide,rfl,rfl,by decide,s11 (by decide)⟩
  · exact ⟨⟨13,1155,16900⟩,by decide,rfl,rfl,by decide,s13 (by decide)⟩
  · exact ⟨⟨17,15015,35836⟩,by decide,rfl,rfl,by decide,s17 (by decide)⟩
  · exact ⟨⟨19,255255,218044⟩,by decide,rfl,rfl,by decide,s19 (by decide)⟩
  · exact ⟨⟨23,4849845,2223916⟩,by decide,rfl,rfl,by decide,s23 (by decide)⟩

/-- The two uniform sieve regimes and the complete finite remainder cover the strip. -/
theorem dispatch {g c m p : Nat} (gap : c=m+g) (hc : 10<c) (hm : 3 ≤ m)
    (left : 2*m<c) (right : 2*c≤5*m) (miss : ¬p∣g) (earlier : Earlier g p)
    (bigPrime : 29≤p → TriangleWitness c m)
    (smallPrime : p<29 → ∃ N, SmallConfig p N ∧
      (4*p^2*(N+1)≤g → 145≤g → TriangleWitness c m)) :
    TriangleWitness c m ∨ Witness.Outcome c m := by
  by_cases large : 29≤p
  · exact Or.inl (bigPrime large)
  obtain ⟨N,cfg,solve⟩ := smallPrime (by omega)
  by_cases enough : max 145 (4*p^2*(N+1)) ≤ g
  · exact Or.inl (solve (Nat.le_trans (Nat.le_max_right _ _) enough)
      (Nat.le_trans (Nat.le_max_left _ _) enough))
  obtain ⟨s,known,sp,st,positive,multiple⟩ := small_row earlier cfg
  exact Witness.strip_outcome known positive (by rw [st]; omega) multiple (by omega)
    (by simpa only [sp] using miss) gap hc hm left right

end EricksonAdjacent

namespace EricksonAdjacent
open OMA.EricksonBoundary
open OMA.S_opg_exact_colorings_of_graphs
open EricksonInterior

private theorem strip_triangle {p N m c g : Nat} (least : LeastMissing g p)
    (cfg : SieveParameters p N) (big : 4*p^2*(N+1) ≤ g) (floor : 145 ≤ g)
    (cg : c=m+g) (right : 2*c ≤ 5*m) : TriangleWitness c m := by
  obtain ⟨prime,odd,missing,_⟩ := least
  have p3 : 3 ≤ p := by have := prime.two_le; omega
  let r := (c-1)%p
  obtain ⟨h,hN,sifted⟩ := sifted_markers cfg r m
  let d := r+p*h
  obtain ⟨b,L,e,_,odd,_,markers,dm,divides,decomp,palette,left,rightCount⟩ :=
    realize_adjacent_marker p3 big floor cg right hN
  refine ⟨p,L,e,d,by omega,odd,markers,?_,?_,rightCount,?_⟩
  · simpa only [← decomp] using palette
  · simpa only [← decomp] using left
  · exact no_divisor missing cg dm divides sifted

private theorem earlier_of_least {g p : Nat} (least : LeastMissing g p) : Earlier g p := by
  intro q member prior
  have step := least.2.2.2 q prior
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact step (by decide) (by decide)

/-- For every number of colors in this strip, there is a coloring of the countably
infinite complete graph that avoids exactly m colors on every infinite subclique. -/
theorem avoid_of_strip {c m : Nat} (bound : 10 < c) (three : 3 ≤ m)
    (left : 2*m < c) (right : 2*c ≤ 5*m) : ¬ P c m := by
  let g := c-m
  have pos : 0<g := by dsimp [g]; omega
  have cg : c=m+g := by dsimp [g]; omega
  obtain ⟨p,least⟩ := exists_least_missing g pos
  have large (hp : 29≤p) : TriangleWitness c m := by
    obtain ⟨N,cfg,cut⟩ := large_configuration pos least hp
    exact strip_triangle least cfg cut (TriangleStrip.large_prime_cut hp cut) cg right
  have small (hp : p<29) : ∃ N, SmallConfig p N ∧
      (4*p^2*(N+1)≤g → 145≤g → TriangleWitness c m) := by
    obtain ⟨N,cfg,cases⟩ := OMA.EricksonBoundary.small_configuration least hp
    exact ⟨N,cases,fun cut floor => strip_triangle least cfg cut floor cg right⟩
  rcases dispatch cg bound three left right least.2.2.1 (earlier_of_least least) large small with
    triangles | row
  · exact OMA.EricksonBoundary.triangle_refutes triangles
  · exact Witness.outcome_avoids row

end EricksonAdjacent

theorem OMA.solution : OMA.R_opg_exact_colorings_of_graphs_R2_H2_R1.H1 := by
  intro c m hc hm lower upper
  exact EricksonAdjacent.avoid_of_strip hc hm lower upper
