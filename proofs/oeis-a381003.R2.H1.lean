import OMAReductions.R_oeis_a381003_R2

-- Credit: @vavo
/-!
# A381003. A finite test for extension

Starting from prescribed positions in a valid sequence, add an endpoint
when its center and the opposite endpoint are both present. Each addition
uses one previously unresolved center. Hence at most as many forward chains
remain unfinished as there were seeds.

The windows argument bounds the largest assigned position. At each scale
a point is approximated by its terminal position times a power of 2/3.
Distinct rational multipliers with bounded denominators cannot both fit
the same narrow interval far from zero. An escape path along the original
endpoint equalities would then require more distinct terminals than exist.

The reverse implication uses @DTitovAI's extension construction.
-/
-- uses note #1833510 by @DTitovAI.

namespace OMA.S_oeis_a381003

/-- A finite table. Positive entries up to N are assigned; zero entries
except 0 are holes. Each assigned center either satisfies its equation,
or equates the labels of two holes. -/
def Safe (N : ℕ) (f : ℕ → ℕ) : Prop :=
  f 0 = 0 ∧ ∀ i, i ≤ N → 0 < f i → i + f i ≤ N ∧
    ((i ≤ f i ∨ 0 < f (i - f i)) ∧ f (i + f i) = f i + f (i - f i) ∨
     f i < i ∧ f (i - f i) = 0 ∧ f (i + f i) = 0)

def stride (N u : ℕ) := 20 * (N+1) + u/2
def slots (u d n v : ℕ) : Prop :=
  (n = u+d ∧ v = d) ∨ (n = u+2*d ∧ v = 2*d) ∨
  (n = u+4*d ∧ v = 3*d) ∨ (n = u+7*d ∧ v = 4*d)
def Hole (N : ℕ) (f : ℕ → ℕ) (u : ℕ) := 0 < u ∧ u ≤ N ∧ f u = 0
def Block (N : ℕ) (f : ℕ → ℕ) (n v : ℕ) : Prop :=
  ∃ u, Hole N f u ∧ slots u (stride N u) n v

lemma singleSlot {N f n v w} (h : Block N f n v) (k : Block N f n w) : v = w := by
  rcases h with ⟨u, ⟨_,hu,_⟩, a⟩
  rcases k with ⟨x, ⟨_,hx,_⟩, b⟩
  unfold slots stride at a b
  omega

noncomputable def grow (N : ℕ) (f : ℕ → ℕ) (i : ℕ) : ℕ := by
  classical
  exact if i ≤ N then if f i = 0 ∧ 0 < i then stride N i else f i
    else if h : ∃ v, Block N f i v then h.choose else 0

lemma old {N f i} (le : i ≤ N) (hi : 0 < f i ∨ i = 0) : grow N f i = f i := by
  unfold grow
  rw [if_pos le, if_neg (by omega)]

lemma fill {N f i} (h : Hole N f i) : grow N f i = stride N i := by
  unfold grow
  rw [if_pos h.2.1, if_pos ⟨h.2.2,h.1⟩]

lemma blockVal {N f n v} (h : Block N f n v) : grow N f n = v := by
  have hn : N < n := by
    obtain ⟨u, ⟨_,hu,_⟩, a⟩ := h
    unfold slots stride at a
    omega
  have he : ∃ w, Block N f n w := ⟨v,h⟩
  unfold grow
  rw [if_neg (by omega), dif_pos he]
  exact singleSlot he.choose_spec h

lemma vacancy {N f u n} (h : Hole N f u)
    (hn : n = u + 3 * stride N u ∨ n = u + 11 * stride N u) :
    grow N f n = 0 := by
  have hu := h.2.1
  unfold stride at hn
  have he : ¬∃ w, Block N f n w := by
    rintro ⟨w,x,⟨_,hx,_⟩,a⟩
    unfold slots stride at a
    omega
  unfold grow
  rw [if_neg (by omega), dif_neg he]
end OMA.S_oeis_a381003

-- uses note #1833528 by @DTitovAI.

namespace OMA.S_oeis_a381003

def GoodAt (N : ℕ) (g : ℕ → ℕ) (i : ℕ) : Prop :=
  i + g i ≤ N ∧
    ((i ≤ g i ∨ 0 < g (i - g i)) ∧ g (i + g i) = g i + g (i - g i) ∨
     g i < i ∧ g (i - g i) = 0 ∧ g (i + g i) = 0)

lemma oldGood {N f i} (s : Safe N f) (hi : i ≤ N) (hp : 0 < f i) :
    GoodAt (300*(N+1)) (grow N f) i := by
  obtain ⟨h, hq⟩ := s.2 i hi hp
  unfold GoodAt
  rw [old hi (.inl hp)]
  refine ⟨by omega, Or.inl ?_⟩
  rcases hq with ⟨hpos,he⟩ | ⟨hlt,hl,hr⟩
  · rw [old (show i - f i ≤ N by omega) (by omega), old h (by omega)]
    exact ⟨hpos,he⟩
  · rw [fill (show Hole N f (i - f i) from ⟨by omega, by omega, hl⟩),
        fill (show Hole N f (i + f i) from ⟨by omega, h, hr⟩)]
    unfold stride
    omega

lemma newGood {N f u} (s : Safe N f) (h : Hole N f u) :
    let g := grow N f
    let d := stride N u
    GoodAt (300*(N+1)) g u ∧ GoodAt (300*(N+1)) g (u+d) ∧
    GoodAt (300*(N+1)) g (u+2*d) ∧ GoodAt (300*(N+1)) g (u+4*d) ∧
    GoodAt (300*(N+1)) g (u+7*d) := by
  let d := stride N u
  let g := grow N f
  have hu := h.2.1
  have hd : d = 20*(N+1) + u/2 := rfl
  have z : g 0 = 0 := (old (Nat.zero_le N) (Or.inr rfl)).trans s.1
  have a : g u = d := fill h
  have b : g (u+d) = d := blockVal ⟨u,h,Or.inl ⟨rfl,rfl⟩⟩
  have c : g (u+2*d) = 2*d := blockVal ⟨u,h,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
  have e : g (u+4*d) = 3*d := blockVal ⟨u,h,Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))⟩
  have t : g (u+7*d) = 4*d := blockVal ⟨u,h,Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩))⟩
  have j : g (u+3*d) = 0 := vacancy h (.inl rfl)
  have r : g (u+11*d) = 0 := vacancy h (.inr rfl)
  change GoodAt _ g u ∧ GoodAt _ g (u+d) ∧ GoodAt _ g (u+2*d) ∧
    GoodAt _ g (u+4*d) ∧ GoodAt _ g (u+7*d)
  refine ⟨?_,?_,?_,?_,?_⟩ <;> unfold GoodAt
  · rw [a,show u-d = 0 by omega,b,z]; omega
  · rw [b,show u+d-d = u by omega,a,show u+d+d = u+2*d by omega,c]; omega
  · rw [c,show u+2*d-2*d = u by omega,a,show u+2*d+2*d = u+4*d by omega,e]; omega
  · rw [e,show u+4*d-3*d = u+d by omega,b,show u+4*d+3*d = u+7*d by omega,t]; omega
  · rw [t,show u+7*d-4*d = u+3*d by omega,j,show u+7*d+4*d = u+11*d by omega,r]; omega

lemma growSafe {N f} (s : Safe N f) : Safe (300*(N+1)) (grow N f) := by
  refine ⟨(old (Nat.zero_le N) (Or.inr rfl)).trans s.1, ?_⟩
  intro i _ hp
  change GoodAt _ _ _
  by_cases hi : i ≤ N
  · by_cases h : 0 < f i
    · exact oldGood s hi h
    · have hz : i ≠ 0 := by
        rintro rfl
        rw [old (Nat.zero_le N) (Or.inr rfl), s.1] at hp
        omega
      exact (newGood s ⟨by omega, hi, by omega⟩).1
  · have he : ∃ v, Block N f i v := by
      by_contra he
      unfold grow at hp
      rw [if_neg hi, dif_neg he] at hp
      omega
    obtain ⟨_,u,h,a⟩ := he
    obtain ⟨_,m,n,o,q⟩ := newGood s h
    rcases a with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> assumption

lemma growPos {N i : ℕ} {f : ℕ → ℕ} (hp : 0 < i) (hi : i ≤ N) : 0 < grow N f i := by
  unfold grow
  rw [if_pos hi]
  unfold stride
  split <;> omega

end OMA.S_oeis_a381003

-- uses note #1833540 by @DTitovAI.

namespace OMA.S_oeis_a381003
structure Tab where
  n : ℕ
  f : ℕ → ℕ
  ok : Safe n f

noncomputable def seq (t : Tab) : ℕ → Tab
  | 0 => t
  | k+1 => ⟨300*((seq t k).n+1), grow (seq t k).n (seq t k).f, growSafe (seq t k).ok⟩

lemma size (t : Tab) (k : ℕ) : k ≤ (seq t k).n := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih => rw [seq]; dsimp; omega

lemma stable (t : Tab) {i k : ℕ} (h : i ≤ (seq t k).n)
    (p : 0 < (seq t k).f i) {l : ℕ} (le : k ≤ l) :
    (seq t l).f i = (seq t k).f i ∧ i ≤ (seq t l).n := by
  induction l, le using Nat.le_induction with
  | base => exact ⟨rfl,h⟩
  | succ l _ ih =>
    rw [seq]
    refine ⟨(old ih.2 (Or.inl (ih.1.symm ▸ p))).trans ih.1, ?_⟩
    dsimp
    omega

noncomputable def limitSeq (t : Tab) (i : ℕ) := (seq t (i+1)).f i

lemma limitPos (t : Tab) {i : ℕ} (hi : 0 < i) : 0 < limitSeq t i := by
  unfold limitSeq
  rw [seq]
  exact growPos hi (size t i)

lemma limitEq (t : Tab) {i k : ℕ} (h : i ≤ (seq t k).n)
    (p : 0 < (seq t k).f i) : limitSeq t i = (seq t k).f i := by
  have hi : 0 < i := by
    by_contra! hi
    have : i = 0 := by omega
    rw [this, (seq t k).ok.1] at p
    omega
  rcases le_total k (i+1) with l | l
  · exact (stable t h p l).1
  · exact (stable t (le_trans (Nat.le_succ _) (size t (i+1))) (limitPos t hi) l).1.symm

theorem extendSafe {N : ℕ} {f : ℕ → ℕ} (s : Safe N f) :
    ∃ b, Valid b ∧ ∀ i, i ≤ N → 0 < f i → b i = f i := by
  let t : Tab := ⟨N,f,s⟩
  have hz : limitSeq t 0 = 0 := (seq t (0+1)).ok.1
  refine ⟨limitSeq t, ⟨hz, ?_⟩, fun _ h p => limitEq t (k := 0) h p⟩
  intro i hi
  have pi := limitPos t hi
  refine ⟨pi, ?_⟩
  let k := i + limitSeq t i
  have L (j : ℕ) (l : j ≤ k) : limitSeq t j = (seq t (k+1)).f j := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact hz.trans (seq t _).ok.1.symm
    · exact limitEq t (l.trans ((Nat.le_succ k).trans (size t (k+1))))
        (by rw [seq]; exact growPos hj (l.trans (size t k)))
  have w := L i (by unfold k; omega)
  have w' := L (i - limitSeq t i) (by unfold k; omega)
  have w'' := L (i + limitSeq t i) (le_refl k)
  have he := ((seq t (k+1)).ok.2 i
    (le_trans (show i ≤ k+1 by unfold k; omega) (size t _))
    (by rw [← w]; exact pi)).2
  rw [← w, ← w', ← w''] at he
  have eq : limitSeq t (i + limitSeq t i) = limitSeq t i + limitSeq t (i - limitSeq t i) := by
    rcases he with ⟨_,H⟩ | ⟨_,_,H⟩
    · exact H
    · have := limitPos t (show 0 < i + limitSeq t i by omega)
      omega
  unfold shiftVal
  split
  · exact eq.symm
  · rw [eq, show i - limitSeq t i = 0 by omega, hz]

end OMA.S_oeis_a381003


namespace Chains

def err (M j u : ℕ) : ℕ := Nat.dist M (3^j*u)

/-- Each path from the maximum reaches a small vertex. Only the
    first edge leaving a prescribed set matters. -/
def Escape (V : Finset ℕ) (M B : ℕ) : Prop :=
  ∀ P : ℕ → Prop, P M → (∀ i, i ≤ B → ¬ P i) →
    ∃ l ∈ V, ∃ r ∈ V, l ≤ r ∧ Nat.dist r (3*l) ≤ 2*B ∧
      ((P l ∧ ¬ P r) ∨ (P r ∧ ¬ P l))

lemma near {u v a : ℕ} (h : Nat.dist u v ≤ a) : u ≤ v+a ∧ v ≤ u+a := by
  unfold Nat.dist at h
  omega

theorem windows {V : Finset ℕ} {B M s D H : ℕ} (top : M ∈ V)
    (bound : ∀ i ∈ V, i ≤ M) (walk : Escape V M B)
    (d : D = 3^s*B) (h : H = (4*s+6)*D) (big : 2*H+2*D < M)
    {T : Type} [Fintype T] (size : Fintype.card T ≤ s) (term : ℕ → T)
    (rigid : ∀ i ∈ V, ∀ j ≤ s, err M j i ≤ H →
      ∀ u ∈ V, ∀ k ≤ s, err M k u ≤ H → term i = term u →
        j = k ∧ err M j i ≤ err M k u + 2*D) : False := by
  have pigeon (v : Fin (s+1) → ℕ) : ∃ a b, a ≠ b ∧ term (v a) = term (v b) :=
    Fintype.exists_ne_map_eq_of_card_lt (fun a => term (v a)) (by simp; omega)
  have zero : err M 0 M = 0 := by simp [err]
  by_cases all : ∀ j : Fin (s+1), ∃ u ∈ V, err M j u ≤ H
  · choose v hv he using all
    obtain ⟨a,b,ab,e⟩ := pigeon v
    exact ab (Fin.ext (rigid _ (hv a) _ (by omega) (he a) _ (hv b) _ (by omega) (he b) e).1)
  push Not at all
  obtain ⟨z,hz⟩ := all
  have zp : 0 < z.val := by
    by_contra! a
    have := hz M top
    rw [show z.val = 0 by omega,zero] at this
    omega
  have shell (a : Fin (s+1)) :
      ∃ v ∈ V, ∃ k ≤ s, 4*a.val*D < err M k v ∧ err M k v ≤ 4*a.val*D+2*D := by
    let R := 4*a.val*D
    have room : R + 2*D ≤ H := by
      have := Nat.mul_le_mul_right D (show 4*a.val+2 ≤ 4*s+6 by omega)
      rw [Nat.add_mul] at this
      exact this.trans_eq h.symm
    let P := fun u => ∃ j < z.val, err M j u ≤ R
    have small (i) (hi : i ≤ B) : ¬ P i := by
      rintro ⟨j,jz,E⟩
      have := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 3) (show j ≤ s by omega)) hi
      unfold err Nat.dist at E
      omega
    obtain ⟨l,hl,r,hr,lr,edge,cross⟩ := walk P ⟨0,zp,by omega⟩ small
    have est (j : ℕ) (le : j ≤ s) :
        err M j r ≤ err M (j+1) l + 2*D ∧ err M (j+1) l ≤ err M j r + 2*D := by
      have s1 : r ≤ 3*l+2*B ∧ 3*l ≤ r+2*B := near edge
      have q1 := Nat.mul_le_mul_left (3^j) s1.1
      have q2 := Nat.mul_le_mul_left (3^j) s1.2
      have q3 := Nat.mul_le_mul_right B (Nat.pow_le_pow_right (by decide : 0<3) le)
      rw [mul_add,← mul_assoc,← mul_assoc, mul_right_comm (3^j) 2 B] at q1
      rw [mul_add,← mul_assoc,← mul_assoc, mul_right_comm (3^j) 2 B] at q2
      unfold err Nat.dist
      rw [pow_succ]
      omega
    rcases cross with ⟨⟨j,jz,E⟩,outside⟩|⟨⟨j,jz,E⟩,outside⟩
    · cases j with
      | zero =>
        have up := bound r hr
        unfold err Nat.dist at E
        simp only [pow_zero,one_mul] at E
        have hdist := near edge
        have bd := Nat.mul_le_mul_right B (Nat.one_le_pow s 3 (by decide))
        omega
      | succ j =>
        have lo : R < err M j r := lt_of_not_ge (fun e => outside ⟨j,by omega,e⟩)
        have := est j (by omega)
        exact ⟨r,hr,j,by omega,lo,by change _ ≤ R+2*D; omega⟩
    · have := est j (by omega)
      have up : err M (j+1) l ≤ R+2*D := by omega
      have le : j+1 < z.val := by
        by_contra! bad
        have bad' := hz l hl
        rw [show z.val = j+1 by omega] at bad'
        omega
      exact ⟨l,hl,j+1,by omega,lt_of_not_ge (fun e => outside ⟨_,le,e⟩),up⟩
  choose v hv k hk he using shell
  have lim (a : Fin (s+1)) : err M (k a) (v a) ≤ H := by
    have q := Nat.mul_le_mul_right D (show 4*a.val+2 ≤ 4*s+6 by omega)
    rw [Nat.add_mul] at q
    exact (he a).2.trans (q.trans_eq h.symm)
  have ord (a b) (ab : a.val < b.val) (e : term (v a) = term (v b)) : False := by
    have u := (rigid _ (hv b) _ (hk b) (lim b) _ (hv a) _ (hk a) (lim a) e.symm).2
    have q := Nat.mul_le_mul_right D (show 4*a.val+4 ≤ 4*b.val by omega)
    rw [Nat.add_mul] at q
    have := he b
    have := he a
    omega
  obtain ⟨a,b,ne,e⟩ := pigeon v
  rcases lt_or_gt_of_ne ne with hab|hba
  · exact ord a b hab e
  · exact ord b a hba e.symm
end Chains

namespace Chains

def close (x y b : ℕ) := x ≤ y+b ∧ y ≤ x+b

lemma close.scale {x y b : ℕ} (h : close x y b) (n : ℕ) :
    close (n*x) (n*y) (n*b) := by
  unfold close
  simp only [← mul_add]
  exact ⟨Nat.mul_le_mul_left _ h.1,Nat.mul_le_mul_left _ h.2⟩

lemma close.trans {x y z b c : ℕ} (h : close x y b) (g : close y z c) :
    close x z (b+c) := by unfold close at *; omega

lemma close.symm {x y b : ℕ} (h : close x y b) : close y x b := ⟨h.2,h.1⟩

def ends (V : Finset ℕ) (r : ℕ → ℕ) := V.filter (fun i => 0 < i ∧ r i ∉ V)

def orbit (B i t d : ℕ) := close (3^d*i) (2^d*t) (3^d*B)

theorem toEnd {V : Finset ℕ} {M B : ℕ} {r : ℕ → ℕ}
    (bound : ∀ i ∈ V, i ≤ M)
    (step : ∀ i ∈ V, 0 < i → i < r i ∧ close (3*i) (2*r i) B)
    (i : ℕ) (hi : i ∈ V) (ip : 0 < i) :
    ∃ t ∈ ends V r, ∃ d, orbit B i t d := by
  obtain ⟨lt,c⟩ := step i hi ip
  by_cases next : r i ∈ V
  · obtain ⟨t,ht,d,hd⟩ := toEnd bound step (r i) next (by omega)
    refine ⟨t,ht,d+1,?_⟩
    unfold orbit at *
    have a := c.scale (3^d)
    have b := hd.scale 2
    rw [show 3^d*(2*r i) = 2*(3^d*r i) by ring] at a
    convert a.trans b using 1 <;> ring
  · exact ⟨i, Finset.mem_filter.mpr ⟨hi,ip,next⟩, 0, by simp [orbit,close]⟩
termination_by M-i
decreasing_by have := bound _ next; omega

lemma num_inj {a b d e : ℕ} (h : 2^d * 3^a = 2^e * 3^b) :
    d = e ∧ a = b := by
  have aux {a b d e : ℕ} (g : 2^d * 3^a = 2^e * 3^b) : d ≤ e := by
    have cop := ((show Nat.Coprime 2 3 by decide).pow_left d).pow_right b
    have div : 2^d ∣ 2^e := cop.dvd_of_dvd_mul_right (g ▸ dvd_mul_right _ (3^a) : 2^d ∣ 2^e*3^b)
    by_contra! lt
    exact (Nat.not_le.mpr (Nat.pow_lt_pow_right (by decide : 1<2) lt)) (Nat.le_of_dvd (by positivity) div)
  obtain rfl := le_antisymm (aux h) (aux h.symm)
  exact ⟨rfl,pow_right_injective₀ (by decide : (0:ℕ)<3) (by decide)
    (Nat.eq_of_mul_eq_mul_left (by positivity) h)⟩

lemma ratio (s : ℕ) : 2 * 2^(4*s+4)*3^s < 3^(4*s+4) := by
  induction s with
  | zero => decide
  | succ s ih =>
    rw [show 4*(s+1)+4 = 4*s+4+4 by omega,pow_add 2 (4*s+4),pow_add 3 (4*s+4),pow_succ (3:ℕ) s]
    nlinarith only [ih,Nat.zero_le (3^(4*s+4))]

end Chains

namespace Chains

lemma close.mono {x y b c : ℕ} (h : close x y b) (le : b ≤ c) : close x y c := by
  unfold close at *
  omega

lemma close.cancel {x y b c : ℕ} (h : close (c*x) (c*y) (c*b)) (p : 0<c) :
    close x y b := by
  unfold close at h
  rw [← mul_add,← mul_add] at h
  exact ⟨Nat.le_of_mul_le_mul_left h.1 p, Nat.le_of_mul_le_mul_left h.2 p⟩

lemma depth {s d : ℕ} (h : 3^d ≤ 2*2^d*3^s) : d ≤ 4*s+4 := by
  by_contra! big
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le big.le
  rw [hu,pow_add 3 (4*s+4),pow_add 2 (4*s+4)] at h
  have g := Nat.mul_lt_mul_of_pos_right (ratio s) (by positivity : 0<3^u)
  have q := Nat.mul_le_mul_left (2*2^(4*s+4)*3^s)
      (Nat.pow_le_pow_left (by decide : 2 ≤ 3) u)
  rw [show 2 * (2 ^ (4*s+4)*2^u)*3^s = 2*2^(4*s+4)*3^s*2^u by ring] at h
  omega

def mult (K j d : ℕ) := 2^d * 3^(K-d+j)

theorem scaled {B s D M H i j t d K : ℕ} (js : j ≤ s)
    (e : err M j i ≤ H) (a : orbit B i t d) (mt : t ≤ M)
    (bd : D = 3^s*B) (k : K = 4*s+4)
    (big : 2*(H+D) < M) :
    d ≤ K ∧ M ≤ 3^s*t+(H+D) ∧ close (3^K*M) (mult K j d*t) (3^K*(H+D)) := by
  have hj := Nat.pow_le_pow_right (by decide : 0<3) js
  have c : close M (3^j*i) H := near e
  have r := close.scale a (3^j)
  rw [mul_left_comm (3^j) (3^d),mul_left_comm (3^j) (3^d) B] at r
  have w := ((c.scale (3^d)).trans r).mono
    (show 3^d*H+3^d*(3^j*B) ≤ 3^d*(H+D) from by
      rw [mul_add,bd]; gcongr)
  have g := w.1
  have p : 0<M := by omega
  have low := Nat.mul_lt_mul_of_pos_left big (by positivity : 0<3^d)
  rw [mul_left_comm _ 2] at low
  have up : 3^d*M ≤ (2*2^d*3^s)*M := by
    calc
      _ ≤ 2*(3^j*(2^d*t)) := by omega
      _ ≤ 2*(3^s*(2^d*M)) := by gcongr
      _ = _ := by ring
  have dk : d ≤ K := k.symm ▸ depth (Nat.le_of_mul_le_mul_right up p)
  refine ⟨dk,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ (show 0<3^d by positivity)
    rw [mul_add]
    refine g.trans (Nat.add_le_add_right ?_ _)
    rw [mul_left_comm (3^d) (3^s)]
    gcongr
    all_goals first | exact Nat.pow_le_pow_left (by decide : 2 ≤ 3) d | assumption | decide
  · have x := w.scale (3^(K-d))
    rw [← mul_assoc,← pow_add, Nat.sub_add_cancel dk,← mul_assoc (3^(K-d)) (3^d),
        ← pow_add, Nat.sub_add_cancel dk] at x
    unfold mult
    rw [pow_add]
    convert x using 1; ring

end Chains

namespace Chains

lemma coeffEq {t a b c : ℕ} (gap : c < t) (e : close (a*t) (b*t) c) : a = b := by
  have aux {u v : ℕ} (h : u < v) (q : v*t ≤ u*t+c) : False := by
    have := Nat.mul_le_mul_right t h
    rw [Nat.succ_mul] at this
    omega
  exact le_antisymm (le_of_not_gt fun h => aux h e.1) (le_of_not_gt fun h => aux h e.2)

lemma rigid {B s D M H i j t d u k f K : ℕ}
    (bd : D = 3^s*B) (h : H = (4*s+6)*D) (kk : K = 4*s+4)
    (big : 8*3^(s+K)*H < M) (mt : t ≤ M)
    (js : j ≤ s) (e : err M j i ≤ H) (a : orbit B i t d)
    (ks : k ≤ s) (g : err M k u ≤ H) (b : orbit B u t f) :
    j = k ∧ err M j i ≤ err M k u + 2*D := by
  have dh : D ≤ H := by rw [h]; exact Nat.le_mul_of_pos_left D (by omega)
  have mh := Nat.mul_le_mul_right H (Nat.one_le_pow (s+K) 3 (by decide))
  rw [one_mul] at mh
  rw [mul_assoc] at big
  have large : 2*(H+D) < M := by omega
  obtain ⟨dk,low,x⟩ := scaled js e a mt bd kk large
  obtain ⟨fk,_,y⟩ := scaled ks g b mt bd kk large
  have gap : 3^K*(H+D)+3^K*(H+D) < t := by
    by_contra! ht
    have ht' : t ≤ 4*3^K*H := by
      have := Nat.mul_le_mul_left (3^K) dh
      rw [mul_add] at ht
      rw [mul_assoc]
      omega
    have upper := Nat.mul_le_mul_left (3^s) ht'
    rw [show 3^s*(4*3^K*H) = 4*(3^(s+K)*H) by rw [pow_add];ring] at upper
    omega
  have coef := coeffEq gap (x.symm.trans y)
  obtain ⟨rfl,equal⟩ := num_inj coef
  have same : j = k := by omega
  subst k
  have z := close.trans a (close.symm b)
  rw [← mul_add] at z
  have q := z.cancel (by positivity)
  have v := q.scale (3^j)
  have ub := Nat.mul_le_mul_right B (Nat.pow_le_pow_right (by decide : 0<3) js)
  unfold close at v
  rw [mul_add] at v
  unfold err Nat.dist
  omega

end Chains

namespace Chains

def cap (B s : ℕ) := 8*3^(s+(4*s+4))*((4*s+6)*(3^s*B))

theorem maximum {B M s : ℕ} {V : Finset ℕ} {r : ℕ → ℕ}
    (top : M ∈ V) (bound : ∀ i ∈ V, i ≤ M) (walk : Escape V M B)
    (step : ∀ i ∈ V, 0 < i → i < r i ∧ close (3*i) (2*r i) B)
    (few : (ends V r).card ≤ s) : M ≤ cap B s := by
  classical
  by_contra! big
  have mp : 0<M := by omega
  let D := 3^s*B
  let H := (4*s+6)*D
  let K := 4*s+4
  change 8*3^(s+K)*H < M at big
  have dh : D ≤ H := Nat.le_mul_of_pos_left D (by omega)
  have mh := Nat.mul_le_mul_right H (Nat.one_le_pow (s+K) 3 (by decide))
  rw [one_mul] at mh
  have mb : 2*H+2*D < M := by rw [mul_assoc] at big; omega
  have card : Fintype.card ↥(ends V r) ≤ s := by simpa using few
  have total (i : ℕ) : ∃ t : ↥(ends V r), i ∈ V → 0 < i → ∃ d, orbit B i t.val d := by
    by_cases p : i ∈ V ∧ 0 < i
    · obtain ⟨t,ht,ht'⟩ := toEnd bound step i p.1 p.2
      exact ⟨⟨t,ht⟩, fun _ _ => ht'⟩
    · obtain ⟨t,ht,_⟩ := toEnd bound step M top mp
      exact ⟨⟨t,ht⟩, fun hi pi => False.elim (p ⟨hi,pi⟩)⟩
  choose term et using total
  have pos (i j : ℕ) (e : err M j i ≤ H) : 0 < i := by
    by_contra! hi
    simp [err, Nat.eq_zero_of_le_zero hi, Nat.dist] at e
    omega
  apply windows top bound walk rfl rfl mb card term
  intro i hi j js e u hu k ks g eqt
  obtain ⟨d,hd⟩ := et _ hi (pos i j e)
  obtain ⟨f,hf⟩ := et _ hu (pos u k g)
  rw [← eqt] at hf
  exact rigid rfl rfl rfl big (bound _ (Finset.mem_filter.mp (term i).property).1)
    js e hd ks g hf

end Chains

open OMA.S_oeis_a381003
namespace Chains

def pending (b : ℕ → ℕ) (V : Finset ℕ) := V.filter fun i =>
    0 < i ∧ (i-b i ∉ V ∨ i+b i ∉ V)

structure Good (b : ℕ → ℕ) (B s : ℕ) (V : Finset ℕ) : Prop where
  zero : 0 ∈ V
  label : ∀ i ∈ V, close i (2*b i) B
  walk : ∀ i ∈ V, Escape V i B
  few : (pending b V).card ≤ s

theorem Good.le {b : ℕ → ℕ} {B s : ℕ} {V : Finset ℕ}
    (a : Good b B s V) (v : Valid b) : ∀ i ∈ V, i ≤ cap B s := by
  let M := V.max' ⟨0,a.zero⟩
  have top : M ∈ V := Finset.max'_mem _ _
  have upper (i) (h : i ∈ V) : i ≤ M := Finset.le_max' _ _ h
  have steps (i) (hi : i ∈ V) (p : 0 < i) :
      i < i+b i ∧ close (3*i) (2*(i+b i)) B := by
    have pp := (v.2 i p).1
    have q := a.label i hi
    unfold close at *
    omega
  have sub : ends V (fun i => i+b i) ⊆ pending b V := by
    intro i h
    obtain ⟨hi,p,hr⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨hi,p,Or.inr hr⟩
  have mm := maximum top upper (a.walk M top) steps ((Finset.card_le_card sub).trans a.few)
  exact fun i h => (upper i h).trans mm

lemma consume {b : ℕ → ℕ} {V : Finset ℕ} {i x : ℕ} (hi : i ∈ V) (p : 0 < i)
    (new : x ∉ V) (side : (i-b i ∈ V ∧ x = i+b i) ∨ (i+b i ∈ V ∧ x = i-b i)) :
    (pending b (insert x V)).card ≤ (pending b V).card := by
  have mem : i ∈ pending b V := by
    simp only [pending,Finset.mem_filter]
    exact ⟨hi,p,by rcases side with ⟨_,rfl⟩|⟨_,rfl⟩ <;> simp [new]⟩
  have sub : pending b (insert x V) ⊆ insert x ((pending b V).erase i) := by
    intro u hu
    simp only [pending,Finset.mem_filter,Finset.mem_insert,Finset.mem_erase] at hu ⊢
    rcases side with ⟨_,rfl⟩|⟨_,rfl⟩ <;> grind
  have := Finset.card_le_card sub
  have le := Finset.card_insert_le x ((pending b V).erase i)
  have pos := Finset.card_pos.mpr ⟨i,mem⟩
  rw [Finset.card_erase_of_mem mem] at le
  omega

lemma path {V : Finset ℕ} {B l r x : ℕ} (old : ∀ i ∈ V, Escape V i B)
    (lr : l ≤ r) (edge : Nat.dist r (3*l) ≤ 2*B)
    (side : (l ∈ V ∧ x = r) ∨ (r ∈ V ∧ x = l)) :
    ∀ i ∈ insert x V, Escape (insert x V) i B := by
  intro i hi P hp small
  by_cases h : ∃ j ∈ V, P j
  · obtain ⟨j,hj,pj⟩ := h
    obtain ⟨a,ha,c,hc,f⟩ := old j hj P pj small
    exact ⟨a,Finset.mem_insert_of_mem ha,c,Finset.mem_insert_of_mem hc,f⟩
  · push Not at h
    simp only [Finset.mem_insert] at hi
    refine ⟨l,?_,r,?_,lr,edge,?_⟩ <;> try simp only [Finset.mem_insert]
    all_goals grind

end Chains

open OMA.S_oeis_a381003
namespace Chains

lemma recEq {b : ℕ → ℕ} (v : Valid b) {i : ℕ} (p : 0 < i) :
    b i + b (i-b i) = b (i+b i) := by
  have h := (v.2 i p).2
  unfold shiftVal at h
  split at h
  · exact h
  · rw [Nat.sub_eq_zero_of_le (by omega : i ≤ b i),v.1]
    exact h

lemma Good.fill {b : ℕ → ℕ} {B s : ℕ} {V : Finset ℕ}
    (a : Good b B s V) (v : Valid b) {i x : ℕ} (hi : i ∈ V) (p : 0 < i)
    (new : x ∉ V) (side : (i-b i ∈ V ∧ x = i+b i) ∨ (i+b i ∈ V ∧ x = i-b i)) :
    Good b B s (insert x V) := by
  have center := a.label i hi
  have eq := recEq v p
  have z := v.1
  unfold close at center
  refine ⟨Finset.mem_insert_of_mem a.zero,?_,?_,(consume hi p new side).trans a.few⟩
  · intro u hu
    rcases Finset.mem_insert.mp hu with rfl|old
    · rcases side with ⟨left,rfl⟩|⟨right,rfl⟩
      · have h := a.label _ left
        unfold close at *
        by_cases l : i ≤ b i
        · rw [Nat.sub_eq_zero_of_le l,z] at eq
          omega
        omega
      · have nz : i-b i ≠ 0 := fun e => new (e.symm ▸ a.zero)
        have h := a.label _ right
        unfold close at *
        omega
    · exact a.label u old
  · apply path a.walk (by omega) _ side
    unfold Nat.dist
    omega

def Closed (b : ℕ → ℕ) (V : Finset ℕ) :=
  ∀ i ∈ V, 0 < i → (i-b i ∈ V ↔ i+b i ∈ V)

theorem closure {b : ℕ → ℕ} {B s : ℕ} {S : Finset ℕ} (v : Valid b)
    (start : Good b B s S) : ∃ V, S ⊆ V ∧ Good b B s V ∧ Closed b V := by
  classical
  let tables := (Finset.range (cap B s+1)).powerset.filter (fun U => S ⊆ U ∧ Good b B s U)
  have ok {U} (sub : S ⊆ U) (g : Good b B s U) : U ∈ tables :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun i hi =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (g.le v i hi)),sub,g⟩
  obtain ⟨V,hV,maximal⟩ := Finset.exists_max_image tables Finset.card
    ⟨S,ok (Finset.Subset.refl _) start⟩
  obtain ⟨sub,g⟩ := (Finset.mem_filter.mp hV).2
  refine ⟨V,sub,g,?_⟩
  intro i hi p
  have force (x) (side : (i-b i ∈ V ∧ x = i+b i) ∨ (i+b i ∈ V ∧ x = i-b i)) : x ∈ V := by
    by_contra new
    have le := maximal _ (ok (sub.trans (Finset.subset_insert _ _)) (g.fill v hi p new side))
    rw [Finset.card_insert_of_notMem new] at le
    omega
  exact ⟨fun h => force _ (.inl ⟨h,rfl⟩),fun h => force _ (.inr ⟨h,rfl⟩)⟩

end Chains

open OMA.S_oeis_a381003
namespace Chains

def radius (B s : ℕ) := 2*cap B s+B

theorem finiteWitness {b : ℕ → ℕ} (v : Valid b) {B : ℕ} {S : Finset ℕ}
    (z : 0 ∈ S) (small : ∀ i ∈ S, i ≤ B) (lab : ∀ i ∈ S, close i (2*b i) B) :
    ∃ f, Safe (radius B S.card) f ∧ ∀ i ∈ S, f i = b i := by
  have start : Good b B S.card S := by
    refine ⟨z,lab,?_,Finset.card_le_card (Finset.filter_subset _ S)⟩
    intro i hi P pi missing
    exact (missing i (small i hi) pi).elim
  obtain ⟨V,sub,g,c⟩ := closure v start
  let f := fun i => if i ∈ V then b i else 0
  have eq (i) (hi : i ∈ V) : f i = b i := if_pos hi
  refine ⟨f,⟨(eq 0 g.zero).trans v.1,?_⟩,fun i hi => eq i (sub hi)⟩
  intro i _ p
  have hi : i ∈ V := by by_contra nh; simp [f,nh] at p
  rw [eq i hi] at p ⊢
  have iz : 0 < i := by by_contra! q; rw [Nat.eq_zero_of_le_zero q,v.1] at p; omega
  constructor
  · have m := g.le v i hi
    have l := (g.label i hi).2
    unfold radius
    omega
  · by_cases h : i-b i ∈ V
    · left
      rw [eq _ h,eq _ ((c i hi iz).mp h)]
      exact ⟨or_iff_not_imp_left.mpr (fun u => (v.2 _ (by omega : 1 ≤ i-b i)).1),
        (recEq v iz).symm⟩
    · right
      have lt : b i < i := by
        by_contra! q
        rw [Nat.sub_eq_zero_of_le q] at h
        exact h g.zero
      exact ⟨lt,if_neg h,if_neg (mt (c i hi iz).mpr h)⟩

theorem finite_iff {S : Finset ℕ} {w : ℕ → ℕ} {B : ℕ}
    (z : 0 ∈ S) (small : ∀ i ∈ S, i ≤ B) (lab : ∀ i ∈ S, close i (2*w i) B)
    (pos : ∀ i ∈ S, 0 < i → 0 < w i) :
    (∃ b, Valid b ∧ ∀ i ∈ S, b i = w i) ↔
    (∃ f, Safe (radius B S.card) f ∧ ∀ i ∈ S, f i = w i) := by
  constructor
  · rintro ⟨b,v,e⟩
    obtain ⟨f,h,q⟩ := finiteWitness v z small (fun i hi => by rw [e i hi]; exact lab i hi)
    exact ⟨f,h,fun i hi => (q i hi).trans (e i hi)⟩
  · rintro ⟨f,h,q⟩
    obtain ⟨b,v,e⟩ := extendSafe h
    refine ⟨b,v,fun i hi => Eq.trans ?_ (q i hi)⟩
    rcases Nat.eq_zero_or_pos i with rfl|p
    · exact v.1.trans h.1.symm
    · have := small i hi
      exact e i (by unfold radius;omega) (by rw [q i hi];exact pos i hi p)

end Chains

open Chains OMA.S_oeis_a381003

theorem OMA.solution : OMA.R_oeis_a381003_R2.H1 := by
  unfold OMA.R_oeis_a381003_R2.H1
  intro rad saf n w h
  have z : 0 ∈ Finset.range (n+1) := Finset.mem_range.mpr (Nat.zero_lt_succ _)
  have le (i) (hi : i ∈ Finset.range (n+1)) : i ≤ n :=
    Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have lab (i) (hi : i ∈ Finset.range (n+1)) : close i (2*w i) n := by
    have a := le i hi
    have b := (h i a).1
    unfold close
    omega
  have e := finite_iff z le lab (fun i hi => (h i (le i hi)).2)
  simp only [Finset.card_range, Finset.mem_range, Nat.lt_succ_iff] at e
  exact e
