import OMAStatements.S_mo_95395

namespace OMADisproof95395

open MvPolynomial

def beqInt : ℤ → ℤ → Bool
  | .ofNat a, .ofNat b => Nat.beq a b
  | .negSucc a, .negSucc b => Nat.beq a b
  | _, _ => false

lemma beqInt_eq_true (x y : ℤ) (h : beqInt x y = true) : x = y := by
  cases x <;> cases y <;> simp [beqInt] at h ⊢ <;> exact h

inductive Bst where
  | leaf : Bst
  | node : ℕ → ℤ → Bst → Bst → Bst

def bstLookup (t : Bst) (k : ℕ) : Option ℤ :=
  match t with
  | .leaf => none
  | .node k' v l r =>
    match Nat.blt k k' with
    | true => bstLookup l k
    | false => match Nat.beq k k' with
      | true => some v
      | false => bstLookup r k

def bstAll (P : ℕ → ℤ → Bool) : Bst → Bool
  | .leaf => true
  | .node k v l r => P k v && bstAll P l && bstAll P r

lemma bstLookup_of_all {P : ℕ → ℤ → Bool} {t : Bst} (hall : bstAll P t = true)
    {k : ℕ} {v : ℤ} (h : bstLookup t k = some v) : P k v = true := by
  induction t with
  | leaf => simp [bstLookup] at h
  | node k' v' l r ihl ihr =>
    simp only [bstAll, Bool.and_eq_true] at hall
    simp only [bstLookup] at h
    cases h1 : Nat.blt k k' <;> simp only [h1] at h
    · cases h2 : Nat.beq k k' <;> simp only [h2] at h
      · exact ihr hall.2 h
      · have hk : k = k' := Nat.eq_of_beq_eq_true h2
        have hv : v' = v := Option.some.inj h
        subst hk; subst hv; exact hall.1.1
    · exact ihl hall.1.2 h

def pack5 (a b c d e : ℕ) : ℕ :=
  Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul a 1296) b) 1296) c) 1296) d) 1296) e

def minN (x y : ℕ) : ℕ := match Nat.ble x y with | true => x | false => y
def maxN (x y : ℕ) : ℕ := match Nat.ble x y with | true => y | false => x

lemma minN_eq (x y : ℕ) : minN x y = min x y := by
  unfold minN; cases h : Nat.ble x y
  · have hlt : y < x := by
      by_contra hle
      have hle' : x ≤ y := Nat.le_of_not_lt hle
      rw [Nat.ble_eq.mpr hle'] at h
      exact Bool.noConfusion h
    exact (min_eq_right hlt.le).symm
  · exact (min_eq_left (Nat.ble_eq.mp h)).symm

lemma maxN_eq (x y : ℕ) : maxN x y = max x y := by
  unfold maxN; cases h : Nat.ble x y
  · have hlt : y < x := by
      by_contra hle
      have hle' : x ≤ y := Nat.le_of_not_lt hle
      rw [Nat.ble_eq.mpr hle'] at h
      exact Bool.noConfusion h
    exact (max_eq_left hlt.le).symm
  · exact (max_eq_right (Nat.ble_eq.mp h)).symm

def sort5Net (a b c d e : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  let a1 := minN a b; let b1 := maxN a b
  let c1 := minN c d; let d1 := maxN c d
  let a2 := minN a1 c1; let c2 := maxN a1 c1
  let b2 := minN b1 d1; let d2 := maxN b1 d1
  let b3 := minN b2 c2; let c3 := maxN b2 c2
  let d4 := minN d2 e; let e4 := maxN d2 e
  let c4 := minN c3 d4; let d5 := maxN c3 d4
  let b4 := minN b3 c4; let c5 := maxN b3 c4
  let a4 := minN a2 b4; let b5 := maxN a2 b4
  (a4, b5, c5, d5, e4)

lemma sort5Net_spec (a b c d e : ℕ) :
    let r := sort5Net a b c d e
    (r.1 ≤ r.2.1 ∧ r.2.1 ≤ r.2.2.1 ∧ r.2.2.1 ≤ r.2.2.2.1 ∧ r.2.2.2.1 ≤ r.2.2.2.2) ∧
    ({r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2} : Multiset ℕ) = {a, b, c, d, e} := by
  dsimp only [sort5Net]
  simp only [minN_eq, maxN_eq]
  set a1 := min a b; set b1 := max a b
  set c1 := min c d; set d1 := max c d
  set a2 := min a1 c1; set c2 := max a1 c1
  set b2 := min b1 d1; set d2 := max b1 d1
  set b3 := min b2 c2; set c3 := max b2 c2
  set d4 := min d2 e; set e4 := max d2 e
  set c4 := min c3 d4; set d5 := max c3 d4
  set b4 := min b3 c4; set c5 := max b3 c4
  set a4 := min a2 b4; set b5 := max a2 b4
  constructor
  · have h_ab : a1 ≤ b1 := min_le_max
    have h_cd : c1 ≤ d1 := min_le_max
    have h_a2b2 : a2 ≤ b2 := le_min (le_trans (min_le_left _ _) h_ab) (le_trans (min_le_right _ _) h_cd)
    have h_a2c2 : a2 ≤ c2 := min_le_max
    have h_a2b3 : a2 ≤ b3 := le_min h_a2b2 h_a2c2
    have h_b3c3 : b3 ≤ c3 := min_le_max
    have h_b2d2 : b2 ≤ d2 := min_le_max
    have h_c2d2 : c2 ≤ d2 := max_le (le_trans h_ab (le_max_left _ _)) (le_trans h_cd (le_max_right _ _))
    have h_c3d2 : c3 ≤ d2 := max_le h_b2d2 h_c2d2
    have h_d4e4 : d4 ≤ e4 := min_le_max
    have h_c4d5 : c4 ≤ d5 := min_le_max
    have h_d5e4 : d5 ≤ e4 := max_le (le_trans h_c3d2 (le_max_left _ _)) h_d4e4
    have h_b4c5 : b4 ≤ c5 := min_le_max
    have h_c5d5 : c5 ≤ d5 := max_le (le_trans h_b3c3 (le_max_left _ _)) h_c4d5
    have h_a4b5 : a4 ≤ b5 := min_le_max
    have h_b5c5 : b5 ≤ c5 := max_le (le_trans h_a2b3 (le_max_left _ _)) h_b4c5
    exact ⟨h_a4b5, h_b5c5, h_c5d5, h_d5e4⟩
  · have hstep : ∀ x y (s : Multiset ℕ), min x y ::ₘ max x y ::ₘ s = x ::ₘ y ::ₘ s := by
      intro x y s; rcases le_total x y with h | h
      · rw [min_eq_left h, max_eq_right h]
      · rw [min_eq_right h, max_eq_left h, Multiset.cons_swap]
    change a4 ::ₘ b5 ::ₘ c5 ::ₘ d5 ::ₘ e4 ::ₘ 0 = a ::ₘ b ::ₘ c ::ₘ d ::ₘ e ::ₘ 0
    rw [show a4 ::ₘ b5 ::ₘ c5 ::ₘ d5 ::ₘ e4 ::ₘ 0 = a2 ::ₘ b4 ::ₘ c5 ::ₘ d5 ::ₘ e4 ::ₘ 0 from hstep a2 b4 _]
    rw [show a2 ::ₘ b4 ::ₘ c5 ::ₘ d5 ::ₘ e4 ::ₘ 0 = a2 ::ₘ b3 ::ₘ c4 ::ₘ d5 ::ₘ e4 ::ₘ 0 by
      congr 1; exact hstep b3 c4 _]
    rw [show a2 ::ₘ b3 ::ₘ c4 ::ₘ d5 ::ₘ e4 ::ₘ 0 = a2 ::ₘ b3 ::ₘ c3 ::ₘ d4 ::ₘ e4 ::ₘ 0 by
      congr 2; exact hstep c3 d4 _]
    rw [show a2 ::ₘ b3 ::ₘ c3 ::ₘ d4 ::ₘ e4 ::ₘ 0 = a2 ::ₘ b3 ::ₘ c3 ::ₘ d2 ::ₘ e ::ₘ 0 by
      congr 3; exact hstep d2 e _]
    rw [show a2 ::ₘ b3 ::ₘ c3 ::ₘ d2 ::ₘ e ::ₘ 0 = a2 ::ₘ b2 ::ₘ c2 ::ₘ d2 ::ₘ e ::ₘ 0 by
      congr 1; exact hstep b2 c2 _]
    rw [show a2 ::ₘ b2 ::ₘ c2 ::ₘ d2 ::ₘ e ::ₘ 0 = a2 ::ₘ c2 ::ₘ b2 ::ₘ d2 ::ₘ e ::ₘ 0 by
      congr 1; rw [Multiset.cons_swap]]
    rw [show a2 ::ₘ c2 ::ₘ b2 ::ₘ d2 ::ₘ e ::ₘ 0 = a1 ::ₘ c1 ::ₘ b2 ::ₘ d2 ::ₘ e ::ₘ 0 from hstep a1 c1 _]
    rw [show a1 ::ₘ c1 ::ₘ b2 ::ₘ d2 ::ₘ e ::ₘ 0 = a1 ::ₘ c1 ::ₘ b1 ::ₘ d1 ::ₘ e ::ₘ 0 by
      congr 2; exact hstep b1 d1 _]
    rw [show a1 ::ₘ c1 ::ₘ b1 ::ₘ d1 ::ₘ e ::ₘ 0 = a1 ::ₘ b1 ::ₘ c1 ::ₘ d1 ::ₘ e ::ₘ 0 by
      congr 1; rw [Multiset.cons_swap]]
    rw [show a1 ::ₘ b1 ::ₘ c1 ::ₘ d1 ::ₘ e ::ₘ 0 = a ::ₘ b ::ₘ c1 ::ₘ d1 ::ₘ e ::ₘ 0 from hstep a b _]
    congr 2; exact hstep c d _

lemma sort5Net_eq_of_multiset_eq {a b c d e a' b' c' d' e' : ℕ}
    (hm : ({a, b, c, d, e} : Multiset ℕ) = {a', b', c', d', e'}) :
    sort5Net a b c d e = sort5Net a' b' c' d' e' := by
  have h1 := sort5Net_spec a b c d e
  have h2 := sort5Net_spec a' b' c' d' e'
  set r1 := sort5Net a b c d e
  set r2 := sort5Net a' b' c' d' e'
  have hperm : [r1.1, r1.2.1, r1.2.2.1, r1.2.2.2.1, r1.2.2.2.2].Perm
      [r2.1, r2.2.1, r2.2.2.1, r2.2.2.2.1, r2.2.2.2.2] := by
    rw [← Multiset.coe_eq_coe]
    change ({r1.1, r1.2.1, r1.2.2.1, r1.2.2.2.1, r1.2.2.2.2} : Multiset ℕ) =
      {r2.1, r2.2.1, r2.2.2.1, r2.2.2.2.1, r2.2.2.2.2}
    rw [h1.2, h2.2, hm]
  have hs1 : [r1.1, r1.2.1, r1.2.2.1, r1.2.2.2.1, r1.2.2.2.2].Pairwise (· ≤ ·) := by
    rcases h1.1 with ⟨h12, h23, h34, h45⟩
    simp [List.pairwise_cons]; omega
  have hs2 : [r2.1, r2.2.1, r2.2.2.1, r2.2.2.2.1, r2.2.2.2.2].Pairwise (· ≤ ·) := by
    rcases h2.1 with ⟨h12, h23, h34, h45⟩
    simp [List.pairwise_cons]; omega
  have heq := List.Perm.eq_of_pairwise (fun _ _ _ _ => le_antisymm) hs1 hs2 hperm
  simp only [List.cons.injEq, and_true] at heq
  rcases r1 with ⟨x1, x2, x3, x4, x5⟩
  rcases r2 with ⟨y1, y2, y3, y4, y5⟩
  rcases heq with ⟨rfl, rfl, rfl, rfl, rfl⟩; rfl

lemma sort5Net_lt_of_lt {a b c d e M : ℕ} (ha : a < M) (hb : b < M) (hc : c < M)
    (hd : d < M) (he : e < M) :
    let r := sort5Net a b c d e
    r.1 < M ∧ r.2.1 < M ∧ r.2.2.1 < M ∧ r.2.2.2.1 < M ∧ r.2.2.2.2 < M := by
  have hmem : ∀ x ∈ ({(sort5Net a b c d e).1, (sort5Net a b c d e).2.1, (sort5Net a b c d e).2.2.1,
      (sort5Net a b c d e).2.2.2.1, (sort5Net a b c d e).2.2.2.2} : Multiset ℕ), x < M := by
    intro x hx
    rw [(sort5Net_spec a b c d e).2] at hx
    simp at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
  refine ⟨hmem _ (by simp), hmem _ (by simp), hmem _ (by simp), hmem _ (by simp), hmem _ (by simp)⟩

def sort5Key (a b c d e : ℕ) : ℕ :=
  let r := sort5Net a b c d e
  pack5 r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2

def unpack5 (k : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  let e := Nat.mod k 1296; let k1 := Nat.div k 1296
  let d := Nat.mod k1 1296; let k2 := Nat.div k1 1296
  let c := Nat.mod k2 1296; let k3 := Nat.div k2 1296
  let b := Nat.mod k3 1296; let a := Nat.div k3 1296
  (a, b, c, d, e)

lemma unpack5_pack5 (a b c d e : ℕ) (_ha : a < 1296) (hb : b < 1296) (hc : c < 1296)
    (hd : d < 1296) (he : e < 1296) : unpack5 (pack5 a b c d e) = (a, b, c, d, e) := by
  change (((((a * 1296 + b) * 1296 + c) * 1296 + d) * 1296 + e) / 1296 / 1296 / 1296 / 1296,
    ((((a * 1296 + b) * 1296 + c) * 1296 + d) * 1296 + e) / 1296 / 1296 / 1296 % 1296,
    ((((a * 1296 + b) * 1296 + c) * 1296 + d) * 1296 + e) / 1296 / 1296 % 1296,
    ((((a * 1296 + b) * 1296 + c) * 1296 + d) * 1296 + e) / 1296 % 1296,
    ((((a * 1296 + b) * 1296 + c) * 1296 + d) * 1296 + e) % 1296) = (a, b, c, d, e)
  ext <;> dsimp <;> omega

def wTree : Bst := Bst.node 847433096690040 (-160) (Bst.node 424278099099540 (-1024) (Bst.node 339633918009540 (-512) (Bst.node 325462821458040 160 (Bst.node 311759976419640 1920 (Bst.node 311368458163140 768 (Bst.node 311041890424440 960 (Bst.node 310976637342840 (-640) (Bst.node 310976335245240 1600 (Bst.leaf) (Bst.leaf)) (Bst.node 311041588326840 (-2400) (Bst.leaf) (Bst.leaf))) (Bst.node 311107193855640 (-3840) (Bst.node 311106841408440 9600 (Bst.leaf) (Bst.leaf)) (Bst.node 311368155832440 (-320) (Bst.leaf) (Bst.leaf)))) (Bst.node 311498661995640 (-1920) (Bst.node 311433459263640 (-320) (Bst.node 311433408914040 480 (Bst.leaf) (Bst.leaf)) (Bst.node 311433711244740 (-512) (Bst.leaf) (Bst.leaf))) (Bst.node 311499014675940 768 (Bst.node 311498712345240 480 (Bst.leaf) (Bst.leaf)) (Bst.leaf)))) (Bst.node 325071302968440 320 (Bst.node 311825280083940 288 (Bst.node 311825229501240 (-480) (Bst.node 311759976652740 (-192) (Bst.leaf) (Bst.leaf)) (Bst.node 311825229734340 (-192) (Bst.leaf) (Bst.leaf))) (Bst.node 325071000870840 (-800) (Bst.node 311890583553990 (-1152) (Bst.leaf) (Bst.leaf)) (Bst.leaf))) (Bst.node 325147431563640 (-480) (Bst.node 325136556050040 (-480) (Bst.node 325136253952440 1200 (Bst.leaf) (Bst.leaf)) (Bst.node 325147129466040 1200 (Bst.leaf) (Bst.leaf))) (Bst.node 325212734994840 1920 (Bst.node 325212382547640 (-4800) (Bst.leaf) (Bst.leaf)) (Bst.leaf))))) (Bst.node 325919895359940 96 (Bst.node 325604203134840 960 (Bst.node 325528376870340 256 (Bst.node 325528074539640 (-240) (Bst.node 325463123788740 (-384) (Bst.leaf) (Bst.leaf)) (Bst.node 325528124889240 160 (Bst.leaf) (Bst.leaf))) (Bst.node 325539008794440 160 (Bst.node 325538950053240 (-240) (Bst.leaf) (Bst.leaf)) (Bst.node 325539252383940 256 (Bst.leaf) (Bst.leaf)))) (Bst.node 325854642045240 (-960) (Bst.node 325604261876040 (-240) (Bst.node 325604253484440 (-240) (Bst.leaf) (Bst.leaf)) (Bst.node 325604555815140 (-384) (Bst.leaf) (Bst.leaf))) (Bst.node 325919895126840 240 (Bst.node 325854642278340 96 (Bst.leaf) (Bst.leaf)) (Bst.leaf)))) (Bst.node 339242097189240 960 (Bst.node 339165666496440 1600 (Bst.node 325930829614740 (-144) (Bst.node 325919945709540 (-144) (Bst.leaf) (Bst.leaf)) (Bst.node 325996133084790 576 (Bst.leaf) (Bst.leaf))) (Bst.node 339241795091640 (-2400) (Bst.node 339165968594040 (-640) (Bst.leaf) (Bst.leaf)) (Bst.leaf))) (Bst.node 339557789414340 768 (Bst.node 339318284525640 (-3840) (Bst.node 339317923686840 9600 (Bst.leaf) (Bst.leaf)) (Bst.node 339557487083640 (-320) (Bst.leaf) (Bst.leaf))) (Bst.node 339633674420040 (-320) (Bst.node 339633615678840 480 (Bst.leaf) (Bst.leaf)) (Bst.leaf)))))) (Bst.node 410237500319640 (-960) (Bst.node 409769853234840 3840 (Bst.node 340025495240340 288 (Bst.node 339949307670840 1920 (Bst.node 339709803015240 480 (Bst.node 339709744274040 (-1920) (Bst.leaf) (Bst.leaf)) (Bst.node 339710105345940 768 (Bst.leaf) (Bst.leaf))) (Bst.node 340025436266040 (-480) (Bst.node 339949307903940 (-192) (Bst.leaf) (Bst.leaf)) (Bst.node 340025436499140 (-192) (Bst.leaf) (Bst.leaf)))) (Bst.node 409715123219640 (-3200) (Bst.node 409704247706040 1600 (Bst.node 340101682622065 (-1152) (Bst.leaf) (Bst.leaf)) (Bst.node 409704549803640 (-640) (Bst.leaf) (Bst.leaf))) (Bst.node 409769500787640 (-9600) (Bst.node 409715425317240 1280 (Bst.leaf) (Bst.leaf)) (Bst.leaf)))) (Bst.node 410161321374840 1920 (Bst.node 410096370623940 512 (Bst.node 409780728748440 (-1920) (Bst.node 409780376301240 4800 (Bst.leaf) (Bst.leaf)) (Bst.node 410096068293240 (-320) (Bst.leaf) (Bst.leaf))) (Bst.node 410107246137540 (-1024) (Bst.node 410106943806840 640 (Bst.leaf) (Bst.leaf)) (Bst.leaf))) (Bst.node 410172247238040 640 (Bst.node 410161674055140 (-1024) (Bst.node 410161371724440 (-320) (Bst.leaf) (Bst.leaf)) (Bst.node 410172196888440 (-960) (Bst.leaf) (Bst.leaf))) (Bst.node 410172549568740 512 (Bst.node 410172255629640 (-320) (Bst.leaf) (Bst.leaf)) (Bst.leaf))))) (Bst.node 423875041926840 4800 (Bst.node 410553242933190 1152 (Bst.node 410498764394040 (-1920) (Bst.node 410487888880440 960 (Bst.node 410237508711240 1920 (Bst.leaf) (Bst.leaf)) (Bst.node 410487939463140 (-192) (Bst.leaf) (Bst.leaf))) (Bst.node 410553192544740 (-192) (Bst.node 410498823368340 384 (Bst.leaf) (Bst.leaf)) (Bst.leaf))) (Bst.node 423799215429240 1280 (Bst.node 410564126838390 (-576) (Bst.node 410564076449940 384 (Bst.leaf) (Bst.leaf)) (Bst.node 423798913331640 (-3200) (Bst.leaf) (Bst.leaf))) (Bst.node 423810090942840 (-640) (Bst.node 423809788845240 1600 (Bst.leaf) (Bst.leaf)) (Bst.leaf)))) (Bst.node 424201911763140 512 (Bst.node 424190733918840 640 (Bst.node 423885917440440 (-9600) (Bst.node 423875394374040 (-1920) (Bst.leaf) (Bst.leaf)) (Bst.node 423886278279240 3840 (Bst.leaf) (Bst.leaf))) (Bst.node 424201609432440 (-320) (Bst.node 424191036249540 (-1024) (Bst.leaf) (Bst.leaf)) (Bst.leaf))) (Bst.node 424267215194340 512 (Bst.node 424266912863640 (-320) (Bst.node 424266862514040 (-960) (Bst.leaf) (Bst.leaf)) (Bst.node 424266921255240 640 (Bst.leaf) (Bst.leaf))) (Bst.node 424277796768840 (-320) (Bst.node 424277738027640 1920 (Bst.leaf) (Bst.leaf)) (Bst.leaf))))))) (Bst.node 819167939174340 (-160) (Bst.node 509215851690840 (-4800) (Bst.node 508453911194040 16000 (Bst.node 424658742075540 (-192) (Bst.node 424582605088740 384 (Bst.node 424343049850440 (-960) (Bst.node 424343041458840 1920 (Bst.leaf) (Bst.leaf)) (Bst.node 424582554506040 (-1920) (Bst.leaf) (Bst.leaf))) (Bst.node 424593488993940 (-192) (Bst.node 424593430019640 960 (Bst.leaf) (Bst.leaf)) (Bst.node 424658733683940 384 (Bst.leaf) (Bst.leaf)))) (Bst.node 508432512614040 (-6400) (Bst.node 424669676375665 1152 (Bst.node 424658792463990 (-576) (Bst.leaf) (Bst.leaf)) (Bst.node 508432160166840 16000 (Bst.leaf) (Bst.leaf))) (Bst.node 508443388127640 3200 (Bst.node 508443035680440 (-8000) (Bst.leaf) (Bst.leaf)) (Bst.leaf)))) (Bst.node 508846092853140 2560 (Bst.node 508834856267640 1600 (Bst.node 508823980754040 (-3200) (Bst.node 508454272032840 (-6400) (Bst.leaf) (Bst.leaf)) (Bst.node 508824333434340 2560 (Bst.leaf) (Bst.leaf))) (Bst.node 508845731781240 (-3200) (Bst.node 508835208947940 (-1280) (Bst.leaf) (Bst.leaf)) (Bst.leaf))) (Bst.node 508911043604040 1600 (Bst.node 508900168090440 (-3200) (Bst.node 508900159698840 1600 (Bst.leaf) (Bst.leaf)) (Bst.node 508911035212440 (-3200) (Bst.leaf) (Bst.leaf))) (Bst.node 509215801574340 (-11520) (Bst.node 509215801341240 19200 (Bst.leaf) (Bst.leaf)) (Bst.leaf))))) (Bst.node 509302923210865 3840 (Bst.node 509226735829140 (-2880) (Bst.node 509226677087940 5760 (Bst.node 509215902312390 (-13440) (Bst.node 509215851923940 5760 (Bst.leaf) (Bst.leaf)) (Bst.node 509226676854840 (-9600) (Bst.leaf) (Bst.leaf))) (Bst.node 509226727437540 (-2880) (Bst.node 509226727204440 2400 (Bst.leaf) (Bst.leaf)) (Bst.leaf))) (Bst.node 509237670129265 (-13440) (Bst.node 509237611109640 (-4800) (Bst.node 509226786217590 6720 (Bst.leaf) (Bst.leaf)) (Bst.node 509237611342740 5760 (Bst.leaf) (Bst.leaf))) (Bst.node 509292039299190 (-1920) (Bst.node 509292030907590 3840 (Bst.leaf) (Bst.leaf)) (Bst.leaf)))) (Bst.node 818841673766340 (-576) (Bst.node 818841069338040 400 (Bst.node 818776118354040 (-200) (Bst.node 818775816256440 (-400) (Bst.leaf) (Bst.leaf)) (Bst.node 818776420684740 576 (Bst.leaf) (Bst.leaf))) (Bst.node 818841421785240 (-280) (Bst.node 818841371435640 440 (Bst.leaf) (Bst.leaf)) (Bst.leaf))) (Bst.node 818906977197540 1152 (Bst.node 818906624517240 (-2320) (Bst.node 818906322419640 (-800) (Bst.leaf) (Bst.leaf)) (Bst.node 818906674866840 560 (Bst.leaf) (Bst.leaf))) (Bst.node 819167938941240 200 (Bst.node 819167636843640 240 (Bst.leaf) (Bst.leaf)) (Bst.leaf)))))) (Bst.node 833262604566840 (-100) (Bst.node 832935734963640 (-200) (Bst.node 819298495687140 (-480) (Bst.node 819233242605540 256 (Bst.node 819233192022840 (-100) (Bst.node 819232889925240 (-160) (Bst.leaf) (Bst.leaf)) (Bst.node 819233192255940 (-96) (Bst.leaf) (Bst.leaf))) (Bst.node 819298445337540 1248 (Bst.node 819298445104440 (-100) (Bst.leaf) (Bst.leaf)) (Bst.node 819298495454040 200 (Bst.leaf) (Bst.leaf)))) (Bst.node 832870481882040 200 (Bst.node 819559759761540 (-384) (Bst.node 819298546075590 192 (Bst.leaf) (Bst.leaf)) (Bst.node 819625012843140 96 (Bst.leaf) (Bst.leaf))) (Bst.node 832871086310340 (-288) (Bst.node 832870783979640 100 (Bst.leaf) (Bst.leaf)) (Bst.leaf)))) (Bst.node 832947214905540 288 (Bst.node 832946610477240 (-200) (Bst.node 832936087410840 140 (Bst.node 832936037061240 (-220) (Bst.leaf) (Bst.leaf)) (Bst.node 832936339391940 288 (Bst.leaf) (Bst.leaf))) (Bst.node 832946971316040 140 (Bst.node 832946912574840 (-220) (Bst.leaf) (Bst.leaf)) (Bst.leaf))) (Bst.node 833012224397640 (-280) (Bst.node 833012165656440 1160 (Bst.node 833011863558840 400 (Bst.leaf) (Bst.leaf)) (Bst.node 833012216006040 (-280) (Bst.leaf) (Bst.leaf))) (Bst.node 833262302469240 (-120) (Bst.node 833012518336740 (-576) (Bst.leaf) (Bst.leaf)) (Bst.leaf))))) (Bst.node 833404095606390 (-96) (Bst.node 833338733395140 48 (Bst.node 833327857881540 48 (Bst.node 833327555550840 80 (Bst.node 833262604799940 80 (Bst.leaf) (Bst.leaf)) (Bst.node 833327857648440 50 (Bst.leaf) (Bst.leaf))) (Bst.node 833338733162040 50 (Bst.node 833327908231140 (-128) (Bst.leaf) (Bst.leaf)) (Bst.leaf))) (Bst.node 833404036593240 (-100) (Bst.node 833403986243640 50 (Bst.node 833338792136340 (-128) (Bst.leaf) (Bst.leaf)) (Bst.node 833403986476740 (-624) (Bst.leaf) (Bst.leaf))) (Bst.node 833404045217940 240 (Bst.node 833404036826340 240 (Bst.leaf) (Bst.leaf)) (Bst.leaf)))) (Bst.node 847117404698040 (-800) (Bst.node 847041578200440 440 (Bst.node 833719678468740 (-48) (Bst.node 833654425387140 192 (Bst.leaf) (Bst.leaf)) (Bst.node 847041276102840 400 (Bst.leaf) (Bst.leaf))) (Bst.node 847041880531140 (-576) (Bst.node 847041636941640 (-280) (Bst.leaf) (Bst.leaf)) (Bst.leaf))) (Bst.node 847356968094840 240 (Bst.node 847117765536840 560 (Bst.node 847117706795640 (-2320) (Bst.leaf) (Bst.leaf)) (Bst.node 847118067867540 1152 (Bst.leaf) (Bst.leaf))) (Bst.node 847357270425540 (-160) (Bst.node 847357270192440 200 (Bst.leaf) (Bst.leaf)) (Bst.leaf)))))))) (Bst.node 1016699951199240 1080 (Bst.node 931990214930040 (-200) (Bst.node 917906785889940 304 (Bst.node 917579857312440 (-300) (Bst.node 847509645143665 192 (Bst.node 847509527382840 (-100) (Bst.node 847433399020740 (-96) (Bst.node 847433398787640 (-100) (Bst.leaf) (Bst.leaf)) (Bst.node 847433457761940 256 (Bst.leaf) (Bst.leaf))) (Bst.node 847509586124040 200 (Bst.node 847509527615940 1248 (Bst.leaf) (Bst.leaf)) (Bst.node 847509586357140 (-480) (Bst.leaf) (Bst.leaf)))) (Bst.node 917569283896440 1740 (Bst.node 847825219607940 96 (Bst.node 847749091012740 (-384) (Bst.leaf) (Bst.leaf)) (Bst.node 917568981798840 600 (Bst.leaf) (Bst.leaf))) (Bst.node 917569636576740 (-864) (Bst.node 917569334246040 (-420) (Bst.leaf) (Bst.leaf)) (Bst.leaf)))) (Bst.node 917895851402040 75 (Bst.node 917580512090340 432 (Bst.node 917580209759640 210 (Bst.node 917580159410040 (-870) (Bst.leaf) (Bst.leaf)) (Bst.node 917580218151240 210 (Bst.leaf) (Bst.leaf))) (Bst.node 917895599654040 60 (Bst.node 917895549304440 100 (Bst.leaf) (Bst.leaf)) (Bst.leaf))) (Bst.node 917906483559240 (-120) (Bst.node 917895901984740 (-152) (Bst.node 917895851635140 32 (Bst.leaf) (Bst.leaf)) (Bst.node 917906424818040 (-200) (Bst.leaf) (Bst.leaf))) (Bst.node 917906727148740 (-64) (Bst.node 917906726915640 (-150) (Bst.leaf) (Bst.leaf)) (Bst.leaf))))) (Bst.node 918037291820040 600 (Bst.node 917971979997240 150 (Bst.node 917961155066340 256 (Bst.node 917961104483640 (-300) (Bst.node 917960852735640 (-40) (Bst.leaf) (Bst.leaf)) (Bst.node 917961104716740 (-720) (Bst.leaf) (Bst.leaf))) (Bst.node 917971736640840 80 (Bst.node 917961205454790 176 (Bst.leaf) (Bst.leaf)) (Bst.leaf))) (Bst.node 917972089359990 (-88) (Bst.node 917972030579940 (-188) (Bst.node 917971980230340 360 (Bst.leaf) (Bst.leaf)) (Bst.node 917972038971540 (-68) (Bst.leaf) (Bst.leaf))) (Bst.node 918037283661540 396 (Bst.node 918037283428440 (-300) (Bst.leaf) (Bst.leaf)) (Bst.leaf)))) (Bst.node 918298606522465 (-24) (Bst.node 918287672222340 (-147) (Bst.node 918037334049990 (-552) (Bst.node 918037292053140 (-792) (Bst.leaf) (Bst.leaf)) (Bst.node 918037342441590 276 (Bst.leaf) (Bst.leaf))) (Bst.node 918298547735940 294 (Bst.node 918287722610790 12 (Bst.leaf) (Bst.leaf)) (Bst.leaf))) (Bst.node 931685700549240 1740 (Bst.node 918363859604065 6 (Bst.node 918352975692390 (-3) (Bst.leaf) (Bst.leaf)) (Bst.node 931685398451640 600 (Bst.leaf) (Bst.leaf))) (Bst.node 931686061621140 (-864) (Bst.node 931685759290440 (-420) (Bst.leaf) (Bst.leaf)) (Bst.leaf)))))) (Bst.node 932393213361540 (-147) (Bst.node 932066704597140 (-188) (Bst.node 932001392774340 32 (Bst.node 931990567610340 304 (Bst.node 931990517027640 (-150) (Bst.node 931990265279640 (-120) (Bst.leaf) (Bst.leaf)) (Bst.node 931990517260740 (-64) (Bst.leaf) (Bst.leaf))) (Bst.node 932001149184840 60 (Bst.node 932001090443640 100 (Bst.leaf) (Bst.leaf)) (Bst.node 932001392541240 75 (Bst.leaf) (Bst.leaf)))) (Bst.node 932066645622840 150 (Bst.node 932066393874840 80 (Bst.node 932001451515540 (-152) (Bst.leaf) (Bst.leaf)) (Bst.node 932066402266440 (-40) (Bst.leaf) (Bst.leaf))) (Bst.node 932066696205540 (-68) (Bst.node 932066645855940 360 (Bst.leaf) (Bst.leaf)) (Bst.leaf)))) (Bst.node 932142824800740 (-792) (Bst.node 932077580110740 256 (Bst.node 932077521136440 (-300) (Bst.node 932066754985590 (-88) (Bst.leaf) (Bst.leaf)) (Bst.node 932077521369540 (-720) (Bst.leaf) (Bst.leaf))) (Bst.node 932142824567640 600 (Bst.node 932077638897265 176 (Bst.leaf) (Bst.leaf)) (Bst.leaf))) (Bst.node 932142891978865 (-552) (Bst.node 932142833192340 396 (Bst.node 932142832959240 (-300) (Bst.leaf) (Bst.leaf)) (Bst.node 932142883580790 276 (Bst.leaf) (Bst.leaf))) (Bst.node 932382388236390 (-24) (Bst.node 932382337847940 294 (Bst.leaf) (Bst.leaf)) (Bst.leaf))))) (Bst.node 1016634639376440 240 (Bst.node 1016623764095940 1760 (Bst.node 1016623461765240 320 (Bst.node 932458516831590 6 (Bst.node 932393272148065 12 (Bst.leaf) (Bst.leaf)) (Bst.node 932458525229665 (-3) (Bst.leaf) (Bst.leaf))) (Bst.node 1016623763862840 (-480) (Bst.node 1016623512114840 160 (Bst.leaf) (Bst.leaf)) (Bst.leaf))) (Bst.node 1016634337278840 (-160) (Bst.node 1016623814445540 (-752) (Bst.node 1016623814212440 540 (Bst.leaf) (Bst.leaf)) (Bst.node 1016623864833990 288 (Bst.leaf) (Bst.leaf))) (Bst.node 1016634396020040 (-80) (Bst.node 1016634387628440 (-80) (Bst.leaf) (Bst.leaf)) (Bst.leaf)))) (Bst.node 1016645514890040 (-480) (Bst.node 1016634698350740 376 (Bst.node 1016634689726040 (-270) (Bst.node 1016634639609540 (-880) (Bst.leaf) (Bst.leaf)) (Bst.node 1016634689959140 376 (Bst.leaf) (Bst.leaf))) (Bst.node 1016645271533640 160 (Bst.node 1016634748739190 (-144) (Bst.leaf) (Bst.leaf)) (Bst.leaf))) (Bst.node 1016645632650865 288 (Bst.node 1016645573631240 540 (Bst.node 1016645515123140 1760 (Bst.leaf) (Bst.leaf)) (Bst.node 1016645573864340 (-752) (Bst.leaf) (Bst.leaf))) (Bst.node 1016699943040740 160 (Bst.node 1016699942807640 (-540) (Bst.leaf) (Bst.leaf)) (Bst.leaf))))))) (Bst.node 1341203819973990 (-192) (Bst.node 1327032723383640 (-300) (Bst.node 1017015584683140 120 (Bst.node 1016710877334390 320 (Bst.node 1016710818321240 1080 (Bst.node 1016699993429190 (-640) (Bst.node 1016699951432340 (-320) (Bst.leaf) (Bst.leaf)) (Bst.node 1016700001820790 320 (Bst.leaf) (Bst.leaf))) (Bst.node 1016710826712840 (-540) (Bst.node 1016710818554340 (-320) (Bst.leaf) (Bst.leaf)) (Bst.node 1016710826945940 160 (Bst.leaf) (Bst.leaf)))) (Bst.node 1016776130144040 2820 (Bst.node 1016776121752440 (-5640) (Bst.node 1016710885732465 (-640) (Bst.leaf) (Bst.leaf)) (Bst.node 1016776122024390 4128 (Bst.leaf) (Bst.leaf))) (Bst.node 1016776138814065 4128 (Bst.node 1016776130415990 (-2064) (Bst.leaf) (Bst.leaf)) (Bst.leaf)))) (Bst.node 1017037394451540 (-660) (Bst.node 1017026510546340 330 (Bst.node 1017015635071590 24 (Bst.node 1017015635032740 (-660) (Bst.leaf) (Bst.leaf)) (Bst.node 1017026460196740 (-60) (Bst.leaf) (Bst.leaf))) (Bst.node 1017026518983265 (-12) (Bst.node 1017026510585190 (-12) (Bst.leaf) (Bst.leaf)) (Bst.leaf))) (Bst.node 1326967722283140 128 (Bst.node 1326967419952440 (-240) (Bst.node 1017037394496865 24 (Bst.leaf) (Bst.leaf)) (Bst.node 1326967420185540 (-128) (Bst.leaf) (Bst.leaf))) (Bst.node 1327032673267140 (-64) (Bst.node 1327032673034040 360 (Bst.leaf) (Bst.leaf)) (Bst.leaf))))) (Bst.node 1341127338659640 (-180) (Bst.node 1327098278795940 64 (Bst.node 1327098026814840 1800 (Bst.node 1327032975364740 64 (Bst.node 1327032723616740 224 (Bst.leaf) (Bst.leaf)) (Bst.node 1327033025753190 (-512) (Bst.leaf) (Bst.leaf))) (Bst.node 1327098228446340 (-704) (Bst.node 1327098027086790 (-1344) (Bst.leaf) (Bst.leaf)) (Bst.leaf))) (Bst.node 1341062085578040 120 (Bst.node 1327359543103440 1152 (Bst.node 1327098278834790 384 (Bst.leaf) (Bst.leaf)) (Bst.node 1327424796185040 (-192) (Bst.leaf) (Bst.leaf))) (Bst.node 1341062387908740 (-64) (Bst.node 1341062085811140 64 (Bst.leaf) (Bst.leaf)) (Bst.leaf)))) (Bst.node 1341138273147540 (-112) (Bst.node 1341127640990340 (-32) (Bst.node 1341127389009240 150 (Bst.node 1341127338892740 32 (Bst.leaf) (Bst.leaf)) (Bst.node 1341127389242340 (-112) (Bst.leaf) (Bst.leaf))) (Bst.node 1341138272914440 150 (Bst.node 1341127691378790 256 (Bst.leaf) (Bst.leaf)) (Bst.leaf))) (Bst.node 1341203576617590 672 (Bst.node 1341138575290465 256 (Bst.node 1341138516503940 (-32) (Bst.leaf) (Bst.leaf)) (Bst.node 1341203576345640 (-900) (Bst.leaf) (Bst.leaf))) (Bst.node 1341203819935140 (-32) (Bst.node 1341203769585540 352 (Bst.leaf) (Bst.leaf)) (Bst.leaf)))))) (Bst.node 1425837075207265 520 (Bst.node 1355548874354640 1152 (Bst.node 1355233182129540 64 (Bst.node 1355232879798840 360 (Bst.node 1341454208729040 (-576) (Bst.node 1341203828372065 (-192) (Bst.leaf) (Bst.leaf)) (Bst.node 1341519461810640 96 (Bst.leaf) (Bst.leaf))) (Bst.node 1355232938540040 (-300) (Bst.node 1355232880031940 (-64) (Bst.leaf) (Bst.leaf)) (Bst.node 1355232938773140 224 (Bst.leaf) (Bst.leaf)))) (Bst.node 1355309310724740 (-704) (Bst.node 1355309125876440 1800 (Bst.node 1355233240916065 (-512) (Bst.leaf) (Bst.leaf)) (Bst.node 1355309126154865 (-1344) (Bst.leaf) (Bst.leaf))) (Bst.node 1355309369511265 384 (Bst.node 1355309369465940 64 (Bst.leaf) (Bst.leaf)) (Bst.leaf)))) (Bst.node 1425771570371190 (-224) (Bst.node 1425760887825540 384 (Bst.node 1425760686194040 (-600) (Bst.node 1355625002949840 (-192) (Bst.leaf) (Bst.leaf)) (Bst.node 1425760686465990 448 (Bst.leaf) (Bst.leaf))) (Bst.node 1425771570099240 300 (Bst.node 1425760938213990 (-256) (Bst.leaf) (Bst.leaf)) (Bst.leaf))) (Bst.node 1425837066770340 66 (Bst.node 1425771813727590 128 (Bst.node 1425771763339140 (-192) (Bst.leaf) (Bst.leaf)) (Bst.node 1425771822125665 128 (Bst.leaf) (Bst.leaf))) (Bst.node 1425837075161940 (-132) (Bst.node 1425837066809190 (-260) (Bst.leaf) (Bst.leaf)) (Bst.leaf))))) (Bst.node 1439942666696065 130 (Bst.node 1439877304478340 384 (Bst.node 1426098331077840 (-384) (Bst.node 1425837125556865 (-260) (Bst.node 1425837117158790 130 (Bst.leaf) (Bst.leaf)) (Bst.node 1426087455564240 192 (Bst.leaf) (Bst.leaf))) (Bst.node 1439877119908465 448 (Bst.node 1439877119630040 (-600) (Bst.leaf) (Bst.leaf)) (Bst.leaf))) (Bst.node 1439942616301140 66 (Bst.node 1439942607909540 (-132) (Bst.node 1439877363264865 (-256) (Bst.leaf) (Bst.leaf)) (Bst.node 1439942607948390 520 (Bst.leaf) (Bst.leaf))) (Bst.node 1439942666689590 (-260) (Bst.node 1439942616346465 (-260) (Bst.leaf) (Bst.leaf)) (Bst.leaf)))) (Bst.node 1524575913531265 780 (Bst.node 1524575905133190 (-1560) (Bst.node 1440192996703440 192 (Bst.node 1440182121189840 (-384) (Bst.leaf) (Bst.leaf)) (Bst.node 1524575905094340 2352 (Bst.leaf) (Bst.leaf))) (Bst.node 1524575913524790 780 (Bst.node 1524575913485940 (-1176) (Bst.leaf) (Bst.leaf)) (Bst.leaf))) (Bst.node 1524826243538640 384 (Bst.node 1524815368025040 (-768) (Bst.node 1524575921922865 (-1560) (Bst.leaf) (Bst.leaf)) (Bst.node 1524815418374640 480 (Bst.leaf) (Bst.leaf))) (Bst.node 1524837177793440 480 (Bst.node 1524826293888240 (-240) (Bst.leaf) (Bst.leaf)) (Bst.leaf))))))))

def wVal (k : ℕ) : ℤ :=
  match bstLookup wTree k with
  | some v => v
  | none => 0

def all56 : List ℕ := [5, 30, 180, 1080, 10, 25, 40, 60, 145, 150, 220, 240, 360, 865, 870, 900, 15, 20, 75, 90, 110, 120, 435, 450, 540, 650, 660, 720, 45, 55, 115, 225, 235, 255, 270, 325, 330, 655, 685, 690, 50, 80, 85, 230, 290, 300, 440, 445, 470, 480, 505, 510, 260, 265, 295, 475]
def all36 : List ℕ := [180, 1080, 145, 150, 360, 865, 870, 900, 110, 120, 540, 650, 660, 720, 115, 325, 330, 655, 685, 690, 50, 80, 85, 230, 290, 300, 440, 445, 470, 480, 505, 510, 260, 265, 295, 475]

def rank36 (x : ℕ) : ℕ :=
  match x with
  | 180 => 0
  | 1080 => 1
  | 145 => 2
  | 150 => 3
  | 360 => 4
  | 865 => 5
  | 870 => 6
  | 900 => 7
  | 110 => 8
  | 120 => 9
  | 540 => 10
  | 650 => 11
  | 660 => 12
  | 720 => 13
  | 115 => 14
  | 325 => 15
  | 330 => 16
  | 655 => 17
  | 685 => 18
  | 690 => 19
  | 50 => 20
  | 80 => 21
  | 85 => 22
  | 230 => 23
  | 290 => 24
  | 300 => 25
  | 440 => 26
  | 445 => 27
  | 470 => 28
  | 480 => 29
  | 505 => 30
  | 510 => 31
  | 260 => 32
  | 265 => 33
  | 295 => 34
  | 475 => 35
  | _ => 99

def permsOf (e : ℕ) : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  match e with
  | 5 => [(1, 1, 1, 1, 1)]
  | 30 => [(6, 6, 6, 6, 6)]
  | 180 => [(36, 36, 36, 36, 36)]
  | 1080 => [(216, 216, 216, 216, 216)]
  | 10 => [(1, 1, 1, 1, 6), (1, 1, 1, 6, 1), (1, 1, 6, 1, 1), (1, 6, 1, 1, 1), (6, 1, 1, 1, 1)]
  | 25 => [(1, 6, 6, 6, 6), (6, 1, 6, 6, 6), (6, 6, 1, 6, 6), (6, 6, 6, 1, 6), (6, 6, 6, 6, 1)]
  | 40 => [(1, 1, 1, 1, 36), (1, 1, 1, 36, 1), (1, 1, 36, 1, 1), (1, 36, 1, 1, 1), (36, 1, 1, 1, 1)]
  | 60 => [(6, 6, 6, 6, 36), (6, 6, 6, 36, 6), (6, 6, 36, 6, 6), (6, 36, 6, 6, 6), (36, 6, 6, 6, 6)]
  | 145 => [(1, 36, 36, 36, 36), (36, 1, 36, 36, 36), (36, 36, 1, 36, 36), (36, 36, 36, 1, 36), (36, 36, 36, 36, 1)]
  | 150 => [(6, 36, 36, 36, 36), (36, 6, 36, 36, 36), (36, 36, 6, 36, 36), (36, 36, 36, 6, 36), (36, 36, 36, 36, 6)]
  | 220 => [(1, 1, 1, 1, 216), (1, 1, 1, 216, 1), (1, 1, 216, 1, 1), (1, 216, 1, 1, 1), (216, 1, 1, 1, 1)]
  | 240 => [(6, 6, 6, 6, 216), (6, 6, 6, 216, 6), (6, 6, 216, 6, 6), (6, 216, 6, 6, 6), (216, 6, 6, 6, 6)]
  | 360 => [(36, 36, 36, 36, 216), (36, 36, 36, 216, 36), (36, 36, 216, 36, 36), (36, 216, 36, 36, 36), (216, 36, 36, 36, 36)]
  | 865 => [(1, 216, 216, 216, 216), (216, 1, 216, 216, 216), (216, 216, 1, 216, 216), (216, 216, 216, 1, 216), (216, 216, 216, 216, 1)]
  | 870 => [(6, 216, 216, 216, 216), (216, 6, 216, 216, 216), (216, 216, 6, 216, 216), (216, 216, 216, 6, 216), (216, 216, 216, 216, 6)]
  | 900 => [(36, 216, 216, 216, 216), (216, 36, 216, 216, 216), (216, 216, 36, 216, 216), (216, 216, 216, 36, 216), (216, 216, 216, 216, 36)]
  | 15 => [(1, 1, 1, 6, 6), (1, 1, 6, 1, 6), (1, 1, 6, 6, 1), (1, 6, 1, 1, 6), (1, 6, 1, 6, 1), (1, 6, 6, 1, 1), (6, 1, 1, 1, 6), (6, 1, 1, 6, 1), (6, 1, 6, 1, 1), (6, 6, 1, 1, 1)]
  | 20 => [(1, 1, 6, 6, 6), (1, 6, 1, 6, 6), (1, 6, 6, 1, 6), (1, 6, 6, 6, 1), (6, 1, 1, 6, 6), (6, 1, 6, 1, 6), (6, 1, 6, 6, 1), (6, 6, 1, 1, 6), (6, 6, 1, 6, 1), (6, 6, 6, 1, 1)]
  | 75 => [(1, 1, 1, 36, 36), (1, 1, 36, 1, 36), (1, 1, 36, 36, 1), (1, 36, 1, 1, 36), (1, 36, 1, 36, 1), (1, 36, 36, 1, 1), (36, 1, 1, 1, 36), (36, 1, 1, 36, 1), (36, 1, 36, 1, 1), (36, 36, 1, 1, 1)]
  | 90 => [(6, 6, 6, 36, 36), (6, 6, 36, 6, 36), (6, 6, 36, 36, 6), (6, 36, 6, 6, 36), (6, 36, 6, 36, 6), (6, 36, 36, 6, 6), (36, 6, 6, 6, 36), (36, 6, 6, 36, 6), (36, 6, 36, 6, 6), (36, 36, 6, 6, 6)]
  | 110 => [(1, 1, 36, 36, 36), (1, 36, 1, 36, 36), (1, 36, 36, 1, 36), (1, 36, 36, 36, 1), (36, 1, 1, 36, 36), (36, 1, 36, 1, 36), (36, 1, 36, 36, 1), (36, 36, 1, 1, 36), (36, 36, 1, 36, 1), (36, 36, 36, 1, 1)]
  | 120 => [(6, 6, 36, 36, 36), (6, 36, 6, 36, 36), (6, 36, 36, 6, 36), (6, 36, 36, 36, 6), (36, 6, 6, 36, 36), (36, 6, 36, 6, 36), (36, 6, 36, 36, 6), (36, 36, 6, 6, 36), (36, 36, 6, 36, 6), (36, 36, 36, 6, 6)]
  | 435 => [(1, 1, 1, 216, 216), (1, 1, 216, 1, 216), (1, 1, 216, 216, 1), (1, 216, 1, 1, 216), (1, 216, 1, 216, 1), (1, 216, 216, 1, 1), (216, 1, 1, 1, 216), (216, 1, 1, 216, 1), (216, 1, 216, 1, 1), (216, 216, 1, 1, 1)]
  | 450 => [(6, 6, 6, 216, 216), (6, 6, 216, 6, 216), (6, 6, 216, 216, 6), (6, 216, 6, 6, 216), (6, 216, 6, 216, 6), (6, 216, 216, 6, 6), (216, 6, 6, 6, 216), (216, 6, 6, 216, 6), (216, 6, 216, 6, 6), (216, 216, 6, 6, 6)]
  | 540 => [(36, 36, 36, 216, 216), (36, 36, 216, 36, 216), (36, 36, 216, 216, 36), (36, 216, 36, 36, 216), (36, 216, 36, 216, 36), (36, 216, 216, 36, 36), (216, 36, 36, 36, 216), (216, 36, 36, 216, 36), (216, 36, 216, 36, 36), (216, 216, 36, 36, 36)]
  | 650 => [(1, 1, 216, 216, 216), (1, 216, 1, 216, 216), (1, 216, 216, 1, 216), (1, 216, 216, 216, 1), (216, 1, 1, 216, 216), (216, 1, 216, 1, 216), (216, 1, 216, 216, 1), (216, 216, 1, 1, 216), (216, 216, 1, 216, 1), (216, 216, 216, 1, 1)]
  | 660 => [(6, 6, 216, 216, 216), (6, 216, 6, 216, 216), (6, 216, 216, 6, 216), (6, 216, 216, 216, 6), (216, 6, 6, 216, 216), (216, 6, 216, 6, 216), (216, 6, 216, 216, 6), (216, 216, 6, 6, 216), (216, 216, 6, 216, 6), (216, 216, 216, 6, 6)]
  | 720 => [(36, 36, 216, 216, 216), (36, 216, 36, 216, 216), (36, 216, 216, 36, 216), (36, 216, 216, 216, 36), (216, 36, 36, 216, 216), (216, 36, 216, 36, 216), (216, 36, 216, 216, 36), (216, 216, 36, 36, 216), (216, 216, 36, 216, 36), (216, 216, 216, 36, 36)]
  | 45 => [(1, 1, 1, 6, 36), (1, 1, 1, 36, 6), (1, 1, 6, 1, 36), (1, 1, 6, 36, 1), (1, 1, 36, 1, 6), (1, 1, 36, 6, 1), (1, 6, 1, 1, 36), (1, 6, 1, 36, 1), (1, 6, 36, 1, 1), (1, 36, 1, 1, 6), (1, 36, 1, 6, 1), (1, 36, 6, 1, 1), (6, 1, 1, 1, 36), (6, 1, 1, 36, 1), (6, 1, 36, 1, 1), (6, 36, 1, 1, 1), (36, 1, 1, 1, 6), (36, 1, 1, 6, 1), (36, 1, 6, 1, 1), (36, 6, 1, 1, 1)]
  | 55 => [(1, 6, 6, 6, 36), (1, 6, 6, 36, 6), (1, 6, 36, 6, 6), (1, 36, 6, 6, 6), (6, 1, 6, 6, 36), (6, 1, 6, 36, 6), (6, 1, 36, 6, 6), (6, 6, 1, 6, 36), (6, 6, 1, 36, 6), (6, 6, 6, 1, 36), (6, 6, 6, 36, 1), (6, 6, 36, 1, 6), (6, 6, 36, 6, 1), (6, 36, 1, 6, 6), (6, 36, 6, 1, 6), (6, 36, 6, 6, 1), (36, 1, 6, 6, 6), (36, 6, 1, 6, 6), (36, 6, 6, 1, 6), (36, 6, 6, 6, 1)]
  | 115 => [(1, 6, 36, 36, 36), (1, 36, 6, 36, 36), (1, 36, 36, 6, 36), (1, 36, 36, 36, 6), (6, 1, 36, 36, 36), (6, 36, 1, 36, 36), (6, 36, 36, 1, 36), (6, 36, 36, 36, 1), (36, 1, 6, 36, 36), (36, 1, 36, 6, 36), (36, 1, 36, 36, 6), (36, 6, 1, 36, 36), (36, 6, 36, 1, 36), (36, 6, 36, 36, 1), (36, 36, 1, 6, 36), (36, 36, 1, 36, 6), (36, 36, 6, 1, 36), (36, 36, 6, 36, 1), (36, 36, 36, 1, 6), (36, 36, 36, 6, 1)]
  | 225 => [(1, 1, 1, 6, 216), (1, 1, 1, 216, 6), (1, 1, 6, 1, 216), (1, 1, 6, 216, 1), (1, 1, 216, 1, 6), (1, 1, 216, 6, 1), (1, 6, 1, 1, 216), (1, 6, 1, 216, 1), (1, 6, 216, 1, 1), (1, 216, 1, 1, 6), (1, 216, 1, 6, 1), (1, 216, 6, 1, 1), (6, 1, 1, 1, 216), (6, 1, 1, 216, 1), (6, 1, 216, 1, 1), (6, 216, 1, 1, 1), (216, 1, 1, 1, 6), (216, 1, 1, 6, 1), (216, 1, 6, 1, 1), (216, 6, 1, 1, 1)]
  | 235 => [(1, 6, 6, 6, 216), (1, 6, 6, 216, 6), (1, 6, 216, 6, 6), (1, 216, 6, 6, 6), (6, 1, 6, 6, 216), (6, 1, 6, 216, 6), (6, 1, 216, 6, 6), (6, 6, 1, 6, 216), (6, 6, 1, 216, 6), (6, 6, 6, 1, 216), (6, 6, 6, 216, 1), (6, 6, 216, 1, 6), (6, 6, 216, 6, 1), (6, 216, 1, 6, 6), (6, 216, 6, 1, 6), (6, 216, 6, 6, 1), (216, 1, 6, 6, 6), (216, 6, 1, 6, 6), (216, 6, 6, 1, 6), (216, 6, 6, 6, 1)]
  | 255 => [(1, 1, 1, 36, 216), (1, 1, 1, 216, 36), (1, 1, 36, 1, 216), (1, 1, 36, 216, 1), (1, 1, 216, 1, 36), (1, 1, 216, 36, 1), (1, 36, 1, 1, 216), (1, 36, 1, 216, 1), (1, 36, 216, 1, 1), (1, 216, 1, 1, 36), (1, 216, 1, 36, 1), (1, 216, 36, 1, 1), (36, 1, 1, 1, 216), (36, 1, 1, 216, 1), (36, 1, 216, 1, 1), (36, 216, 1, 1, 1), (216, 1, 1, 1, 36), (216, 1, 1, 36, 1), (216, 1, 36, 1, 1), (216, 36, 1, 1, 1)]
  | 270 => [(6, 6, 6, 36, 216), (6, 6, 6, 216, 36), (6, 6, 36, 6, 216), (6, 6, 36, 216, 6), (6, 6, 216, 6, 36), (6, 6, 216, 36, 6), (6, 36, 6, 6, 216), (6, 36, 6, 216, 6), (6, 36, 216, 6, 6), (6, 216, 6, 6, 36), (6, 216, 6, 36, 6), (6, 216, 36, 6, 6), (36, 6, 6, 6, 216), (36, 6, 6, 216, 6), (36, 6, 216, 6, 6), (36, 216, 6, 6, 6), (216, 6, 6, 6, 36), (216, 6, 6, 36, 6), (216, 6, 36, 6, 6), (216, 36, 6, 6, 6)]
  | 325 => [(1, 36, 36, 36, 216), (1, 36, 36, 216, 36), (1, 36, 216, 36, 36), (1, 216, 36, 36, 36), (36, 1, 36, 36, 216), (36, 1, 36, 216, 36), (36, 1, 216, 36, 36), (36, 36, 1, 36, 216), (36, 36, 1, 216, 36), (36, 36, 36, 1, 216), (36, 36, 36, 216, 1), (36, 36, 216, 1, 36), (36, 36, 216, 36, 1), (36, 216, 1, 36, 36), (36, 216, 36, 1, 36), (36, 216, 36, 36, 1), (216, 1, 36, 36, 36), (216, 36, 1, 36, 36), (216, 36, 36, 1, 36), (216, 36, 36, 36, 1)]
  | 330 => [(6, 36, 36, 36, 216), (6, 36, 36, 216, 36), (6, 36, 216, 36, 36), (6, 216, 36, 36, 36), (36, 6, 36, 36, 216), (36, 6, 36, 216, 36), (36, 6, 216, 36, 36), (36, 36, 6, 36, 216), (36, 36, 6, 216, 36), (36, 36, 36, 6, 216), (36, 36, 36, 216, 6), (36, 36, 216, 6, 36), (36, 36, 216, 36, 6), (36, 216, 6, 36, 36), (36, 216, 36, 6, 36), (36, 216, 36, 36, 6), (216, 6, 36, 36, 36), (216, 36, 6, 36, 36), (216, 36, 36, 6, 36), (216, 36, 36, 36, 6)]
  | 655 => [(1, 6, 216, 216, 216), (1, 216, 6, 216, 216), (1, 216, 216, 6, 216), (1, 216, 216, 216, 6), (6, 1, 216, 216, 216), (6, 216, 1, 216, 216), (6, 216, 216, 1, 216), (6, 216, 216, 216, 1), (216, 1, 6, 216, 216), (216, 1, 216, 6, 216), (216, 1, 216, 216, 6), (216, 6, 1, 216, 216), (216, 6, 216, 1, 216), (216, 6, 216, 216, 1), (216, 216, 1, 6, 216), (216, 216, 1, 216, 6), (216, 216, 6, 1, 216), (216, 216, 6, 216, 1), (216, 216, 216, 1, 6), (216, 216, 216, 6, 1)]
  | 685 => [(1, 36, 216, 216, 216), (1, 216, 36, 216, 216), (1, 216, 216, 36, 216), (1, 216, 216, 216, 36), (36, 1, 216, 216, 216), (36, 216, 1, 216, 216), (36, 216, 216, 1, 216), (36, 216, 216, 216, 1), (216, 1, 36, 216, 216), (216, 1, 216, 36, 216), (216, 1, 216, 216, 36), (216, 36, 1, 216, 216), (216, 36, 216, 1, 216), (216, 36, 216, 216, 1), (216, 216, 1, 36, 216), (216, 216, 1, 216, 36), (216, 216, 36, 1, 216), (216, 216, 36, 216, 1), (216, 216, 216, 1, 36), (216, 216, 216, 36, 1)]
  | 690 => [(6, 36, 216, 216, 216), (6, 216, 36, 216, 216), (6, 216, 216, 36, 216), (6, 216, 216, 216, 36), (36, 6, 216, 216, 216), (36, 216, 6, 216, 216), (36, 216, 216, 6, 216), (36, 216, 216, 216, 6), (216, 6, 36, 216, 216), (216, 6, 216, 36, 216), (216, 6, 216, 216, 36), (216, 36, 6, 216, 216), (216, 36, 216, 6, 216), (216, 36, 216, 216, 6), (216, 216, 6, 36, 216), (216, 216, 6, 216, 36), (216, 216, 36, 6, 216), (216, 216, 36, 216, 6), (216, 216, 216, 6, 36), (216, 216, 216, 36, 6)]
  | 50 => [(1, 1, 6, 6, 36), (1, 1, 6, 36, 6), (1, 1, 36, 6, 6), (1, 6, 1, 6, 36), (1, 6, 1, 36, 6), (1, 6, 6, 1, 36), (1, 6, 6, 36, 1), (1, 6, 36, 1, 6), (1, 6, 36, 6, 1), (1, 36, 1, 6, 6), (1, 36, 6, 1, 6), (1, 36, 6, 6, 1), (6, 1, 1, 6, 36), (6, 1, 1, 36, 6), (6, 1, 6, 1, 36), (6, 1, 6, 36, 1), (6, 1, 36, 1, 6), (6, 1, 36, 6, 1), (6, 6, 1, 1, 36), (6, 6, 1, 36, 1), (6, 6, 36, 1, 1), (6, 36, 1, 1, 6), (6, 36, 1, 6, 1), (6, 36, 6, 1, 1), (36, 1, 1, 6, 6), (36, 1, 6, 1, 6), (36, 1, 6, 6, 1), (36, 6, 1, 1, 6), (36, 6, 1, 6, 1), (36, 6, 6, 1, 1)]
  | 80 => [(1, 1, 6, 36, 36), (1, 1, 36, 6, 36), (1, 1, 36, 36, 6), (1, 6, 1, 36, 36), (1, 6, 36, 1, 36), (1, 6, 36, 36, 1), (1, 36, 1, 6, 36), (1, 36, 1, 36, 6), (1, 36, 6, 1, 36), (1, 36, 6, 36, 1), (1, 36, 36, 1, 6), (1, 36, 36, 6, 1), (6, 1, 1, 36, 36), (6, 1, 36, 1, 36), (6, 1, 36, 36, 1), (6, 36, 1, 1, 36), (6, 36, 1, 36, 1), (6, 36, 36, 1, 1), (36, 1, 1, 6, 36), (36, 1, 1, 36, 6), (36, 1, 6, 1, 36), (36, 1, 6, 36, 1), (36, 1, 36, 1, 6), (36, 1, 36, 6, 1), (36, 6, 1, 1, 36), (36, 6, 1, 36, 1), (36, 6, 36, 1, 1), (36, 36, 1, 1, 6), (36, 36, 1, 6, 1), (36, 36, 6, 1, 1)]
  | 85 => [(1, 6, 6, 36, 36), (1, 6, 36, 6, 36), (1, 6, 36, 36, 6), (1, 36, 6, 6, 36), (1, 36, 6, 36, 6), (1, 36, 36, 6, 6), (6, 1, 6, 36, 36), (6, 1, 36, 6, 36), (6, 1, 36, 36, 6), (6, 6, 1, 36, 36), (6, 6, 36, 1, 36), (6, 6, 36, 36, 1), (6, 36, 1, 6, 36), (6, 36, 1, 36, 6), (6, 36, 6, 1, 36), (6, 36, 6, 36, 1), (6, 36, 36, 1, 6), (6, 36, 36, 6, 1), (36, 1, 6, 6, 36), (36, 1, 6, 36, 6), (36, 1, 36, 6, 6), (36, 6, 1, 6, 36), (36, 6, 1, 36, 6), (36, 6, 6, 1, 36), (36, 6, 6, 36, 1), (36, 6, 36, 1, 6), (36, 6, 36, 6, 1), (36, 36, 1, 6, 6), (36, 36, 6, 1, 6), (36, 36, 6, 6, 1)]
  | 230 => [(1, 1, 6, 6, 216), (1, 1, 6, 216, 6), (1, 1, 216, 6, 6), (1, 6, 1, 6, 216), (1, 6, 1, 216, 6), (1, 6, 6, 1, 216), (1, 6, 6, 216, 1), (1, 6, 216, 1, 6), (1, 6, 216, 6, 1), (1, 216, 1, 6, 6), (1, 216, 6, 1, 6), (1, 216, 6, 6, 1), (6, 1, 1, 6, 216), (6, 1, 1, 216, 6), (6, 1, 6, 1, 216), (6, 1, 6, 216, 1), (6, 1, 216, 1, 6), (6, 1, 216, 6, 1), (6, 6, 1, 1, 216), (6, 6, 1, 216, 1), (6, 6, 216, 1, 1), (6, 216, 1, 1, 6), (6, 216, 1, 6, 1), (6, 216, 6, 1, 1), (216, 1, 1, 6, 6), (216, 1, 6, 1, 6), (216, 1, 6, 6, 1), (216, 6, 1, 1, 6), (216, 6, 1, 6, 1), (216, 6, 6, 1, 1)]
  | 290 => [(1, 1, 36, 36, 216), (1, 1, 36, 216, 36), (1, 1, 216, 36, 36), (1, 36, 1, 36, 216), (1, 36, 1, 216, 36), (1, 36, 36, 1, 216), (1, 36, 36, 216, 1), (1, 36, 216, 1, 36), (1, 36, 216, 36, 1), (1, 216, 1, 36, 36), (1, 216, 36, 1, 36), (1, 216, 36, 36, 1), (36, 1, 1, 36, 216), (36, 1, 1, 216, 36), (36, 1, 36, 1, 216), (36, 1, 36, 216, 1), (36, 1, 216, 1, 36), (36, 1, 216, 36, 1), (36, 36, 1, 1, 216), (36, 36, 1, 216, 1), (36, 36, 216, 1, 1), (36, 216, 1, 1, 36), (36, 216, 1, 36, 1), (36, 216, 36, 1, 1), (216, 1, 1, 36, 36), (216, 1, 36, 1, 36), (216, 1, 36, 36, 1), (216, 36, 1, 1, 36), (216, 36, 1, 36, 1), (216, 36, 36, 1, 1)]
  | 300 => [(6, 6, 36, 36, 216), (6, 6, 36, 216, 36), (6, 6, 216, 36, 36), (6, 36, 6, 36, 216), (6, 36, 6, 216, 36), (6, 36, 36, 6, 216), (6, 36, 36, 216, 6), (6, 36, 216, 6, 36), (6, 36, 216, 36, 6), (6, 216, 6, 36, 36), (6, 216, 36, 6, 36), (6, 216, 36, 36, 6), (36, 6, 6, 36, 216), (36, 6, 6, 216, 36), (36, 6, 36, 6, 216), (36, 6, 36, 216, 6), (36, 6, 216, 6, 36), (36, 6, 216, 36, 6), (36, 36, 6, 6, 216), (36, 36, 6, 216, 6), (36, 36, 216, 6, 6), (36, 216, 6, 6, 36), (36, 216, 6, 36, 6), (36, 216, 36, 6, 6), (216, 6, 6, 36, 36), (216, 6, 36, 6, 36), (216, 6, 36, 36, 6), (216, 36, 6, 6, 36), (216, 36, 6, 36, 6), (216, 36, 36, 6, 6)]
  | 440 => [(1, 1, 6, 216, 216), (1, 1, 216, 6, 216), (1, 1, 216, 216, 6), (1, 6, 1, 216, 216), (1, 6, 216, 1, 216), (1, 6, 216, 216, 1), (1, 216, 1, 6, 216), (1, 216, 1, 216, 6), (1, 216, 6, 1, 216), (1, 216, 6, 216, 1), (1, 216, 216, 1, 6), (1, 216, 216, 6, 1), (6, 1, 1, 216, 216), (6, 1, 216, 1, 216), (6, 1, 216, 216, 1), (6, 216, 1, 1, 216), (6, 216, 1, 216, 1), (6, 216, 216, 1, 1), (216, 1, 1, 6, 216), (216, 1, 1, 216, 6), (216, 1, 6, 1, 216), (216, 1, 6, 216, 1), (216, 1, 216, 1, 6), (216, 1, 216, 6, 1), (216, 6, 1, 1, 216), (216, 6, 1, 216, 1), (216, 6, 216, 1, 1), (216, 216, 1, 1, 6), (216, 216, 1, 6, 1), (216, 216, 6, 1, 1)]
  | 445 => [(1, 6, 6, 216, 216), (1, 6, 216, 6, 216), (1, 6, 216, 216, 6), (1, 216, 6, 6, 216), (1, 216, 6, 216, 6), (1, 216, 216, 6, 6), (6, 1, 6, 216, 216), (6, 1, 216, 6, 216), (6, 1, 216, 216, 6), (6, 6, 1, 216, 216), (6, 6, 216, 1, 216), (6, 6, 216, 216, 1), (6, 216, 1, 6, 216), (6, 216, 1, 216, 6), (6, 216, 6, 1, 216), (6, 216, 6, 216, 1), (6, 216, 216, 1, 6), (6, 216, 216, 6, 1), (216, 1, 6, 6, 216), (216, 1, 6, 216, 6), (216, 1, 216, 6, 6), (216, 6, 1, 6, 216), (216, 6, 1, 216, 6), (216, 6, 6, 1, 216), (216, 6, 6, 216, 1), (216, 6, 216, 1, 6), (216, 6, 216, 6, 1), (216, 216, 1, 6, 6), (216, 216, 6, 1, 6), (216, 216, 6, 6, 1)]
  | 470 => [(1, 1, 36, 216, 216), (1, 1, 216, 36, 216), (1, 1, 216, 216, 36), (1, 36, 1, 216, 216), (1, 36, 216, 1, 216), (1, 36, 216, 216, 1), (1, 216, 1, 36, 216), (1, 216, 1, 216, 36), (1, 216, 36, 1, 216), (1, 216, 36, 216, 1), (1, 216, 216, 1, 36), (1, 216, 216, 36, 1), (36, 1, 1, 216, 216), (36, 1, 216, 1, 216), (36, 1, 216, 216, 1), (36, 216, 1, 1, 216), (36, 216, 1, 216, 1), (36, 216, 216, 1, 1), (216, 1, 1, 36, 216), (216, 1, 1, 216, 36), (216, 1, 36, 1, 216), (216, 1, 36, 216, 1), (216, 1, 216, 1, 36), (216, 1, 216, 36, 1), (216, 36, 1, 1, 216), (216, 36, 1, 216, 1), (216, 36, 216, 1, 1), (216, 216, 1, 1, 36), (216, 216, 1, 36, 1), (216, 216, 36, 1, 1)]
  | 480 => [(6, 6, 36, 216, 216), (6, 6, 216, 36, 216), (6, 6, 216, 216, 36), (6, 36, 6, 216, 216), (6, 36, 216, 6, 216), (6, 36, 216, 216, 6), (6, 216, 6, 36, 216), (6, 216, 6, 216, 36), (6, 216, 36, 6, 216), (6, 216, 36, 216, 6), (6, 216, 216, 6, 36), (6, 216, 216, 36, 6), (36, 6, 6, 216, 216), (36, 6, 216, 6, 216), (36, 6, 216, 216, 6), (36, 216, 6, 6, 216), (36, 216, 6, 216, 6), (36, 216, 216, 6, 6), (216, 6, 6, 36, 216), (216, 6, 6, 216, 36), (216, 6, 36, 6, 216), (216, 6, 36, 216, 6), (216, 6, 216, 6, 36), (216, 6, 216, 36, 6), (216, 36, 6, 6, 216), (216, 36, 6, 216, 6), (216, 36, 216, 6, 6), (216, 216, 6, 6, 36), (216, 216, 6, 36, 6), (216, 216, 36, 6, 6)]
  | 505 => [(1, 36, 36, 216, 216), (1, 36, 216, 36, 216), (1, 36, 216, 216, 36), (1, 216, 36, 36, 216), (1, 216, 36, 216, 36), (1, 216, 216, 36, 36), (36, 1, 36, 216, 216), (36, 1, 216, 36, 216), (36, 1, 216, 216, 36), (36, 36, 1, 216, 216), (36, 36, 216, 1, 216), (36, 36, 216, 216, 1), (36, 216, 1, 36, 216), (36, 216, 1, 216, 36), (36, 216, 36, 1, 216), (36, 216, 36, 216, 1), (36, 216, 216, 1, 36), (36, 216, 216, 36, 1), (216, 1, 36, 36, 216), (216, 1, 36, 216, 36), (216, 1, 216, 36, 36), (216, 36, 1, 36, 216), (216, 36, 1, 216, 36), (216, 36, 36, 1, 216), (216, 36, 36, 216, 1), (216, 36, 216, 1, 36), (216, 36, 216, 36, 1), (216, 216, 1, 36, 36), (216, 216, 36, 1, 36), (216, 216, 36, 36, 1)]
  | 510 => [(6, 36, 36, 216, 216), (6, 36, 216, 36, 216), (6, 36, 216, 216, 36), (6, 216, 36, 36, 216), (6, 216, 36, 216, 36), (6, 216, 216, 36, 36), (36, 6, 36, 216, 216), (36, 6, 216, 36, 216), (36, 6, 216, 216, 36), (36, 36, 6, 216, 216), (36, 36, 216, 6, 216), (36, 36, 216, 216, 6), (36, 216, 6, 36, 216), (36, 216, 6, 216, 36), (36, 216, 36, 6, 216), (36, 216, 36, 216, 6), (36, 216, 216, 6, 36), (36, 216, 216, 36, 6), (216, 6, 36, 36, 216), (216, 6, 36, 216, 36), (216, 6, 216, 36, 36), (216, 36, 6, 36, 216), (216, 36, 6, 216, 36), (216, 36, 36, 6, 216), (216, 36, 36, 216, 6), (216, 36, 216, 6, 36), (216, 36, 216, 36, 6), (216, 216, 6, 36, 36), (216, 216, 36, 6, 36), (216, 216, 36, 36, 6)]
  | 260 => [(1, 1, 6, 36, 216), (1, 1, 6, 216, 36), (1, 1, 36, 6, 216), (1, 1, 36, 216, 6), (1, 1, 216, 6, 36), (1, 1, 216, 36, 6), (1, 6, 1, 36, 216), (1, 6, 1, 216, 36), (1, 6, 36, 1, 216), (1, 6, 36, 216, 1), (1, 6, 216, 1, 36), (1, 6, 216, 36, 1), (1, 36, 1, 6, 216), (1, 36, 1, 216, 6), (1, 36, 6, 1, 216), (1, 36, 6, 216, 1), (1, 36, 216, 1, 6), (1, 36, 216, 6, 1), (1, 216, 1, 6, 36), (1, 216, 1, 36, 6), (1, 216, 6, 1, 36), (1, 216, 6, 36, 1), (1, 216, 36, 1, 6), (1, 216, 36, 6, 1), (6, 1, 1, 36, 216), (6, 1, 1, 216, 36), (6, 1, 36, 1, 216), (6, 1, 36, 216, 1), (6, 1, 216, 1, 36), (6, 1, 216, 36, 1), (6, 36, 1, 1, 216), (6, 36, 1, 216, 1), (6, 36, 216, 1, 1), (6, 216, 1, 1, 36), (6, 216, 1, 36, 1), (6, 216, 36, 1, 1), (36, 1, 1, 6, 216), (36, 1, 1, 216, 6), (36, 1, 6, 1, 216), (36, 1, 6, 216, 1), (36, 1, 216, 1, 6), (36, 1, 216, 6, 1), (36, 6, 1, 1, 216), (36, 6, 1, 216, 1), (36, 6, 216, 1, 1), (36, 216, 1, 1, 6), (36, 216, 1, 6, 1), (36, 216, 6, 1, 1), (216, 1, 1, 6, 36), (216, 1, 1, 36, 6), (216, 1, 6, 1, 36), (216, 1, 6, 36, 1), (216, 1, 36, 1, 6), (216, 1, 36, 6, 1), (216, 6, 1, 1, 36), (216, 6, 1, 36, 1), (216, 6, 36, 1, 1), (216, 36, 1, 1, 6), (216, 36, 1, 6, 1), (216, 36, 6, 1, 1)]
  | 265 => [(1, 6, 6, 36, 216), (1, 6, 6, 216, 36), (1, 6, 36, 6, 216), (1, 6, 36, 216, 6), (1, 6, 216, 6, 36), (1, 6, 216, 36, 6), (1, 36, 6, 6, 216), (1, 36, 6, 216, 6), (1, 36, 216, 6, 6), (1, 216, 6, 6, 36), (1, 216, 6, 36, 6), (1, 216, 36, 6, 6), (6, 1, 6, 36, 216), (6, 1, 6, 216, 36), (6, 1, 36, 6, 216), (6, 1, 36, 216, 6), (6, 1, 216, 6, 36), (6, 1, 216, 36, 6), (6, 6, 1, 36, 216), (6, 6, 1, 216, 36), (6, 6, 36, 1, 216), (6, 6, 36, 216, 1), (6, 6, 216, 1, 36), (6, 6, 216, 36, 1), (6, 36, 1, 6, 216), (6, 36, 1, 216, 6), (6, 36, 6, 1, 216), (6, 36, 6, 216, 1), (6, 36, 216, 1, 6), (6, 36, 216, 6, 1), (6, 216, 1, 6, 36), (6, 216, 1, 36, 6), (6, 216, 6, 1, 36), (6, 216, 6, 36, 1), (6, 216, 36, 1, 6), (6, 216, 36, 6, 1), (36, 1, 6, 6, 216), (36, 1, 6, 216, 6), (36, 1, 216, 6, 6), (36, 6, 1, 6, 216), (36, 6, 1, 216, 6), (36, 6, 6, 1, 216), (36, 6, 6, 216, 1), (36, 6, 216, 1, 6), (36, 6, 216, 6, 1), (36, 216, 1, 6, 6), (36, 216, 6, 1, 6), (36, 216, 6, 6, 1), (216, 1, 6, 6, 36), (216, 1, 6, 36, 6), (216, 1, 36, 6, 6), (216, 6, 1, 6, 36), (216, 6, 1, 36, 6), (216, 6, 6, 1, 36), (216, 6, 6, 36, 1), (216, 6, 36, 1, 6), (216, 6, 36, 6, 1), (216, 36, 1, 6, 6), (216, 36, 6, 1, 6), (216, 36, 6, 6, 1)]
  | 295 => [(1, 6, 36, 36, 216), (1, 6, 36, 216, 36), (1, 6, 216, 36, 36), (1, 36, 6, 36, 216), (1, 36, 6, 216, 36), (1, 36, 36, 6, 216), (1, 36, 36, 216, 6), (1, 36, 216, 6, 36), (1, 36, 216, 36, 6), (1, 216, 6, 36, 36), (1, 216, 36, 6, 36), (1, 216, 36, 36, 6), (6, 1, 36, 36, 216), (6, 1, 36, 216, 36), (6, 1, 216, 36, 36), (6, 36, 1, 36, 216), (6, 36, 1, 216, 36), (6, 36, 36, 1, 216), (6, 36, 36, 216, 1), (6, 36, 216, 1, 36), (6, 36, 216, 36, 1), (6, 216, 1, 36, 36), (6, 216, 36, 1, 36), (6, 216, 36, 36, 1), (36, 1, 6, 36, 216), (36, 1, 6, 216, 36), (36, 1, 36, 6, 216), (36, 1, 36, 216, 6), (36, 1, 216, 6, 36), (36, 1, 216, 36, 6), (36, 6, 1, 36, 216), (36, 6, 1, 216, 36), (36, 6, 36, 1, 216), (36, 6, 36, 216, 1), (36, 6, 216, 1, 36), (36, 6, 216, 36, 1), (36, 36, 1, 6, 216), (36, 36, 1, 216, 6), (36, 36, 6, 1, 216), (36, 36, 6, 216, 1), (36, 36, 216, 1, 6), (36, 36, 216, 6, 1), (36, 216, 1, 6, 36), (36, 216, 1, 36, 6), (36, 216, 6, 1, 36), (36, 216, 6, 36, 1), (36, 216, 36, 1, 6), (36, 216, 36, 6, 1), (216, 1, 6, 36, 36), (216, 1, 36, 6, 36), (216, 1, 36, 36, 6), (216, 6, 1, 36, 36), (216, 6, 36, 1, 36), (216, 6, 36, 36, 1), (216, 36, 1, 6, 36), (216, 36, 1, 36, 6), (216, 36, 6, 1, 36), (216, 36, 6, 36, 1), (216, 36, 36, 1, 6), (216, 36, 36, 6, 1)]
  | 475 => [(1, 6, 36, 216, 216), (1, 6, 216, 36, 216), (1, 6, 216, 216, 36), (1, 36, 6, 216, 216), (1, 36, 216, 6, 216), (1, 36, 216, 216, 6), (1, 216, 6, 36, 216), (1, 216, 6, 216, 36), (1, 216, 36, 6, 216), (1, 216, 36, 216, 6), (1, 216, 216, 6, 36), (1, 216, 216, 36, 6), (6, 1, 36, 216, 216), (6, 1, 216, 36, 216), (6, 1, 216, 216, 36), (6, 36, 1, 216, 216), (6, 36, 216, 1, 216), (6, 36, 216, 216, 1), (6, 216, 1, 36, 216), (6, 216, 1, 216, 36), (6, 216, 36, 1, 216), (6, 216, 36, 216, 1), (6, 216, 216, 1, 36), (6, 216, 216, 36, 1), (36, 1, 6, 216, 216), (36, 1, 216, 6, 216), (36, 1, 216, 216, 6), (36, 6, 1, 216, 216), (36, 6, 216, 1, 216), (36, 6, 216, 216, 1), (36, 216, 1, 6, 216), (36, 216, 1, 216, 6), (36, 216, 6, 1, 216), (36, 216, 6, 216, 1), (36, 216, 216, 1, 6), (36, 216, 216, 6, 1), (216, 1, 6, 36, 216), (216, 1, 6, 216, 36), (216, 1, 36, 6, 216), (216, 1, 36, 216, 6), (216, 1, 216, 6, 36), (216, 1, 216, 36, 6), (216, 6, 1, 36, 216), (216, 6, 1, 216, 36), (216, 6, 36, 1, 216), (216, 6, 36, 216, 1), (216, 6, 216, 1, 36), (216, 6, 216, 36, 1), (216, 36, 1, 6, 216), (216, 36, 1, 216, 6), (216, 36, 6, 1, 216), (216, 36, 6, 216, 1), (216, 36, 216, 1, 6), (216, 36, 216, 6, 1), (216, 216, 1, 6, 36), (216, 216, 1, 36, 6), (216, 216, 6, 1, 36), (216, 216, 6, 36, 1), (216, 216, 36, 1, 6), (216, 216, 36, 6, 1)]
  | _ => []

def bSpecAux (r0 r1 r2 r3 r4 : ℕ) : List (ℕ × ℕ × ℕ × ℕ × ℕ) → ℤ → ℤ
  | [], acc => acc
  | (v0, v1, v2, v3, v4) :: rest, acc =>
    let w := wVal (sort5Key (Nat.add r0 v0) (Nat.add r1 v1) (Nat.add r2 v2) (Nat.add r3 v3) (Nat.add r4 v4))
    bSpecAux r0 r1 r2 r3 r4 rest (Int.add acc w)

def bSpec (e4 k : ℕ) : ℤ :=
  let (r0, r1, r2, r3, r4) := unpack5 k
  bSpecAux r0 r1 r2 r3 r4 (permsOf e4) 0

lemma bSpecAux_eq_sum (r0 r1 r2 r3 r4 : ℕ) (ps : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (acc : ℤ) :
    bSpecAux r0 r1 r2 r3 r4 ps acc =
      acc + (ps.map (fun v => wVal (sort5Key (r0 + v.1) (r1 + v.2.1) (r2 + v.2.2.1) (r3 + v.2.2.2.1) (r4 + v.2.2.2.2)))).sum := by
  induction ps generalizing acc with
  | nil => simp [bSpecAux]
  | cons hd tl ih =>
    rcases hd with ⟨v0, v1, v2, v3, v4⟩
    change bSpecAux r0 r1 r2 r3 r4 tl (acc + wVal (sort5Key (r0 + v0) (r1 + v1) (r2 + v2) (r3 + v3) (r4 + v4))) = _
    rw [ih, List.map_cons, List.sum_cons]
    ring

def bTree_0 : Bst := Bst.node 915529678878240 0 (Bst.node 914746339801440 0 (Bst.node 407729895769440 0 (Bst.node 407338377279840 0 (Bst.leaf) (Bst.leaf)) (Bst.leaf)) (Bst.node 915137858291040 0 (Bst.leaf) (Bst.leaf))) (Bst.node 1422937641399840 0 (Bst.node 1422937339302240 0 (Bst.leaf) (Bst.leaf)) (Bst.node 1423329462220140 0 (Bst.leaf) (Bst.leaf)))
def bTree_1 : Bst := Bst.node 915072554820960 0 (Bst.node 407664592299360 0 (Bst.node 323096598545760 0 (Bst.node 322705080056160 0 (Bst.leaf) (Bst.leaf)) (Bst.node 407273073809760 0 (Bst.leaf) (Bst.leaf))) (Bst.node 830504561067360 0 (Bst.node 830113042577760 0 (Bst.leaf) (Bst.leaf)) (Bst.node 830896381654560 0 (Bst.leaf) (Bst.leaf)))) (Bst.node 1338304344176160 0 (Bst.node 915464375408160 0 (Bst.node 915137807902560 0 (Bst.leaf) (Bst.leaf)) (Bst.node 1338304042078560 0 (Bst.leaf) (Bst.leaf))) (Bst.node 1422937591011360 0 (Bst.node 1338696164996460 0 (Bst.leaf) (Bst.leaf)) (Bst.node 1423264158750060 0 (Bst.leaf) (Bst.leaf))))
def bTree_2 : Bst := Bst.node 915061670909280 0 (Bst.node 407653708387680 0 (Bst.node 308991049008480 0 (Bst.node 308599530518880 0 (Bst.leaf) (Bst.leaf)) (Bst.node 407262189898080 0 (Bst.leaf) (Bst.leaf))) (Bst.node 816399011530080 0 (Bst.node 816007493040480 0 (Bst.leaf) (Bst.leaf)) (Bst.node 816790832117280 0 (Bst.leaf) (Bst.leaf)))) (Bst.node 1324198794638880 0 (Bst.node 915453491496480 0 (Bst.node 915137799504480 0 (Bst.leaf) (Bst.leaf)) (Bst.node 1324198492541280 0 (Bst.leaf) (Bst.leaf))) (Bst.node 1422937582613280 0 (Bst.node 1324590615459180 0 (Bst.leaf) (Bst.leaf)) (Bst.node 1423253274838380 0 (Bst.leaf) (Bst.leaf))))
def bTree_3 : Bst := Bst.node 1338239040706080 (-192) (Bst.node 1254062867772780 (-1152) (Bst.node 746263084430880 288 (Bst.leaf) (Bst.leaf)) (Bst.leaf)) (Bst.node 1338630861526380 288 (Bst.leaf) (Bst.leaf))
def bTree_4 : Bst := Bst.node 1239565195317600 512 (Bst.node 816333708060000 (-288) (Bst.node 731765714306400 352 (Bst.node 224357751784800 192 (Bst.node 223966233295200 (-768) (Bst.leaf) (Bst.leaf)) (Bst.leaf)) (Bst.node 815942189570400 1152 (Bst.node 732157534893600 (-288) (Bst.leaf) (Bst.leaf)) (Bst.leaf))) (Bst.node 830428373685600 (-288) (Bst.node 816725528647200 192 (Bst.node 816398961141600 (-128) (Bst.leaf) (Bst.leaf)) (Bst.leaf)) (Bst.node 830820194272800 192 (Bst.node 830504502280800 (-128) (Bst.leaf) (Bst.leaf)) (Bst.leaf)))) (Bst.node 1324525311989100 (-288) (Bst.node 1324133189071200 (-128) (Bst.node 1239957318235500 1152 (Bst.node 1239565497415200 (-448) (Bst.leaf) (Bst.leaf)) (Bst.leaf)) (Bst.node 1324198744250400 32 (Bst.node 1324133491168800 192 (Bst.leaf) (Bst.leaf)) (Bst.leaf))) (Bst.node 1422937582574400 (-128) (Bst.node 1338619977614700 (-288) (Bst.node 1338304285389600 32 (Bst.leaf) (Bst.leaf)) (Bst.leaf)) (Bst.node 1423253224449900 192 (Bst.leaf) (Bst.leaf))))
def bTree_5 : Bst := Bst.node 1324122607257120 (-192) (Bst.node 1225851768698220 (-1152) (Bst.node 718051985356320 288 (Bst.leaf) (Bst.leaf)) (Bst.leaf)) (Bst.node 1423253216051820 (-192) (Bst.node 1324514428077420 288 (Bst.leaf) (Bst.leaf)) (Bst.leaf))
def bTree_6 : Bst := Bst.node 915137555960160 0 (Bst.node 407729895536160 0 (Bst.node 407338074948960 0 (Bst.node 406946556459360 0 (Bst.leaf) (Bst.leaf)) (Bst.leaf)) (Bst.node 914746037470560 0 (Bst.leaf) (Bst.leaf))) (Bst.node 1422937339068960 0 (Bst.node 915529678878060 0 (Bst.node 915137858057760 0 (Bst.leaf) (Bst.leaf)) (Bst.leaf)) (Bst.node 1422937641399660 0 (Bst.leaf) (Bst.leaf)))
def bTree_7 : Bst := Bst.node 830896381654380 0 (Bst.node 407338024560480 0 (Bst.node 323096598312480 0 (Bst.node 322704777725280 0 (Bst.node 322313259235680 0 (Bst.leaf) (Bst.leaf)) (Bst.leaf)) (Bst.node 407272771478880 0 (Bst.node 406881252989280 0 (Bst.leaf) (Bst.leaf)) (Bst.leaf))) (Bst.node 830504258736480 0 (Bst.node 830112740246880 0 (Bst.node 407664592066080 0 (Bst.leaf) (Bst.leaf)) (Bst.leaf)) (Bst.node 830504560834080 0 (Bst.leaf) (Bst.leaf)))) (Bst.node 915464375407980 0 (Bst.node 915072554587680 0 (Bst.node 915072252490080 0 (Bst.node 914745987082080 0 (Bst.leaf) (Bst.leaf)) (Bst.leaf)) (Bst.node 915137807669280 0 (Bst.leaf) (Bst.leaf))) (Bst.node 1422937339030080 0 (Bst.node 1338304344175980 0 (Bst.node 1338304041845280 0 (Bst.leaf) (Bst.leaf)) (Bst.leaf)) (Bst.node 1422937591011180 0 (Bst.leaf) (Bst.leaf))))
def bTree_8 : Bst := Bst.node 816790832117100 0 (Bst.node 407338016162400 0 (Bst.node 308991048775200 0 (Bst.node 308599228188000 0 (Bst.node 308207709698400 0 (Bst.leaf) (Bst.leaf)) (Bst.leaf)) (Bst.node 407261887567200 0 (Bst.node 406870369077600 0 (Bst.leaf) (Bst.leaf)) (Bst.leaf))) (Bst.node 816398709199200 0 (Bst.node 816007190709600 0 (Bst.node 407653708154400 0 (Bst.leaf) (Bst.leaf)) (Bst.leaf)) (Bst.node 816399011296800 0 (Bst.leaf) (Bst.leaf)))) (Bst.node 915453491496300 0 (Bst.node 915061670676000 0 (Bst.node 915061368578400 0 (Bst.node 914745978684000 0 (Bst.leaf) (Bst.leaf)) (Bst.leaf)) (Bst.node 915137799271200 0 (Bst.leaf) (Bst.leaf))) (Bst.node 1422937339023600 0 (Bst.node 1324198794638700 0 (Bst.node 1324198492308000 0 (Bst.leaf) (Bst.leaf)) (Bst.leaf)) (Bst.node 1422937582613100 0 (Bst.leaf) (Bst.leaf))))
def bTree_9 : Bst := Bst.node 830438955266400 (-288) (Bst.node 407207468008800 (-576) (Bst.node 322639474255200 0 (Bst.node 238463301088800 0 (Bst.node 238071480501600 96 (Bst.node 237679962012000 (-1728) (Bst.leaf) (Bst.leaf)) (Bst.leaf)) (Bst.node 322247955765600 1728 (Bst.leaf) (Bst.leaf))) (Bst.node 323031294842400 0 (Bst.node 322704727336800 (-288) (Bst.leaf) (Bst.leaf)) (Bst.node 406815949519200 (-3456) (Bst.leaf) (Bst.leaf)))) (Bst.node 745871263610400 (-96) (Bst.node 745479443023200 0 (Bst.node 407664541677600 0 (Bst.node 407272721090400 576 (Bst.leaf) (Bst.leaf)) (Bst.leaf)) (Bst.node 745870961512800 576 (Bst.leaf) (Bst.leaf))) (Bst.node 830047436776800 0 (Bst.node 746263084430700 0 (Bst.leaf) (Bst.leaf)) (Bst.node 830112689858400 0 (Bst.leaf) (Bst.leaf))))) (Bst.node 915464325019500 0 (Bst.node 915007251117600 0 (Bst.node 830831078184300 0 (Bst.node 830504510445600 96 (Bst.node 830439257364000 0 (Bst.leaf) (Bst.leaf)) (Bst.leaf)) (Bst.node 915006949020000 864 (Bst.leaf) (Bst.leaf))) (Bst.node 915072504199200 0 (Bst.node 915072202101600 0 (Bst.leaf) (Bst.leaf)) (Bst.node 915137807630400 (-288) (Bst.leaf) (Bst.leaf)))) (Bst.node 1338239040705900 0 (Bst.node 1253671046952300 288 (Bst.node 1253670744621600 (-384) (Bst.leaf) (Bst.leaf)) (Bst.node 1338238738375200 96 (Bst.leaf) (Bst.leaf))) (Bst.node 1338304293787500 (-96) (Bst.node 1338304041806400 0 (Bst.leaf) (Bst.leaf)) (Bst.node 1422937590972300 192 (Bst.leaf) (Bst.leaf)))))
def bTree_10 : Bst := Bst.node 816333707826720 0 (Bst.node 406805065607520 3456 (Bst.node 308599177799520 288 (Bst.node 224357751551520 0 (Bst.node 223965930964320 (-96) (Bst.node 223574412474720 1728 (Bst.leaf) (Bst.leaf)) (Bst.leaf)) (Bst.node 308533924717920 0 (Bst.node 308142406228320 (-1728) (Bst.leaf) (Bst.leaf)) (Bst.leaf))) (Bst.node 322628590343520 0 (Bst.node 322237071853920 (-1728) (Bst.node 308925745305120 0 (Bst.leaf) (Bst.leaf)) (Bst.leaf)) (Bst.node 323020410930720 0 (Bst.node 322704718938720 288 (Bst.leaf) (Bst.leaf)) (Bst.leaf)))) (Bst.node 731765411975520 (-576) (Bst.node 407272712692320 (-576) (Bst.node 407261837178720 (-576) (Bst.node 407196584097120 576 (Bst.leaf) (Bst.leaf)) (Bst.leaf)) (Bst.node 731373893485920 0 (Bst.node 407653657765920 0 (Bst.leaf) (Bst.leaf)) (Bst.leaf))) (Bst.node 815941887239520 0 (Bst.node 732157534893420 0 (Bst.node 731765714073120 96 (Bst.leaf) (Bst.leaf)) (Bst.leaf)) (Bst.node 816333405729120 288 (Bst.node 816007140321120 0 (Bst.leaf) (Bst.leaf)) (Bst.leaf))))) (Bst.node 915072495801120 0 (Bst.node 830504502047520 (-96) (Bst.node 830112681460320 0 (Bst.node 816725528647020 0 (Bst.node 816398960908320 (-96) (Bst.leaf) (Bst.leaf)) (Bst.leaf)) (Bst.node 830428373452320 0 (Bst.node 830428071354720 288 (Bst.leaf) (Bst.leaf)) (Bst.leaf))) (Bst.node 914996367205920 0 (Bst.node 914996065108320 (-864) (Bst.node 830820194272620 0 (Bst.leaf) (Bst.leaf)) (Bst.leaf)) (Bst.node 915061620287520 0 (Bst.node 915061318189920 0 (Bst.leaf) (Bst.leaf)) (Bst.leaf)))) (Bst.node 1324133491168620 0 (Bst.node 1239565195084320 384 (Bst.node 915453441107820 0 (Bst.node 915137799232320 288 (Bst.leaf) (Bst.leaf)) (Bst.leaf)) (Bst.node 1324133188837920 (-96) (Bst.node 1239565497415020 (-288) (Bst.leaf) (Bst.leaf)) (Bst.leaf))) (Bst.node 1338304041799920 0 (Bst.node 1324198744250220 96 (Bst.node 1324198492269120 0 (Bst.leaf) (Bst.leaf)) (Bst.leaf)) (Bst.node 1422937582574220 (-192) (Bst.node 1338304285389420 96 (Bst.leaf) (Bst.leaf)) (Bst.leaf)))))
def bTree_11 : Bst := Bst.node 816322521817440 (-288) (Bst.node 407185700185440 (-576) (Bst.node 308523040806240 0 (Bst.node 210252202014240 0 (Bst.node 209860381427040 96 (Bst.node 209468862937440 (-1728) (Bst.leaf) (Bst.leaf)) (Bst.leaf)) (Bst.node 308131522316640 1728 (Bst.leaf) (Bst.leaf))) (Bst.node 308914861393440 0 (Bst.node 308599169401440 (-288) (Bst.leaf) (Bst.leaf)) (Bst.node 406794181695840 (-3456) (Bst.leaf) (Bst.leaf)))) (Bst.node 717660164535840 (-96) (Bst.node 717268343948640 0 (Bst.node 407653649367840 0 (Bst.node 407261828780640 576 (Bst.leaf) (Bst.leaf)) (Bst.leaf)) (Bst.node 717659862438240 576 (Bst.leaf) (Bst.leaf))) (Bst.node 815931003327840 0 (Bst.node 718051985356140 0 (Bst.leaf) (Bst.leaf)) (Bst.node 816007131923040 0 (Bst.leaf) (Bst.leaf))))) (Bst.node 915453432709740 0 (Bst.node 914985483294240 0 (Bst.node 816714644735340 0 (Bst.node 816398952510240 96 (Bst.node 816322823915040 0 (Bst.leaf) (Bst.leaf)) (Bst.leaf)) (Bst.node 914985181196640 864 (Bst.leaf) (Bst.leaf))) (Bst.node 915061611889440 0 (Bst.node 915061309791840 0 (Bst.leaf) (Bst.leaf)) (Bst.node 915137799225840 (-288) (Bst.leaf) (Bst.leaf)))) (Bst.node 1324122607256940 0 (Bst.node 1225459947877740 288 (Bst.node 1225459645547040 (-384) (Bst.leaf) (Bst.leaf)) (Bst.node 1324122304926240 96 (Bst.leaf) (Bst.leaf))) (Bst.node 1324198735852140 (-96) (Bst.node 1324198492262640 0 (Bst.leaf) (Bst.leaf)) (Bst.node 1422937582567740 192 (Bst.leaf) (Bst.leaf)))))
def bTree_12 : Bst := Bst.node 830047377990240 288 (Bst.node 731700410603040 32 (Bst.node 238387113707040 0 (Bst.node 223900627494240 (-32) (Bst.node 223509109004640 (-576) (Bst.node 139724454327840 0 (Bst.leaf) (Bst.leaf)) (Bst.leaf)) (Bst.node 224292448081440 0 (Bst.node 223965880575840 160 (Bst.leaf) (Bst.leaf)) (Bst.leaf))) (Bst.node 731308590015840 (-72) (Bst.node 647524237669740 0 (Bst.node 647132416849440 0 (Bst.leaf) (Bst.leaf)) (Bst.leaf)) (Bst.node 731700108505440 144 (Bst.leaf) (Bst.leaf)))) (Bst.node 815941836851040 (-144) (Bst.node 745795076228640 (-64) (Bst.node 732092231423340 0 (Bst.node 731765663684640 (-80) (Bst.leaf) (Bst.leaf)) (Bst.leaf)) (Bst.node 746186897048940 0 (Bst.node 745871204823840 160 (Bst.leaf) (Bst.leaf)) (Bst.leaf))) (Bst.node 816398960869440 176 (Bst.node 816333657438240 40 (Bst.node 816333355340640 (-96) (Bst.leaf) (Bst.leaf)) (Bst.leaf)) (Bst.node 816725478258540 0 (Bst.leaf) (Bst.leaf))))) (Bst.node 1239565447026540 160 (Bst.node 830504502008640 (-88) (Bst.node 830428020966240 48 (Bst.node 830363069982240 72 (Bst.node 830362767884640 192 (Bst.leaf) (Bst.leaf)) (Bst.leaf)) (Bst.node 830439198577440 (-68) (Bst.node 830428323063840 28 (Bst.leaf) (Bst.leaf)) (Bst.leaf))) (Bst.node 1239500193944940 (-96) (Bst.node 1239499891614240 (-56) (Bst.node 830820143884140 0 (Bst.leaf) (Bst.leaf)) (Bst.leaf)) (Bst.node 1239565195045440 (-160) (Bst.leaf) (Bst.leaf)))) (Bst.node 1324198744211340 (-96) (Bst.node 1324133138449440 0 (Bst.node 1253670988165740 (-320) (Bst.node 1253594859570540 192 (Bst.leaf) (Bst.leaf)) (Bst.leaf)) (Bst.node 1324133440780140 (-32) (Bst.node 1324133188799040 40 (Bst.leaf) (Bst.leaf)) (Bst.leaf))) (Bst.node 1338304285350540 48 (Bst.node 1338238981919340 64 (Bst.node 1338238738329840 (-80) (Bst.leaf) (Bst.leaf)) (Bst.leaf)) (Bst.node 1422937582574190 0 (Bst.leaf) (Bst.leaf)))))
def bTree_13 : Bst := Bst.node 816333649040160 28 (Bst.node 731297706104160 (-72) (Bst.node 224281564169760 0 (Bst.node 223498225092960 (-576) (Bst.node 210186898544160 0 (Bst.node 125618904790560 0 (Bst.leaf) (Bst.leaf)) (Bst.leaf)) (Bst.node 223965872177760 160 (Bst.node 223889743582560 (-32) (Bst.leaf) (Bst.leaf)) (Bst.leaf))) (Bst.node 717594861065760 (-64) (Bst.node 633418688132460 0 (Bst.node 633026867312160 0 (Bst.leaf) (Bst.leaf)) (Bst.leaf)) (Bst.node 717986681886060 0 (Bst.node 717660114147360 160 (Bst.leaf) (Bst.leaf)) (Bst.leaf)))) (Bst.node 815941828452960 (-144) (Bst.node 731765655286560 (-80) (Bst.node 731689526691360 32 (Bst.node 731689224593760 144 (Bst.leaf) (Bst.leaf)) (Bst.leaf)) (Bst.node 815930952939360 288 (Bst.node 732081347511660 0 (Bst.leaf) (Bst.leaf)) (Bst.leaf))) (Bst.node 816322471428960 48 (Bst.node 816257520444960 72 (Bst.node 816257218347360 192 (Bst.leaf) (Bst.leaf)) (Bst.leaf)) (Bst.node 816322773526560 (-68) (Bst.leaf) (Bst.leaf))))) (Bst.node 1239489310033260 (-96) (Bst.node 830504502002160 176 (Bst.node 830352186070560 (-144) (Bst.node 816714594346860 0 (Bst.node 816398952471360 (-88) (Bst.leaf) (Bst.leaf)) (Bst.leaf)) (Bst.node 830428314665760 40 (Bst.node 830428012568160 (-96) (Bst.leaf) (Bst.leaf)) (Bst.leaf))) (Bst.node 1225394644407660 192 (Bst.node 1225394342076960 112 (Bst.node 830820135486060 0 (Bst.leaf) (Bst.leaf)) (Bst.leaf)) (Bst.node 1239489007702560 (-56) (Bst.node 1225459897489260 (-320) (Bst.leaf) (Bst.leaf)) (Bst.leaf)))) (Bst.node 1324133188792560 40 (Bst.node 1324122254537760 0 (Bst.node 1239565438628460 160 (Bst.node 1239565195038960 (-160) (Bst.leaf) (Bst.leaf)) (Bst.leaf)) (Bst.node 1324122556868460 64 (Bst.node 1324122304887360 (-80) (Bst.leaf) (Bst.leaf)) (Bst.leaf))) (Bst.node 1338304285344060 (-96) (Bst.node 1324198735813260 48 (Bst.node 1324133432382060 (-32) (Bst.leaf) (Bst.leaf)) (Bst.leaf)) (Bst.node 1422937582567710 0 (Bst.leaf) (Bst.leaf)))))
def bTree_14 : Bst := Bst.node 830112740013600 0 (Bst.node 406946203740000 0 (Bst.node 322704777492000 0 (Bst.node 322312956904800 0 (Bst.node 321921438415200 0 (Bst.leaf) (Bst.leaf)) (Bst.node 322704475394400 0 (Bst.leaf) (Bst.leaf))) (Bst.node 406880950658400 0 (Bst.node 323096598312300 0 (Bst.leaf) (Bst.leaf)) (Bst.leaf))) (Bst.node 407338024327200 0 (Bst.node 407272771245600 0 (Bst.node 407272469148000 0 (Bst.leaf) (Bst.leaf)) (Bst.leaf)) (Bst.node 830112437916000 0 (Bst.node 407664592065900 0 (Bst.leaf) (Bst.leaf)) (Bst.leaf)))) (Bst.node 915072554587500 0 (Bst.node 914745684751200 0 (Bst.node 830504560833900 0 (Bst.node 830504258503200 0 (Bst.leaf) (Bst.leaf)) (Bst.leaf)) (Bst.node 915072252256800 0 (Bst.node 914745986848800 0 (Bst.leaf) (Bst.leaf)) (Bst.leaf))) (Bst.node 1338304041612000 0 (Bst.node 915137807669100 0 (Bst.node 915137555688000 0 (Bst.leaf) (Bst.leaf)) (Bst.leaf)) (Bst.node 1422937339029900 0 (Bst.node 1338304041845100 0 (Bst.leaf) (Bst.leaf)) (Bst.leaf))))
def bTree_15 : Bst := Bst.node 816007190476320 0 (Bst.node 406946195341920 0 (Bst.node 308599227954720 0 (Bst.node 308207407367520 0 (Bst.node 307815888877920 0 (Bst.leaf) (Bst.leaf)) (Bst.node 308598925857120 0 (Bst.leaf) (Bst.leaf))) (Bst.node 406870066746720 0 (Bst.node 308991048775020 0 (Bst.leaf) (Bst.leaf)) (Bst.leaf))) (Bst.node 407338015929120 0 (Bst.node 407261887333920 0 (Bst.node 407261585236320 0 (Bst.leaf) (Bst.leaf)) (Bst.leaf)) (Bst.node 816006888378720 0 (Bst.node 407653708154220 0 (Bst.leaf) (Bst.leaf)) (Bst.leaf)))) (Bst.node 915061670675820 0 (Bst.node 914745676353120 0 (Bst.node 816399011296620 0 (Bst.node 816398708965920 0 (Bst.leaf) (Bst.leaf)) (Bst.leaf)) (Bst.node 915061368345120 0 (Bst.node 914745978450720 0 (Bst.leaf) (Bst.leaf)) (Bst.leaf))) (Bst.node 1324198492074720 0 (Bst.node 915137799271020 0 (Bst.node 915137555681520 0 (Bst.leaf) (Bst.leaf)) (Bst.leaf)) (Bst.node 1422937339023420 0 (Bst.node 1324198492307820 0 (Bst.leaf) (Bst.leaf)) (Bst.leaf))))
def bTree_16 : Bst := Bst.node 745871263610220 0 (Bst.node 323031294842220 0 (Bst.node 321856134945120 14688 (Bst.node 238071178170720 (-1344) (Bst.node 237679659681120 1920 (Bst.node 237288141191520 (-19584) (Bst.leaf) (Bst.leaf)) (Bst.leaf)) (Bst.node 238463301088620 0 (Bst.node 238071480268320 0 (Bst.leaf) (Bst.leaf)) (Bst.leaf))) (Bst.node 322639171924320 1008 (Bst.node 322312906516320 (-1224) (Bst.node 322247653434720 (-1512) (Bst.leaf) (Bst.leaf)) (Bst.leaf)) (Bst.node 322704727103520 0 (Bst.node 322639474021920 0 (Bst.leaf) (Bst.leaf)) (Bst.leaf)))) (Bst.node 407272720857120 (-1164) (Bst.node 407207165677920 (-7296) (Bst.node 406880900269920 1632 (Bst.node 406815647188320 2208 (Bst.leaf) (Bst.leaf)) (Bst.leaf)) (Bst.node 407272418759520 1632 (Bst.node 407207467775520 2328 (Bst.leaf) (Bst.leaf)) (Bst.leaf))) (Bst.node 745479140692320 (-288) (Bst.node 407664541677420 0 (Bst.node 407338024288320 2328 (Bst.leaf) (Bst.leaf)) (Bst.leaf)) (Bst.node 745870961279520 168 (Bst.node 745479442789920 (-408) (Bst.leaf) (Bst.leaf)) (Bst.leaf))))) (Bst.node 915007251117420 1224 (Bst.node 830439257363820 0 (Bst.node 830112387527520 (-1224) (Bst.node 830047436543520 0 (Bst.node 830047134445920 1008 (Bst.leaf) (Bst.leaf)) (Bst.leaf)) (Bst.node 830438955033120 0 (Bst.node 830112689625120 408 (Bst.leaf) (Bst.leaf)) (Bst.leaf))) (Bst.node 914745634362720 7344 (Bst.node 830504510445420 0 (Bst.node 830504258464320 (-336) (Bst.leaf) (Bst.leaf)) (Bst.leaf)) (Bst.node 915006948786720 (-1068) (Bst.node 914745986809920 (-2448) (Bst.leaf) (Bst.leaf)) (Bst.leaf)))) (Bst.node 1253670744621420 (-336) (Bst.node 915072504199020 (-408) (Bst.node 915072252217920 252 (Bst.node 915072201868320 408 (Bst.leaf) (Bst.leaf)) (Bst.leaf)) (Bst.node 1253670744388320 2016 (Bst.node 915137807630220 408 (Bst.leaf) (Bst.leaf)) (Bst.leaf))) (Bst.node 1338304041806220 168 (Bst.node 1338238738375020 0 (Bst.node 1338238738141920 (-336) (Bst.leaf) (Bst.leaf)) (Bst.leaf)) (Bst.node 1422937339029870 (-1008) (Bst.leaf) (Bst.leaf)))))
def bTree_17 : Bst := Bst.node 731765714072940 0 (Bst.node 322628590110240 0 (Bst.node 308207356979040 1224 (Bst.node 223965930731040 0 (Bst.node 223574110143840 (-1920) (Bst.node 223182591654240 19584 (Bst.leaf) (Bst.leaf)) (Bst.node 223965628633440 1344 (Bst.leaf) (Bst.leaf))) (Bst.node 307750585407840 (-14688) (Bst.node 224357751551340 0 (Bst.leaf) (Bst.leaf)) (Bst.node 308142103897440 1512 (Bst.leaf) (Bst.leaf)))) (Bst.node 308925745304940 0 (Bst.node 308533924484640 0 (Bst.node 308533622387040 (-1008) (Bst.leaf) (Bst.leaf)) (Bst.node 308599177566240 0 (Bst.leaf) (Bst.leaf))) (Bst.node 322312898118240 1224 (Bst.node 322236769523040 1512 (Bst.leaf) (Bst.leaf)) (Bst.node 322628288012640 (-1008) (Bst.leaf) (Bst.leaf))))) (Bst.node 407261534847840 (-1632) (Bst.node 406870016358240 (-1632) (Bst.node 323020410930540 0 (Bst.node 322704718705440 0 (Bst.leaf) (Bst.leaf)) (Bst.node 406804763276640 (-2208) (Bst.leaf) (Bst.leaf))) (Bst.node 407196281766240 7296 (Bst.node 406880891871840 (-1632) (Bst.leaf) (Bst.leaf)) (Bst.node 407196583863840 (-2328) (Bst.leaf) (Bst.leaf)))) (Bst.node 407653657765740 0 (Bst.node 407272712459040 1164 (Bst.node 407261836945440 1164 (Bst.leaf) (Bst.leaf)) (Bst.node 407338015890240 (-2328) (Bst.leaf) (Bst.leaf))) (Bst.node 731373893252640 408 (Bst.node 731373591155040 288 (Bst.leaf) (Bst.leaf)) (Bst.node 731765411742240 (-168) (Bst.leaf) (Bst.leaf)))))) (Bst.node 914745978411840 2448 (Bst.node 816398960908140 0 (Bst.node 816007140087840 (-408) (Bst.node 815941887006240 0 (Bst.node 815941584908640 (-1008) (Bst.leaf) (Bst.leaf)) (Bst.node 816006837990240 1224 (Bst.leaf) (Bst.leaf))) (Bst.node 816333707826540 0 (Bst.node 816333405495840 0 (Bst.leaf) (Bst.leaf)) (Bst.node 816398708927040 336 (Bst.leaf) (Bst.leaf)))) (Bst.node 830428373452140 0 (Bst.node 830112681227040 (-408) (Bst.node 830112379129440 1224 (Bst.leaf) (Bst.leaf)) (Bst.node 830428071121440 0 (Bst.leaf) (Bst.leaf))) (Bst.node 830504502047340 0 (Bst.node 830504258457840 336 (Bst.leaf) (Bst.leaf)) (Bst.node 914745625964640 (-7344) (Bst.leaf) (Bst.leaf))))) (Bst.node 915137799232140 (-408) (Bst.node 915061368306240 (-252) (Bst.node 914996367205740 (-1224) (Bst.node 914996064875040 1068 (Bst.leaf) (Bst.leaf)) (Bst.node 915061317956640 (-408) (Bst.leaf) (Bst.leaf))) (Bst.node 915072252211440 (-252) (Bst.node 915061620287340 408 (Bst.leaf) (Bst.leaf)) (Bst.node 915072495800940 408 (Bst.leaf) (Bst.leaf)))) (Bst.node 1324133188837740 0 (Bst.node 1239565195084140 336 (Bst.node 1239565194851040 (-2016) (Bst.leaf) (Bst.leaf)) (Bst.node 1324133188604640 336 (Bst.leaf) (Bst.leaf))) (Bst.node 1338304041799740 (-168) (Bst.node 1324198492268940 (-168) (Bst.leaf) (Bst.leaf)) (Bst.node 1422937339023390 1008 (Bst.leaf) (Bst.leaf))))))
def bTree_18 : Bst := Bst.node 717660164535660 0 (Bst.node 308914861393260 0 (Bst.node 307739701496160 14688 (Bst.node 209860079096160 (-1344) (Bst.node 209468560606560 1920 (Bst.node 209077042116960 (-19584) (Bst.leaf) (Bst.leaf)) (Bst.leaf)) (Bst.node 210252202014060 0 (Bst.node 209860381193760 0 (Bst.leaf) (Bst.leaf)) (Bst.leaf))) (Bst.node 308522738475360 1008 (Bst.node 308207348580960 (-1224) (Bst.node 308131219985760 (-1512) (Bst.leaf) (Bst.leaf)) (Bst.leaf)) (Bst.node 308599169168160 0 (Bst.node 308523040572960 0 (Bst.leaf) (Bst.leaf)) (Bst.leaf)))) (Bst.node 407261828547360 (-1164) (Bst.node 407185397854560 (-7296) (Bst.node 406870007960160 1632 (Bst.node 406793879364960 2208 (Bst.leaf) (Bst.leaf)) (Bst.leaf)) (Bst.node 407261526449760 1632 (Bst.node 407185699952160 2328 (Bst.leaf) (Bst.leaf)) (Bst.leaf))) (Bst.node 717268041617760 (-288) (Bst.node 407653649367660 0 (Bst.node 407338015883760 2328 (Bst.leaf) (Bst.leaf)) (Bst.leaf)) (Bst.node 717659862204960 168 (Bst.node 717268343715360 (-408) (Bst.leaf) (Bst.leaf)) (Bst.leaf))))) (Bst.node 914985483294060 1224 (Bst.node 816322823914860 0 (Bst.node 816006829592160 (-1224) (Bst.node 815931003094560 0 (Bst.node 815930700996960 1008 (Bst.leaf) (Bst.leaf)) (Bst.leaf)) (Bst.node 816322521584160 0 (Bst.node 816007131689760 408 (Bst.leaf) (Bst.leaf)) (Bst.leaf))) (Bst.node 914745617566560 7344 (Bst.node 816398952510060 0 (Bst.node 816398708920560 (-336) (Bst.leaf) (Bst.leaf)) (Bst.leaf)) (Bst.node 914985180963360 (-1068) (Bst.node 914745978405360 (-2448) (Bst.leaf) (Bst.leaf)) (Bst.leaf)))) (Bst.node 1225459645546860 (-336) (Bst.node 915061611889260 (-408) (Bst.node 915061368299760 252 (Bst.node 915061309558560 408 (Bst.leaf) (Bst.leaf)) (Bst.leaf)) (Bst.node 1225459645313760 2016 (Bst.node 915137799225660 408 (Bst.leaf) (Bst.leaf)) (Bst.leaf))) (Bst.node 1324198492262460 168 (Bst.node 1324122304926060 0 (Bst.node 1324122304692960 (-336) (Bst.leaf) (Bst.leaf)) (Bst.leaf)) (Bst.node 1422937339023385 (-1008) (Bst.leaf) (Bst.leaf)))))
def bTree_19 : Bst := Bst.node 731700410602860 0 (Bst.node 322236719134560 552 (Bst.node 237679600894560 (-528) (Bst.node 223574059755360 264 (Bst.node 139332633507360 0 (Bst.node 138940812920160 0 (Bst.node 138549294430560 0 (Bst.leaf) (Bst.leaf)) (Bst.node 139332331409760 0 (Bst.leaf) (Bst.leaf))) (Bst.node 223117288184160 (-4896) (Bst.node 139724454327660 0 (Bst.leaf) (Bst.leaf)) (Bst.node 223508806673760 552 (Bst.leaf) (Bst.leaf)))) (Bst.node 224292448081260 0 (Bst.node 223900627260960 0 (Bst.node 223900325163360 (-336) (Bst.leaf) (Bst.leaf)) (Bst.node 223965880342560 0 (Bst.leaf) (Bst.leaf))) (Bst.node 237603472299360 (-1104) (Bst.node 237211953809760 9792 (Bst.leaf) (Bst.leaf)) (Bst.leaf)))) (Bst.node 308468318916960 1440 (Bst.node 238387113706860 0 (Bst.node 237995292886560 0 (Bst.node 237994990788960 672 (Bst.leaf) (Bst.leaf)) (Bst.node 238071421481760 0 (Bst.leaf) (Bst.leaf))) (Bst.node 308142053508960 (-672) (Bst.node 308076800427360 (-1248) (Bst.leaf) (Bst.leaf)) (Bst.leaf))) (Bst.node 308599177527360 (-408) (Bst.node 308533571998560 288 (Bst.node 308468621014560 (-408) (Bst.leaf) (Bst.leaf)) (Bst.node 308533874096160 204 (Bst.leaf) (Bst.leaf))) (Bst.node 322171466052960 624 (Bst.node 308925694916460 0 (Bst.leaf) (Bst.leaf)) (Bst.leaf))))) (Bst.node 407207106891360 4416 (Bst.node 322704718666560 204 (Bst.node 322628237624160 (-144) (Bst.node 322562984542560 (-720) (Bst.node 322247594648160 120 (Bst.leaf) (Bst.leaf)) (Bst.node 322563286640160 204 (Bst.leaf) (Bst.leaf))) (Bst.node 322639415235360 (-102) (Bst.node 322628539721760 (-102) (Bst.leaf) (Bst.leaf)) (Bst.leaf))) (Bst.node 406815588401760 576 (Bst.node 406739459806560 0 (Bst.node 323020360542060 0 (Bst.leaf) (Bst.leaf)) (Bst.node 406804712888160 (-288) (Bst.leaf) (Bst.leaf))) (Bst.node 407196533475360 756 (Bst.node 407196231377760 (-2208) (Bst.leaf) (Bst.leaf)) (Bst.leaf)))) (Bst.node 647132114518560 0 (Bst.node 407653657726860 0 (Bst.node 407261836906560 (-1512) (Bst.node 407207408988960 (-1512) (Bst.leaf) (Bst.leaf)) (Bst.node 407272712420160 756 (Bst.leaf) (Bst.leaf))) (Bst.node 646740596028960 0 (Bst.node 646740293931360 0 (Bst.leaf) (Bst.leaf)) (Bst.leaf))) (Bst.node 731373540766560 (-216) (Bst.node 731308287684960 48 (Bst.node 647132416849260 0 (Bst.leaf) (Bst.leaf)) (Bst.node 731308589782560 (-138) (Bst.leaf) (Bst.leaf))) (Bst.node 731700108272160 30 (Bst.node 731373842864160 3 (Bst.leaf) (Bst.leaf)) (Bst.leaf)))))) (Bst.node 830428071082560 144 (Bst.node 816007140048960 816 (Bst.node 745794773897760 (-60) (Bst.node 745403255408160 276 (Bst.node 731765663684460 0 (Bst.node 731765411703360 48 (Bst.leaf) (Bst.leaf)) (Bst.node 745402953310560 (-96) (Bst.leaf) (Bst.leaf))) (Bst.node 745479384003360 (-6) (Bst.node 745479081905760 432 (Bst.leaf) (Bst.leaf)) (Bst.leaf))) (Bst.node 815941534520160 552 (Bst.node 745870961234160 (-96) (Bst.node 745795076228460 0 (Bst.leaf) (Bst.leaf)) (Bst.node 745871204823660 0 (Bst.leaf) (Bst.leaf))) (Bst.node 816006787601760 (-2448) (Bst.node 815941836617760 (-138) (Bst.leaf) (Bst.leaf)) (Bst.leaf)))) (Bst.node 830047075659360 (-1104) (Bst.node 816333405456960 (-108) (Bst.node 816268404356460 (-828) (Bst.node 816268102025760 600 (Bst.leaf) (Bst.leaf)) (Bst.node 816333355107360 (-276) (Bst.leaf) (Bst.leaf))) (Bst.node 816398960869260 (-276) (Bst.node 816333657438060 276 (Bst.leaf) (Bst.leaf)) (Bst.leaf))) (Bst.node 830362767651360 (-300) (Bst.node 830112328740960 1224 (Bst.node 830047377756960 276 (Bst.leaf) (Bst.leaf)) (Bst.node 830112681188160 (-408) (Bst.leaf) (Bst.leaf))) (Bst.node 830428020732960 138 (Bst.node 830363069982060 414 (Bst.leaf) (Bst.leaf)) (Bst.leaf))))) (Bst.node 915072495762060 (-3) (Bst.node 914996316817260 (-6) (Bst.node 830504502008460 138 (Bst.node 830438954987760 (-36) (Bst.node 830428323063660 (-138) (Bst.leaf) (Bst.leaf)) (Bst.node 830439198577260 (-138) (Bst.leaf) (Bst.leaf))) (Bst.node 914996064836160 (-108) (Bst.node 914996014486560 (-30) (Bst.leaf) (Bst.leaf)) (Bst.leaf))) (Bst.node 915061317917760 (-36) (Bst.node 915006948741360 216 (Bst.node 915006890000160 60 (Bst.leaf) (Bst.leaf)) (Bst.node 915007192330860 12 (Bst.leaf) (Bst.leaf))) (Bst.node 915072201822960 72 (Bst.node 915061620248460 6 (Bst.leaf) (Bst.leaf)) (Bst.leaf)))) (Bst.node 1253670744576060 96 (Bst.node 1239565195045260 (-48) (Bst.node 1239499891380960 336 (Bst.node 915137799232110 0 (Bst.leaf) (Bst.leaf)) (Bst.node 1239499891614060 (-60) (Bst.leaf) (Bst.leaf))) (Bst.node 1253594557239660 120 (Bst.node 1253594557006560 (-672) (Bst.leaf) (Bst.leaf)) (Bst.leaf))) (Bst.node 1324198492268910 336 (Bst.node 1324133138449260 0 (Bst.node 1324133138216160 0 (Bst.leaf) (Bst.leaf)) (Bst.node 1324133188798860 (-30) (Bst.leaf) (Bst.leaf))) (Bst.node 1338304041799710 (-168) (Bst.node 1338238738329660 60 (Bst.leaf) (Bst.leaf)) (Bst.leaf))))))
def bTree_20 : Bst := Bst.node 717594861065580 0 (Bst.node 308914811004780 0 (Bst.node 223574051357280 264 (Bst.node 209468510218080 (-528) (Bst.node 125227083970080 0 (Bst.node 124835263382880 0 (Bst.node 124443744893280 0 (Bst.leaf) (Bst.leaf)) (Bst.node 125226781872480 0 (Bst.leaf) (Bst.leaf))) (Bst.node 209011738646880 9792 (Bst.node 125618904790380 0 (Bst.leaf) (Bst.leaf)) (Bst.node 209403257136480 (-1104) (Bst.leaf) (Bst.leaf)))) (Bst.node 210186898543980 0 (Bst.node 209795077723680 0 (Bst.node 209794775626080 672 (Bst.leaf) (Bst.leaf)) (Bst.node 209860330805280 0 (Bst.leaf) (Bst.leaf))) (Bst.node 223497922762080 552 (Bst.node 223106404272480 (-4896) (Bst.leaf) (Bst.leaf)) (Bst.leaf)))) (Bst.node 308142045110880 552 (Bst.node 224281564169580 0 (Bst.node 223889743349280 0 (Bst.node 223889441251680 (-336) (Bst.leaf) (Bst.leaf)) (Bst.node 223965871944480 0 (Bst.leaf) (Bst.leaf))) (Bst.node 308131169597280 120 (Bst.node 308065916515680 624 (Bst.leaf) (Bst.leaf)) (Bst.leaf))) (Bst.node 308522990184480 (-102) (Bst.node 308457737102880 204 (Bst.node 308457435005280 (-720) (Bst.leaf) (Bst.leaf)) (Bst.node 308522688086880 (-144) (Bst.leaf) (Bst.leaf))) (Bst.node 308599169129280 204 (Bst.node 308533865698080 (-102) (Bst.leaf) (Bst.leaf)) (Bst.leaf))))) (Bst.node 407196222979680 (-2208) (Bst.node 322704718660080 (-408) (Bst.node 322552402728480 (-408) (Bst.node 322236710736480 (-672) (Bst.node 322160582141280 (-1248) (Bst.leaf) (Bst.leaf)) (Bst.node 322552100630880 1440 (Bst.leaf) (Bst.leaf))) (Bst.node 322628531323680 204 (Bst.node 322628229226080 288 (Bst.leaf) (Bst.leaf)) (Bst.leaf))) (Bst.node 406804704490080 (-288) (Bst.node 406728575894880 0 (Bst.node 323020352143980 0 (Bst.leaf) (Bst.leaf)) (Bst.node 406793828976480 576 (Bst.leaf) (Bst.leaf))) (Bst.node 407185649563680 (-1512) (Bst.node 407185347466080 4416 (Bst.leaf) (Bst.leaf)) (Bst.leaf)))) (Bst.node 633026564981280 0 (Bst.node 407653649328780 0 (Bst.node 407261828508480 756 (Bst.node 407196525077280 756 (Bst.leaf) (Bst.leaf)) (Bst.node 407272712413680 (-1512) (Bst.leaf) (Bst.leaf))) (Bst.node 632635046491680 0 (Bst.node 632634744394080 0 (Bst.leaf) (Bst.leaf)) (Bst.leaf))) (Bst.node 717267991229280 432 (Bst.node 717202738147680 (-96) (Bst.node 633026867311980 0 (Bst.leaf) (Bst.leaf)) (Bst.node 717203040245280 276 (Bst.leaf) (Bst.leaf))) (Bst.node 717594558734880 (-60) (Bst.node 717268293326880 (-6) (Bst.leaf) (Bst.leaf)) (Bst.leaf)))))) (Bst.node 830352186070380 (-828) (Bst.node 815941828219680 (-138) (Bst.node 731689224360480 30 (Bst.node 731297705870880 (-138) (Bst.node 717660114147180 0 (Bst.node 717659862166080 (-96) (Bst.leaf) (Bst.leaf)) (Bst.node 731297403773280 48 (Bst.leaf) (Bst.leaf))) (Bst.node 731373834466080 3 (Bst.node 731373532368480 (-216) (Bst.leaf) (Bst.leaf)) (Bst.leaf))) (Bst.node 815930650608480 (-1104) (Bst.node 731765411696880 48 (Bst.node 731689526691180 0 (Bst.leaf) (Bst.leaf)) (Bst.node 731765655286380 0 (Bst.leaf) (Bst.leaf))) (Bst.node 815941526122080 552 (Bst.node 815930952706080 276 (Bst.leaf) (Bst.leaf)) (Bst.leaf)))) (Bst.node 816322773526380 (-138) (Bst.node 816257520444780 414 (Bst.node 816007131650880 (-408) (Bst.node 816006779203680 1224 (Bst.leaf) (Bst.leaf)) (Bst.node 816257218114080 (-300) (Bst.leaf) (Bst.leaf))) (Bst.node 816322521545280 (-36) (Bst.node 816322471195680 138 (Bst.leaf) (Bst.leaf)) (Bst.leaf))) (Bst.node 830112320342880 (-2448) (Bst.node 816333649039980 (-138) (Bst.node 816333405450480 144 (Bst.leaf) (Bst.leaf)) (Bst.node 816398952471180 138 (Bst.leaf) (Bst.leaf))) (Bst.node 830351883739680 600 (Bst.node 830112681181680 816 (Bst.leaf) (Bst.leaf)) (Bst.leaf))))) (Bst.node 915072495755580 6 (Bst.node 914985432905580 12 (Bst.node 830504502001980 (-276) (Bst.node 830428071076080 (-108) (Bst.node 830428012334880 (-276) (Bst.leaf) (Bst.leaf)) (Bst.node 830428314665580 276 (Bst.leaf) (Bst.leaf))) (Bst.node 914985180924480 216 (Bst.node 914985130574880 60 (Bst.leaf) (Bst.leaf)) (Bst.leaf))) (Bst.node 915061309519680 72 (Bst.node 914996064829680 (-108) (Bst.node 914996006088480 (-30) (Bst.leaf) (Bst.leaf)) (Bst.node 914996308419180 (-6) (Bst.leaf) (Bst.leaf))) (Bst.node 915061611850380 (-3) (Bst.node 915061317911280 (-36) (Bst.leaf) (Bst.leaf)) (Bst.leaf)))) (Bst.node 1239565195038780 (-48) (Bst.node 1225459645507980 96 (Bst.node 1225394341843680 (-672) (Bst.node 915137799225630 0 (Bst.leaf) (Bst.leaf)) (Bst.node 1225394342076780 120 (Bst.leaf) (Bst.leaf))) (Bst.node 1239489007702380 (-60) (Bst.node 1239489007469280 336 (Bst.leaf) (Bst.leaf)) (Bst.leaf))) (Bst.node 1324133188792380 (-30) (Bst.node 1324122254537580 0 (Bst.node 1324122254304480 0 (Bst.leaf) (Bst.leaf)) (Bst.node 1324122304887180 60 (Bst.leaf) (Bst.leaf))) (Bst.node 1338304041799705 336 (Bst.node 1324198492262430 (-168) (Bst.leaf) (Bst.leaf)) (Bst.leaf))))))
def bTree_21 : Bst := Bst.node 745795017441900 32 (Bst.node 647132358062700 0 (Bst.node 238387054920300 0 (Bst.node 139648266945900 0 (Bst.node 125553601320300 0 (Bst.node 40985607566700 0 (Bst.leaf) (Bst.leaf)) (Bst.leaf)) (Bst.node 210186848155500 0 (Bst.leaf) (Bst.leaf))) (Bst.node 633026816923500 0 (Bst.node 632961563841900 0 (Bst.leaf) (Bst.leaf)) (Bst.node 647056229467500 0 (Bst.leaf) (Bst.leaf)))) (Bst.node 731624223221100 48 (Bst.node 717594810677100 32 (Bst.node 717529557595500 (-96) (Bst.leaf) (Bst.leaf)) (Bst.node 717660114108300 (-32) (Bst.leaf) (Bst.leaf))) (Bst.node 731700351816300 (-16) (Bst.node 731689476302700 (-16) (Bst.leaf) (Bst.leaf)) (Bst.node 745718888846700 (-96) (Bst.leaf) (Bst.leaf))))) (Bst.node 1239488957313900 0 (Bst.node 830363011195500 (-170) (Bst.node 816257470056300 (-170) (Bst.node 745871204778300 (-32) (Bst.leaf) (Bst.leaf)) (Bst.node 816322773487500 170 (Bst.leaf) (Bst.leaf))) (Bst.node 1225394291688300 0 (Bst.node 830439198531900 170 (Bst.leaf) (Bst.leaf)) (Bst.node 1239423704232300 576 (Bst.leaf) (Bst.leaf)))) (Bst.node 1324122254498700 0 (Bst.node 1239499891568700 (-258) (Bst.node 1239489007663500 (-258) (Bst.leaf) (Bst.leaf)) (Bst.node 1253594498453100 0 (Bst.leaf) (Bst.leaf))) (Bst.node 1324133138403900 0 (Bst.node 1324122304887150 456 (Bst.leaf) (Bst.leaf)) (Bst.node 1338238738329625 456 (Bst.leaf) (Bst.leaf)))))
def bTree_22 : Bst := Bst.node 830438955032940 0 (Bst.node 745870961279340 0 (Bst.node 238071480268140 0 (Bst.node 238071177937440 152 (Bst.leaf) (Bst.leaf)) (Bst.node 745870961046240 (-456) (Bst.leaf) (Bst.leaf))) (Bst.node 830047436543340 0 (Bst.node 830047134212640 (-152) (Bst.leaf) (Bst.leaf)) (Bst.node 830438954799840 152 (Bst.leaf) (Bst.leaf)))) (Bst.node 915137555687790 168 (Bst.node 915072201868140 0 (Bst.node 830504258464140 0 (Bst.leaf) (Bst.leaf)) (Bst.node 915072252217740 (-42) (Bst.leaf) (Bst.leaf))) (Bst.node 1338238738141740 0 (Bst.node 1253670744388140 0 (Bst.leaf) (Bst.leaf)) (Bst.node 1338304041611790 0 (Bst.leaf) (Bst.leaf))))
def bTree_23 : Bst := Bst.node 815941584675360 152 (Bst.node 322312595787360 (-408) (Bst.node 308207356745760 0 (Bst.node 307750283076960 1224 (Bst.node 223965628400160 (-152) (Bst.node 223574109910560 456 (Bst.leaf) (Bst.leaf)) (Bst.node 223965930730860 0 (Bst.leaf) (Bst.leaf))) (Bst.node 308142103664160 (-456) (Bst.node 308141801566560 304 (Bst.leaf) (Bst.leaf)) (Bst.node 308207054648160 (-408) (Bst.leaf) (Bst.leaf)))) (Bst.node 308599177566060 0 (Bst.node 308533924484460 0 (Bst.node 308533622153760 152 (Bst.leaf) (Bst.leaf)) (Bst.node 308598925584960 (-152) (Bst.leaf) (Bst.leaf))) (Bst.node 322236769289760 (-456) (Bst.node 322236467192160 304 (Bst.leaf) (Bst.leaf)) (Bst.leaf)))) (Bst.node 407272712458860 (-660) (Bst.node 322704475115760 (-152) (Bst.node 322628287779360 152 (Bst.node 322312897884960 0 (Bst.leaf) (Bst.leaf)) (Bst.node 322628590110060 0 (Bst.leaf) (Bst.leaf))) (Bst.node 407261836945260 (-660) (Bst.node 322704718705260 0 (Bst.leaf) (Bst.leaf)) (Bst.leaf))) (Bst.node 731765411508960 456 (Bst.node 731373590921760 (-262) (Bst.node 407338015890060 660 (Bst.leaf) (Bst.leaf)) (Bst.node 731373893252460 0 (Bst.leaf) (Bst.leaf))) (Bst.node 815941282577760 (-408) (Bst.node 731765411742060 0 (Bst.leaf) (Bst.leaf)) (Bst.leaf))))) (Bst.node 914745676080960 (-204) (Bst.node 830112378896160 0 (Bst.node 816007140087660 0 (Bst.node 816006837756960 0 (Bst.node 815941887006060 0 (Bst.leaf) (Bst.leaf)) (Bst.node 816006888106560 68 (Bst.leaf) (Bst.leaf))) (Bst.node 816333405495660 0 (Bst.node 816333405262560 (-152) (Bst.leaf) (Bst.leaf)) (Bst.node 816398708926860 0 (Bst.leaf) (Bst.leaf)))) (Bst.node 830428071121260 0 (Bst.node 830112681226860 0 (Bst.node 830112437637360 68 (Bst.leaf) (Bst.leaf)) (Bst.node 830428070888160 (-152) (Bst.leaf) (Bst.leaf))) (Bst.node 914745625731360 204 (Bst.node 830504258457660 0 (Bst.leaf) (Bst.leaf)) (Bst.leaf)))) (Bst.node 915061368306060 42 (Bst.node 914996064874860 (-84) (Bst.node 914745978411660 0 (Bst.node 914745684472560 (-204) (Bst.leaf) (Bst.leaf)) (Bst.node 914996064641760 184 (Bst.leaf) (Bst.leaf))) (Bst.node 915061317956460 0 (Bst.node 915061317723360 68 (Bst.leaf) (Bst.leaf)) (Bst.leaf))) (Bst.node 1324133188604460 0 (Bst.node 915137555681310 (-168) (Bst.node 915072252211260 42 (Bst.leaf) (Bst.leaf)) (Bst.node 1239565194850860 0 (Bst.leaf) (Bst.leaf))) (Bst.node 1338304041611785 0 (Bst.node 1324198492074510 0 (Bst.leaf) (Bst.leaf)) (Bst.leaf)))))
def bTree_24 : Bst := Bst.node 816006829358880 0 (Bst.node 308598925578480 152 (Bst.node 308131219752480 456 (Bst.node 209860381193580 0 (Bst.node 209860078862880 152 (Bst.leaf) (Bst.leaf)) (Bst.node 308130917654880 (-304) (Bst.leaf) (Bst.leaf))) (Bst.node 308523040572780 0 (Bst.node 308522738242080 (-152) (Bst.leaf) (Bst.leaf)) (Bst.leaf))) (Bst.node 815930398666080 408 (Bst.node 717659861971680 (-456) (Bst.node 308599169167980 0 (Bst.leaf) (Bst.leaf)) (Bst.node 717659862204780 0 (Bst.leaf) (Bst.leaf))) (Bst.node 815931003094380 0 (Bst.node 815930700763680 (-152) (Bst.leaf) (Bst.leaf)) (Bst.leaf)))) (Bst.node 915061309558380 0 (Bst.node 816322521583980 0 (Bst.node 816007131689580 0 (Bst.node 816006888100080 (-68) (Bst.leaf) (Bst.leaf)) (Bst.node 816322521350880 152 (Bst.leaf) (Bst.leaf))) (Bst.node 915061309325280 (-68) (Bst.node 816398708920380 0 (Bst.leaf) (Bst.leaf)) (Bst.leaf))) (Bst.node 1225459645313580 0 (Bst.node 915137555681305 168 (Bst.node 915061368299580 (-42) (Bst.leaf) (Bst.leaf)) (Bst.leaf)) (Bst.node 1324198492074505 0 (Bst.node 1324122304692780 0 (Bst.leaf) (Bst.leaf)) (Bst.leaf))))
def bTree_25 : Bst := Bst.node 731700108271980 0 (Bst.node 322171163722080 (-384) (Bst.node 237603472066080 408 (Bst.node 223573757424480 160 (Bst.node 223116985853280 816 (Bst.node 139332331176480 0 (Bst.node 138940812686880 0 (Bst.leaf) (Bst.leaf)) (Bst.node 139332633507180 0 (Bst.leaf) (Bst.leaf))) (Bst.node 223508806440480 (-204) (Bst.node 223508504342880 (-96) (Bst.leaf) (Bst.leaf)) (Bst.leaf))) (Bst.node 223965628361280 (-120) (Bst.node 223900324930080 68 (Bst.node 223574059522080 78 (Bst.leaf) (Bst.leaf)) (Bst.node 223900627260780 0 (Bst.leaf) (Bst.leaf))) (Bst.node 237603169968480 192 (Bst.node 223965880342380 0 (Bst.leaf) (Bst.leaf)) (Bst.leaf)))) (Bst.node 308468318683680 (-1116) (Bst.node 238071421481580 0 (Bst.node 237995292886380 0 (Bst.node 237994990555680 (-136) (Bst.leaf) (Bst.leaf)) (Bst.node 238071177892080 240 (Bst.leaf) (Bst.leaf))) (Bst.node 308142053275680 306 (Bst.node 308076800194080 228 (Bst.leaf) (Bst.leaf)) (Bst.leaf))) (Bst.node 308533622114880 128 (Bst.node 308533571765280 316 (Bst.node 308468621014380 1764 (Bst.leaf) (Bst.leaf)) (Bst.leaf)) (Bst.node 308599177527180 588 (Bst.node 308533874095980 (-588) (Bst.leaf) (Bst.leaf)) (Bst.leaf))))) (Bst.node 407196533475180 516 (Bst.node 322563286639980 (-882) (Bst.node 322247292317280 832 (Bst.node 322236416803680 (-56) (Bst.node 322171465819680 (-114) (Bst.leaf) (Bst.leaf)) (Bst.node 322236718901280 (-270) (Bst.leaf) (Bst.leaf))) (Bst.node 322562984309280 558 (Bst.node 322247594414880 (-36) (Bst.leaf) (Bst.leaf)) (Bst.leaf))) (Bst.node 322639171645680 (-142) (Bst.node 322628287740480 14 (Bst.node 322628237390880 (-158) (Bst.leaf) (Bst.leaf)) (Bst.node 322628539721580 294 (Bst.leaf) (Bst.leaf))) (Bst.node 322704718666380 (-294) (Bst.node 322639415235180 294 (Bst.leaf) (Bst.leaf)) (Bst.leaf)))) (Bst.node 731308287451680 99 (Bst.node 647132114285280 0 (Bst.node 646740293698080 0 (Bst.node 407261836906380 (-516) (Bst.leaf) (Bst.leaf)) (Bst.node 646740596028780 0 (Bst.leaf) (Bst.leaf))) (Bst.node 731307985354080 (-204) (Bst.node 647132114518380 0 (Bst.leaf) (Bst.leaf)) (Bst.leaf))) (Bst.node 731373590882880 63 (Bst.node 731373540533280 (-49) (Bst.node 731308589782380 0 (Bst.leaf) (Bst.leaf)) (Bst.leaf)) (Bst.node 731700108038880 (-76) (Bst.node 731373842863980 0 (Bst.leaf) (Bst.leaf)) (Bst.leaf)))))) (Bst.node 830112387248880 434 (Bst.node 816006837718080 (-268) (Bst.node 745794773897580 0 (Bst.node 745479081672480 98 (Bst.node 745402953077280 (-198) (Bst.node 731765411703180 0 (Bst.leaf) (Bst.leaf)) (Bst.node 745403255407980 0 (Bst.leaf) (Bst.leaf))) (Bst.node 745794773664480 152 (Bst.node 745479384003180 0 (Bst.leaf) (Bst.leaf)) (Bst.leaf))) (Bst.node 815941584636480 114 (Bst.node 815941232189280 0 (Bst.node 745870961233980 0 (Bst.leaf) (Bst.leaf)) (Bst.node 815941534286880 (-34) (Bst.leaf) (Bst.leaf))) (Bst.node 816006787368480 468 (Bst.node 815941836617580 0 (Bst.leaf) (Bst.leaf)) (Bst.leaf)))) (Bst.node 816398708926830 (-24) (Bst.node 816333354874080 124 (Bst.node 816268101792480 (-192) (Bst.node 816007140048780 0 (Bst.leaf) (Bst.leaf)) (Bst.node 816268102025580 (-12) (Bst.leaf) (Bst.leaf))) (Bst.node 816333405456780 6 (Bst.node 816333355107180 0 (Bst.leaf) (Bst.leaf)) (Bst.leaf))) (Bst.node 830047377756780 0 (Bst.node 830047134167280 (-228) (Bst.node 830047075426080 68 (Bst.leaf) (Bst.leaf)) (Bst.leaf)) (Bst.node 830112378857280 (-166) (Bst.node 830112328507680 (-234) (Bst.leaf) (Bst.leaf)) (Bst.leaf))))) (Bst.node 915006948741180 402 (Bst.node 830438954987580 (-3) (Bst.node 830428020499680 (-62) (Bst.node 830362767418080 96 (Bst.node 830112681187980 0 (Bst.leaf) (Bst.leaf)) (Bst.node 830362767651180 6 (Bst.leaf) (Bst.leaf))) (Bst.node 830428071082380 (-3) (Bst.node 830428020732780 0 (Bst.leaf) (Bst.leaf)) (Bst.leaf))) (Bst.node 914996064835980 (-201) (Bst.node 914996014253280 (-118) (Bst.node 830504258457630 12 (Bst.leaf) (Bst.leaf)) (Bst.node 914996014486380 234 (Bst.leaf) (Bst.leaf))) (Bst.node 915006889999980 (-468) (Bst.node 915006889766880 236 (Bst.leaf) (Bst.leaf)) (Bst.leaf)))) (Bst.node 1239565194850830 360 (Bst.node 915072201822780 (-234) (Bst.node 915061317917580 117 (Bst.node 915061317684480 0 (Bst.leaf) (Bst.leaf)) (Bst.node 915061368306030 (-66) (Bst.leaf) (Bst.leaf))) (Bst.node 1239499891380780 (-60) (Bst.node 915072252211230 33 (Bst.leaf) (Bst.leaf)) (Bst.leaf))) (Bst.node 1324133138215980 0 (Bst.node 1253670744388105 (-720) (Bst.node 1253594557006380 120 (Bst.leaf) (Bst.leaf)) (Bst.leaf)) (Bst.node 1338238738141705 120 (Bst.node 1324133188604430 (-60) (Bst.leaf) (Bst.leaf)) (Bst.leaf))))))
def bTree_26 : Bst := Bst.node 633026564981100 0 (Bst.node 308522687853600 (-158) (Bst.node 223497620431200 (-96) (Bst.node 209403256903200 408 (Bst.node 125226781639200 0 (Bst.node 124834961052000 0 (Bst.node 124443442562400 0 (Bst.leaf) (Bst.leaf)) (Bst.node 124835263149600 0 (Bst.leaf) (Bst.leaf))) (Bst.node 209011436316000 (-1632) (Bst.node 125227083969900 0 (Bst.leaf) (Bst.leaf)) (Bst.node 209402954805600 192 (Bst.leaf) (Bst.leaf)))) (Bst.node 209795077723500 0 (Bst.node 209468509984800 (-156) (Bst.node 209468207887200 (-320) (Bst.leaf) (Bst.leaf)) (Bst.node 209794775392800 (-136) (Bst.leaf) (Bst.leaf))) (Bst.node 209860330805100 0 (Bst.node 209860078824000 240 (Bst.leaf) (Bst.leaf)) (Bst.node 223106101941600 816 (Bst.leaf) (Bst.leaf))))) (Bst.node 308065614184800 (-384) (Bst.node 223889441018400 68 (Bst.node 223573749026400 160 (Bst.node 223497922528800 (-204) (Bst.leaf) (Bst.leaf)) (Bst.node 223574051124000 78 (Bst.leaf) (Bst.leaf))) (Bst.node 223965628354800 (-120) (Bst.node 223889743349100 0 (Bst.leaf) (Bst.leaf)) (Bst.node 223965871944300 0 (Bst.leaf) (Bst.leaf)))) (Bst.node 308141742780000 (-56) (Bst.node 308130867266400 832 (Bst.node 308065916282400 (-114) (Bst.leaf) (Bst.leaf)) (Bst.node 308131169364000 (-36) (Bst.leaf) (Bst.leaf))) (Bst.node 308457434772000 558 (Bst.node 308142044877600 (-270) (Bst.leaf) (Bst.leaf)) (Bst.node 308457737102700 (-882) (Bst.leaf) (Bst.leaf)))))) (Bst.node 406728575661600 0 (Bst.node 322236408405600 (-776) (Bst.node 308533865697900 294 (Bst.node 308522990184300 294 (Bst.node 308522738203200 (-142) (Bst.leaf) (Bst.leaf)) (Bst.node 308533622108400 14 (Bst.leaf) (Bst.leaf))) (Bst.node 322160279810400 768 (Bst.node 308599169129100 (-294) (Bst.leaf) (Bst.leaf)) (Bst.node 322160581908000 228 (Bst.leaf) (Bst.leaf)))) (Bst.node 322628228992800 316 (Bst.node 322552100397600 (-1116) (Bst.node 322236710503200 306 (Bst.leaf) (Bst.leaf)) (Bst.node 322552402728300 1764 (Bst.leaf) (Bst.leaf))) (Bst.node 322628531323500 (-588) (Bst.node 322628287734000 128 (Bst.leaf) (Bst.leaf)) (Bst.node 322704718659900 588 (Bst.leaf) (Bst.leaf))))) (Bst.node 407196525077100 516 (Bst.node 406804704256800 (-126) (Bst.node 406793828743200 252 (Bst.node 406793526645600 (-2144) (Bst.leaf) (Bst.leaf)) (Bst.node 406804402159200 1072 (Bst.leaf) (Bst.leaf))) (Bst.node 407185649563500 (-1032) (Bst.node 407185347232800 (-88) (Bst.leaf) (Bst.leaf)) (Bst.node 407196222746400 44 (Bst.leaf) (Bst.leaf)))) (Bst.node 407272712413500 (-516) (Bst.node 407261534569200 472 (Bst.node 407261526177600 (-944) (Bst.leaf) (Bst.leaf)) (Bst.node 407261828508300 258 (Bst.leaf) (Bst.leaf))) (Bst.node 632635046491500 0 (Bst.node 632634744160800 0 (Bst.leaf) (Bst.leaf)) (Bst.node 633026564748000 0 (Bst.leaf) (Bst.leaf))))))) (Bst.node 816322470962400 (-62) (Bst.node 731689224127200 (-76) (Bst.node 717594558734700 0 (Bst.node 717267990996000 98 (Bst.node 717202737914400 (-198) (Bst.node 717202435816800 408 (Bst.leaf) (Bst.leaf)) (Bst.node 717203040245100 0 (Bst.leaf) (Bst.leaf))) (Bst.node 717268293326700 0 (Bst.node 717268041345600 (-126) (Bst.leaf) (Bst.leaf)) (Bst.node 717594558501600 152 (Bst.leaf) (Bst.leaf)))) (Bst.node 731297705870700 0 (Bst.node 731297101442400 (-204) (Bst.node 717659862165900 0 (Bst.leaf) (Bst.leaf)) (Bst.node 731297403540000 99 (Bst.leaf) (Bst.leaf))) (Bst.node 731373590876400 63 (Bst.node 731373532135200 (-49) (Bst.leaf) (Bst.leaf)) (Bst.node 731373834465900 0 (Bst.leaf) (Bst.leaf))))) (Bst.node 815941584630000 114 (Bst.node 815930650375200 68 (Bst.node 731765411696700 0 (Bst.node 731689224360300 0 (Bst.leaf) (Bst.leaf)) (Bst.node 815930348277600 0 (Bst.leaf) (Bst.leaf))) (Bst.node 815930952705900 0 (Bst.node 815930700724800 (-228) (Bst.leaf) (Bst.leaf)) (Bst.node 815941525888800 (-34) (Bst.leaf) (Bst.leaf)))) (Bst.node 816006837711600 (-166) (Bst.node 816006778970400 (-234) (Bst.node 815941828219500 0 (Bst.leaf) (Bst.leaf)) (Bst.node 816006829320000 434 (Bst.leaf) (Bst.leaf))) (Bst.node 816257217880800 96 (Bst.node 816007131650700 0 (Bst.leaf) (Bst.leaf)) (Bst.node 816257218113900 6 (Bst.leaf) (Bst.leaf)))))) (Bst.node 914985180924300 402 (Bst.node 830351883506400 (-192) (Bst.node 816398708920350 12 (Bst.node 816322521545100 (-3) (Bst.node 816322471195500 0 (Bst.leaf) (Bst.leaf)) (Bst.node 816333405450300 (-3) (Bst.leaf) (Bst.leaf))) (Bst.node 830112378850800 (-268) (Bst.node 830112320109600 468 (Bst.leaf) (Bst.leaf)) (Bst.node 830112681181500 0 (Bst.leaf) (Bst.leaf)))) (Bst.node 830428071075900 6 (Bst.node 830428012101600 124 (Bst.node 830351883739500 (-12) (Bst.leaf) (Bst.leaf)) (Bst.node 830428012334700 0 (Bst.leaf) (Bst.leaf))) (Bst.node 914985130341600 236 (Bst.node 830504258457625 (-24) (Bst.leaf) (Bst.leaf)) (Bst.node 914985130574700 (-468) (Bst.leaf) (Bst.leaf))))) (Bst.node 915072252211225 (-66) (Bst.node 915061309286400 0 (Bst.node 914996006088300 234 (Bst.node 914996005855200 (-118) (Bst.leaf) (Bst.leaf)) (Bst.node 914996064829500 (-201) (Bst.leaf) (Bst.leaf))) (Bst.node 915061317911100 117 (Bst.node 915061309519500 (-234) (Bst.leaf) (Bst.leaf)) (Bst.node 915061368299550 33 (Bst.leaf) (Bst.leaf)))) (Bst.node 1239565194850825 360 (Bst.node 1225459645313550 (-720) (Bst.node 1225394341843500 120 (Bst.leaf) (Bst.leaf)) (Bst.node 1239489007469100 (-60) (Bst.leaf) (Bst.leaf))) (Bst.node 1324122304692750 120 (Bst.node 1324122254304300 0 (Bst.leaf) (Bst.leaf)) (Bst.node 1324133188604425 (-60) (Bst.leaf) (Bst.leaf)))))))
def bTree_27 : Bst := Bst.node 731689173738720 (-24) (Bst.node 308457686714220 (-426) (Bst.node 223508445556320 288 (Bst.node 209860330766220 (-480) (Bst.node 139256446125420 0 (Bst.node 125227033581420 0 (Bst.node 125161780499820 0 (Bst.leaf) (Bst.leaf)) (Bst.leaf)) (Bst.node 209795027335020 480 (Bst.node 139332574720620 0 (Bst.leaf) (Bst.leaf)) (Bst.leaf))) (Bst.node 223432619058720 228 (Bst.node 223432316961120 (-240) (Bst.node 223040798471520 (-408) (Bst.leaf) (Bst.leaf)) (Bst.leaf)) (Bst.node 223497872140320 (-126) (Bst.node 223497570042720 288 (Bst.leaf) (Bst.leaf)) (Bst.leaf)))) (Bst.node 223889692960620 (-240) (Bst.node 223824439879020 720 (Bst.node 223824137548320 (-266) (Bst.node 223508747653920 (-126) (Bst.leaf) (Bst.leaf)) (Bst.leaf)) (Bst.node 223889440979520 30 (Bst.node 223889390629920 84 (Bst.leaf) (Bst.leaf)) (Bst.leaf))) (Bst.node 223965871905420 240 (Bst.node 223900568474220 (-240) (Bst.node 223900324884720 30 (Bst.leaf) (Bst.leaf)) (Bst.leaf)) (Bst.node 238071421436220 (-480) (Bst.node 237995234099820 480 (Bst.leaf) (Bst.leaf)) (Bst.leaf))))) (Bst.node 717659862165870 384 (Bst.node 633026564942220 0 (Bst.node 322639415189820 426 (Bst.node 322563227853420 (-426) (Bst.node 308522990145420 426 (Bst.leaf) (Bst.leaf)) (Bst.leaf)) (Bst.node 632961261511020 0 (Bst.node 632569743021420 0 (Bst.leaf) (Bst.leaf)) (Bst.leaf))) (Bst.node 647132114473020 0 (Bst.node 647055927136620 0 (Bst.node 646664408647020 0 (Bst.leaf) (Bst.leaf)) (Bst.leaf)) (Bst.node 717594558695820 (-96) (Bst.node 717594508346220 0 (Bst.leaf) (Bst.leaf)) (Bst.leaf)))) (Bst.node 731297655482220 0 (Bst.node 731297051053920 (-108) (Bst.node 731232402400620 0 (Bst.node 731232100069920 (-60) (Bst.leaf) (Bst.leaf)) (Bst.leaf)) (Bst.node 731297403501120 51 (Bst.node 731297353151520 (-15) (Bst.leaf) (Bst.leaf)) (Bst.leaf))) (Bst.node 731308530995820 0 (Bst.node 731308287406320 51 (Bst.node 731308228665120 (-15) (Bst.leaf) (Bst.leaf)) (Bst.leaf)) (Bst.node 731623920890220 (-96) (Bst.node 731623920657120 172 (Bst.leaf) (Bst.leaf)) (Bst.leaf)))))) (Bst.node 830047377711420 0 (Bst.node 815941534241520 (-6) (Bst.node 745794773852220 (-96) (Bst.node 731700108226620 48 (Bst.node 731689224321420 48 (Bst.node 731689173971820 0 (Bst.leaf) (Bst.leaf)) (Bst.leaf)) (Bst.node 745794715111020 0 (Bst.node 731765411696670 (-192) (Bst.leaf) (Bst.leaf)) (Bst.leaf))) (Bst.node 815930952667020 0 (Bst.node 815930650336320 12 (Bst.node 745870961233945 384 (Bst.leaf) (Bst.leaf)) (Bst.leaf)) (Bst.node 815941525849920 (-6) (Bst.node 815941475500320 10 (Bst.leaf) (Bst.leaf)) (Bst.leaf)))) (Bst.node 816322470923520 0 (Bst.node 816257167725420 (-126) (Bst.node 816257167492320 (-110) (Bst.node 815941828180620 0 (Bst.leaf) (Bst.leaf)) (Bst.leaf)) (Bst.node 816268043239020 252 (Bst.node 816257218075020 219 (Bst.leaf) (Bst.leaf)) (Bst.leaf))) (Bst.node 816333355061820 126 (Bst.node 816322521545070 (-186) (Bst.node 816322471156620 (-63) (Bst.leaf) (Bst.leaf)) (Bst.leaf)) (Bst.node 830047075380720 12 (Bst.node 816333405450270 93 (Bst.leaf) (Bst.leaf)) (Bst.leaf))))) (Bst.node 914996014441020 84 (Bst.node 830428012295820 126 (Bst.node 830362708864620 (-126) (Bst.node 830362708631520 (-110) (Bst.node 830351833351020 252 (Bst.leaf) (Bst.leaf)) (Bst.leaf)) (Bst.node 830428012062720 0 (Bst.node 830362767605820 219 (Bst.leaf) (Bst.leaf)) (Bst.leaf))) (Bst.node 830438954987545 (-186) (Bst.node 830428071075870 93 (Bst.node 830428020687420 (-63) (Bst.leaf) (Bst.leaf)) (Bst.leaf)) (Bst.node 914996006049420 84 (Bst.node 914995955699820 (-24) (Bst.leaf) (Bst.leaf)) (Bst.leaf)))) (Bst.node 1239489007469070 (-60) (Bst.node 1225394291455020 (-168) (Bst.node 915072201822745 (-312) (Bst.node 915061309519470 (-312) (Bst.leaf) (Bst.leaf)) (Bst.leaf)) (Bst.node 1239488957080620 84 (Bst.node 1239423703999020 (-216) (Bst.leaf) (Bst.leaf)) (Bst.leaf))) (Bst.node 1324122254265420 0 (Bst.node 1253594498219820 (-168) (Bst.node 1239499891380745 (-60) (Bst.leaf) (Bst.leaf)) (Bst.leaf)) (Bst.node 1324133138215945 0 (Bst.node 1324122254304270 0 (Bst.leaf) (Bst.leaf)) (Bst.leaf))))))

def bTree (e4 : ℕ) : Bst :=
  match e4 with
  | 50 => bTree_0
  | 80 => bTree_1
  | 85 => bTree_2
  | 110 => bTree_3
  | 115 => bTree_4
  | 120 => bTree_5
  | 230 => bTree_6
  | 260 => bTree_7
  | 265 => bTree_8
  | 290 => bTree_9
  | 295 => bTree_10
  | 300 => bTree_11
  | 325 => bTree_12
  | 330 => bTree_13
  | 440 => bTree_14
  | 445 => bTree_15
  | 470 => bTree_16
  | 475 => bTree_17
  | 480 => bTree_18
  | 505 => bTree_19
  | 510 => bTree_20
  | 540 => bTree_21
  | 650 => bTree_22
  | 655 => bTree_23
  | 660 => bTree_24
  | 685 => bTree_25
  | 690 => bTree_26
  | 720 => bTree_27
  | _ => Bst.leaf

lemma bTree_ok_0 : bstAll (fun k v => beqInt v (bSpec 50 k)) bTree_0 = true := by decide +kernel
lemma bTree_ok_1 : bstAll (fun k v => beqInt v (bSpec 80 k)) bTree_1 = true := by decide +kernel
lemma bTree_ok_2 : bstAll (fun k v => beqInt v (bSpec 85 k)) bTree_2 = true := by decide +kernel
lemma bTree_ok_3 : bstAll (fun k v => beqInt v (bSpec 110 k)) bTree_3 = true := by decide +kernel
lemma bTree_ok_4 : bstAll (fun k v => beqInt v (bSpec 115 k)) bTree_4 = true := by decide +kernel
lemma bTree_ok_5 : bstAll (fun k v => beqInt v (bSpec 120 k)) bTree_5 = true := by decide +kernel
lemma bTree_ok_6 : bstAll (fun k v => beqInt v (bSpec 230 k)) bTree_6 = true := by decide +kernel
lemma bTree_ok_7 : bstAll (fun k v => beqInt v (bSpec 260 k)) bTree_7 = true := by decide +kernel
lemma bTree_ok_8 : bstAll (fun k v => beqInt v (bSpec 265 k)) bTree_8 = true := by decide +kernel
lemma bTree_ok_9 : bstAll (fun k v => beqInt v (bSpec 290 k)) bTree_9 = true := by decide +kernel
lemma bTree_ok_10 : bstAll (fun k v => beqInt v (bSpec 295 k)) bTree_10 = true := by decide +kernel
lemma bTree_ok_11 : bstAll (fun k v => beqInt v (bSpec 300 k)) bTree_11 = true := by decide +kernel
lemma bTree_ok_12 : bstAll (fun k v => beqInt v (bSpec 325 k)) bTree_12 = true := by decide +kernel
lemma bTree_ok_13 : bstAll (fun k v => beqInt v (bSpec 330 k)) bTree_13 = true := by decide +kernel
lemma bTree_ok_14 : bstAll (fun k v => beqInt v (bSpec 440 k)) bTree_14 = true := by decide +kernel
lemma bTree_ok_15 : bstAll (fun k v => beqInt v (bSpec 445 k)) bTree_15 = true := by decide +kernel
lemma bTree_ok_16 : bstAll (fun k v => beqInt v (bSpec 470 k)) bTree_16 = true := by decide +kernel
lemma bTree_ok_17 : bstAll (fun k v => beqInt v (bSpec 475 k)) bTree_17 = true := by decide +kernel
lemma bTree_ok_18 : bstAll (fun k v => beqInt v (bSpec 480 k)) bTree_18 = true := by decide +kernel
lemma bTree_ok_19 : bstAll (fun k v => beqInt v (bSpec 505 k)) bTree_19 = true := by decide +kernel
lemma bTree_ok_20 : bstAll (fun k v => beqInt v (bSpec 510 k)) bTree_20 = true := by decide +kernel
lemma bTree_ok_21 : bstAll (fun k v => beqInt v (bSpec 540 k)) bTree_21 = true := by decide +kernel
lemma bTree_ok_22 : bstAll (fun k v => beqInt v (bSpec 650 k)) bTree_22 = true := by decide +kernel
lemma bTree_ok_23 : bstAll (fun k v => beqInt v (bSpec 655 k)) bTree_23 = true := by decide +kernel
lemma bTree_ok_24 : bstAll (fun k v => beqInt v (bSpec 660 k)) bTree_24 = true := by decide +kernel
lemma bTree_ok_25 : bstAll (fun k v => beqInt v (bSpec 685 k)) bTree_25 = true := by decide +kernel
lemma bTree_ok_26 : bstAll (fun k v => beqInt v (bSpec 690 k)) bTree_26 = true := by decide +kernel
lemma bTree_ok_27 : bstAll (fun k v => beqInt v (bSpec 720 k)) bTree_27 = true := by decide +kernel

lemma bTree_ok (e4 : ℕ) : bstAll (fun k v => beqInt v (bSpec e4 k)) (bTree e4) = true := by
  unfold bTree
  split
  · exact bTree_ok_0
  · exact bTree_ok_1
  · exact bTree_ok_2
  · exact bTree_ok_3
  · exact bTree_ok_4
  · exact bTree_ok_5
  · exact bTree_ok_6
  · exact bTree_ok_7
  · exact bTree_ok_8
  · exact bTree_ok_9
  · exact bTree_ok_10
  · exact bTree_ok_11
  · exact bTree_ok_12
  · exact bTree_ok_13
  · exact bTree_ok_14
  · exact bTree_ok_15
  · exact bTree_ok_16
  · exact bTree_ok_17
  · exact bTree_ok_18
  · exact bTree_ok_19
  · exact bTree_ok_20
  · exact bTree_ok_21
  · exact bTree_ok_22
  · exact bTree_ok_23
  · exact bTree_ok_24
  · exact bTree_ok_25
  · exact bTree_ok_26
  · exact bTree_ok_27
  · rfl

inductive Bst5 where
  | leaf : Bst5
  | node : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℤ → Bst5 → Bst5 → Bst5

def bst5Add (k r0 r1 r2 r3 r4 : ℕ) (v : ℤ) : Bst5 → Bst5
  | .leaf => .node k r0 r1 r2 r3 r4 v .leaf .leaf
  | .node k' a0 a1 a2 a3 a4 v' l r =>
    match Nat.blt k k' with
    | true => .node k' a0 a1 a2 a3 a4 v' (bst5Add k r0 r1 r2 r3 r4 v l) r
    | false => match Nat.beq k k' with
      | true => .node k' a0 a1 a2 a3 a4 (Int.add v' v) l r
      | false => .node k' a0 a1 a2 a3 a4 v' l (bst5Add k r0 r1 r2 r3 r4 v r)

def addPerms (r0 r1 r2 r3 r4 : ℕ) (c : ℤ) : List (ℕ × ℕ × ℕ × ℕ × ℕ) → Bst5 → Bst5
  | [], acc => acc
  | (v0, v1, v2, v3, v4) :: rest, acc =>
    let (s0, s1, s2, s3, s4) := sort5Net (Nat.add r0 v0) (Nat.add r1 v1) (Nat.add r2 v2) (Nat.add r3 v3) (Nat.add r4 v4)
    let nk := pack5 s0 s1 s2 s3 s4
    addPerms r0 r1 r2 r3 r4 c rest (bst5Add nk s0 s1 s2 s3 s4 c acc)

def dpStepAux (ps : List (ℕ × ℕ × ℕ × ℕ × ℕ)) : Bst5 → Bst5 → Bst5
  | .leaf, acc => acc
  | .node _ r0 r1 r2 r3 r4 c l r, acc =>
    let acc1 := dpStepAux ps l acc
    let acc2 := addPerms r0 r1 r2 r3 r4 c ps acc1
    dpStepAux ps r acc2

def dpStep (dp : Bst5) (e : ℕ) : Bst5 := dpStepAux (permsOf e) dp .leaf

def dpInit : Bst5 := .node 0 0 0 0 0 0 1 .leaf .leaf

def checkDotBst (t : Bst) : Bst5 → Option ℤ
  | .leaf => some 0
  | .node k _ _ _ _ _ c l r =>
    match bstLookup t k, checkDotBst t l, checkDotBst t r with
    | some v, some sl, some sr => some (Int.add (Int.mul c v) (Int.add sl sr))
    | _, _, _ => none

def checkGroup (e0 e1 e2 : ℕ) (rest : List (ℕ × ℕ)) : Bool :=
  let d1 := dpStep dpInit e0
  let d2 := dpStep d1 e1
  let d3 := dpStep d2 e2
  rest.all (fun p => match checkDotBst (bTree p.2) (dpStep d3 p.1) with | some z => beqInt z 0 | none => false)

def colGroups_0 : List (ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [(180, 1080, 1080, [(865, 85), (870, 80), (900, 50), (650, 300), (660, 290), (720, 230), (655, 295), (685, 265), (690, 260), (440, 510), (445, 505), (470, 480), (475, 475)]), (180, 1080, 865, [(865, 300), (870, 295), (900, 265), (660, 505), (720, 445), (655, 510), (685, 480), (690, 475)]), (180, 1080, 870, [(870, 290), (900, 260), (650, 510), (720, 440), (655, 505), (685, 475), (690, 470)]), (180, 1080, 900, [(900, 230), (650, 480), (660, 470), (655, 475), (685, 445), (690, 440)]), (180, 1080, 650, [(660, 720), (690, 690)]), (180, 1080, 660, [(685, 685)]), (180, 1080, 720, [(655, 655)]), (180, 1080, 655, [(685, 690)]), (180, 865, 865, [(870, 510), (900, 480), (660, 720), (690, 690)]), (180, 865, 870, [(870, 505), (900, 475), (720, 655), (685, 690)]), (180, 865, 900, [(900, 445), (660, 685), (655, 690)]), (180, 870, 870, [(900, 470), (650, 720), (685, 685)])]
lemma colGroups_ok_0 : colGroups_0.all (fun g => checkGroup g.1 g.2.1 g.2.2.1 g.2.2.2) = true := by decide +kernel

def colGroups_1 : List (ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [(180, 870, 900, [(900, 440), (650, 690), (655, 685)]), (180, 900, 900, [(650, 660), (655, 655)]), (1080, 1080, 145, [(865, 120), (870, 115), (900, 85), (540, 445), (660, 325), (720, 265), (330, 655), (685, 300), (690, 295), (480, 505), (510, 475)]), (1080, 1080, 150, [(865, 115), (870, 110), (900, 80), (540, 440), (650, 330), (720, 260), (325, 655), (685, 295), (690, 290), (470, 510), (505, 475)]), (1080, 1080, 360, [(110, 660), (120, 650), (540, 230), (720, 50), (115, 655), (325, 445), (330, 440), (685, 85), (690, 80), (290, 480), (300, 470), (505, 265), (510, 260), (295, 475)]), (1080, 1080, 900, [(110, 120), (115, 115)]), (1080, 1080, 110, [(540, 480), (720, 300), (330, 690), (510, 510)]), (1080, 1080, 120, [(540, 470), (720, 290), (325, 685), (505, 505)]), (1080, 1080, 540, [(540, 50), (115, 475), (325, 265), (330, 260), (80, 510), (85, 505), (290, 300), (295, 295)]), (1080, 1080, 720, [(115, 295), (325, 85), (330, 80)]), (1080, 1080, 115, [(325, 690), (330, 685), (505, 510)]), (1080, 1080, 325, [(325, 480), (330, 475), (300, 505), (510, 295)])]
lemma colGroups_ok_1 : colGroups_1.all (fun g => checkGroup g.1 g.2.1 g.2.2.1 g.2.2.2) = true := by decide +kernel

def colGroups_2 : List (ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [(1080, 1080, 330, [(330, 470), (290, 510), (505, 295)]), (1080, 145, 865, [(870, 330), (900, 300), (540, 660), (720, 480), (690, 510)]), (1080, 145, 870, [(870, 325), (900, 295), (540, 655), (720, 475), (685, 510), (690, 505)]), (1080, 145, 900, [(900, 265), (660, 505), (720, 445), (655, 510), (685, 480), (690, 475)]), (1080, 145, 660, [(720, 685)]), (1080, 145, 720, [(655, 690)]), (1080, 145, 685, [(690, 690)]), (1080, 150, 865, [(865, 330), (870, 325), (900, 295), (540, 655), (720, 475), (685, 510), (690, 505)]), (1080, 150, 870, [(900, 290), (540, 650), (720, 470), (685, 505)]), (1080, 150, 900, [(900, 260), (650, 510), (720, 440), (655, 505), (685, 475), (690, 470)]), (1080, 150, 650, [(720, 690)]), (1080, 150, 720, [(655, 685)])]
lemma colGroups_ok_2 : colGroups_2.all (fun g => checkGroup g.1 g.2.1 g.2.2.1 g.2.2.2) = true := by decide +kernel

def colGroups_3 : List (ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [(1080, 150, 685, [(685, 690)]), (1080, 360, 865, [(865, 120), (870, 115), (900, 85), (540, 445), (660, 325), (720, 265), (330, 655), (685, 300), (690, 295), (480, 505), (510, 475)]), (1080, 360, 870, [(870, 110), (900, 80), (540, 440), (650, 330), (720, 260), (325, 655), (685, 295), (690, 290), (470, 510), (505, 475)]), (1080, 360, 900, [(900, 50), (650, 300), (660, 290), (720, 230), (655, 295), (685, 265), (690, 260), (440, 510), (445, 505), (470, 480), (475, 475)]), (1080, 360, 540, [(650, 660), (655, 655)]), (1080, 360, 650, [(720, 480), (690, 510)]), (1080, 360, 660, [(720, 470), (685, 505)]), (1080, 360, 720, [(655, 475), (685, 445), (690, 440)]), (1080, 360, 655, [(685, 510), (690, 505)]), (1080, 360, 685, [(685, 480), (690, 475)]), (1080, 360, 690, [(690, 470)]), (1080, 865, 900, [(120, 325), (115, 330)])]
lemma colGroups_ok_3 : colGroups_3.all (fun g => checkGroup g.1 g.2.1 g.2.2.1 g.2.2.2) = true := by decide +kernel

def colGroups_4 : List (ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [(1080, 865, 120, [(540, 685), (720, 505)]), (1080, 865, 540, [(540, 265), (720, 85), (115, 690), (325, 480), (330, 475), (300, 505), (510, 295)]), (1080, 865, 720, [(115, 510), (325, 300), (330, 295)]), (1080, 865, 325, [(330, 690), (510, 510)]), (1080, 865, 330, [(330, 685), (505, 510)]), (1080, 870, 900, [(110, 330), (115, 325)]), (1080, 870, 110, [(540, 690), (720, 510)]), (1080, 870, 540, [(540, 260), (720, 80), (115, 685), (325, 475), (330, 470), (290, 510), (505, 295)]), (1080, 870, 720, [(115, 505), (325, 295), (330, 290)]), (1080, 870, 325, [(325, 690), (330, 685), (505, 510)]), (1080, 870, 330, [(505, 505)]), (1080, 900, 900, [(110, 300), (120, 290), (115, 295), (325, 85), (330, 80)])]
lemma colGroups_ok_4 : colGroups_4.all (fun g => checkGroup g.1 g.2.1 g.2.2.1 g.2.2.2) = true := by decide +kernel

def colGroups_5 : List (ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [(1080, 900, 110, [(540, 660), (720, 480), (690, 510)]), (1080, 900, 120, [(540, 650), (720, 470), (685, 505)]), (1080, 900, 540, [(540, 230), (720, 50), (115, 655), (325, 445), (330, 440), (685, 85), (690, 80), (290, 480), (300, 470), (505, 265), (510, 260), (295, 475)]), (1080, 900, 650, [(330, 330)]), (1080, 900, 660, [(325, 325)]), (1080, 900, 720, [(115, 475), (325, 265), (330, 260), (80, 510), (85, 505), (290, 300), (295, 295)]), (1080, 900, 115, [(685, 510), (690, 505)]), (1080, 900, 325, [(330, 655), (685, 300), (690, 295), (480, 505), (510, 475)]), (1080, 900, 330, [(685, 295), (690, 290), (470, 510), (505, 475)]), (1080, 900, 290, [(510, 510)]), (1080, 900, 300, [(505, 505)]), (1080, 900, 505, [(510, 295)])]
lemma colGroups_ok_5 : colGroups_5.all (fun g => checkGroup g.1 g.2.1 g.2.2.1 g.2.2.2) = true := by decide +kernel

def colGroups_6 : List (ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [(1080, 110, 660, [(720, 720)]), (1080, 110, 720, [(690, 690)]), (1080, 120, 650, [(720, 720)]), (1080, 120, 720, [(685, 685)]), (1080, 540, 540, [(650, 480), (660, 470), (655, 475), (685, 445), (690, 440)]), (1080, 540, 650, [(720, 300), (330, 690), (510, 510)]), (1080, 540, 660, [(720, 290), (325, 685), (505, 505)]), (1080, 540, 720, [(720, 230), (655, 295), (685, 265), (690, 260), (440, 510), (445, 505), (470, 480), (475, 475)]), (1080, 540, 325, [(655, 690)]), (1080, 540, 330, [(655, 685)]), (1080, 540, 655, [(505, 510)]), (1080, 540, 685, [(685, 300), (690, 295), (480, 505), (510, 475)])]
lemma colGroups_ok_6 : colGroups_6.all (fun g => checkGroup g.1 g.2.1 g.2.2.1 g.2.2.2) = true := by decide +kernel

def colGroups_7 : List (ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [(1080, 540, 690, [(690, 290), (470, 510), (505, 475)]), (1080, 650, 720, [(330, 510)]), (1080, 660, 720, [(325, 505)]), (1080, 720, 720, [(720, 50), (115, 655), (325, 445), (330, 440), (685, 85), (690, 80), (290, 480), (300, 470), (505, 265), (510, 260), (295, 475)]), (1080, 720, 115, [(685, 690)]), (1080, 720, 325, [(655, 510), (685, 480), (690, 475)]), (1080, 720, 330, [(655, 505), (685, 475), (690, 470)]), (1080, 720, 685, [(300, 505), (510, 295)]), (1080, 720, 690, [(290, 510), (505, 295)]), (1080, 720, 470, [(510, 510)]), (1080, 720, 480, [(505, 505)]), (1080, 720, 505, [(510, 475)])]
lemma colGroups_ok_7 : colGroups_7.all (fun g => checkGroup g.1 g.2.1 g.2.2.1 g.2.2.2) = true := by decide +kernel

def colGroups_8 : List (ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [(1080, 325, 685, [(690, 510)]), (1080, 325, 690, [(690, 505)]), (1080, 330, 685, [(685, 510), (690, 505)]), (1080, 685, 505, [(510, 510)]), (1080, 690, 505, [(505, 510)]), (145, 865, 870, [(870, 540), (900, 510), (720, 690)]), (145, 865, 900, [(900, 480), (660, 720), (690, 690)]), (145, 870, 870, [(900, 505), (720, 685)]), (145, 870, 900, [(900, 475), (720, 655), (685, 690)]), (145, 900, 900, [(900, 445), (660, 685), (655, 690)]), (150, 865, 865, [(870, 540), (900, 510), (720, 690)]), (150, 865, 870, [(900, 505), (720, 685)])]
lemma colGroups_ok_8 : colGroups_8.all (fun g => checkGroup g.1 g.2.1 g.2.2.1 g.2.2.2) = true := by decide +kernel

def colGroups_9 : List (ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [(150, 865, 900, [(900, 475), (720, 655), (685, 690)]), (150, 870, 900, [(900, 470), (650, 720), (685, 685)]), (150, 900, 900, [(900, 440), (650, 690), (655, 685)]), (360, 865, 865, [(870, 330), (900, 300), (540, 660), (720, 480), (690, 510)]), (360, 865, 870, [(870, 325), (900, 295), (540, 655), (720, 475), (685, 510), (690, 505)]), (360, 865, 900, [(900, 265), (660, 505), (720, 445), (655, 510), (685, 480), (690, 475)]), (360, 865, 660, [(720, 685)]), (360, 865, 720, [(655, 690)]), (360, 865, 685, [(690, 690)]), (360, 870, 870, [(900, 290), (540, 650), (720, 470), (685, 505)]), (360, 870, 900, [(900, 260), (650, 510), (720, 440), (655, 505), (685, 475), (690, 470)]), (360, 870, 650, [(720, 690)])]
lemma colGroups_ok_9 : colGroups_9.all (fun g => checkGroup g.1 g.2.1 g.2.2.1 g.2.2.2) = true := by decide +kernel

def colGroups_10 : List (ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [(360, 870, 720, [(655, 685)]), (360, 870, 685, [(685, 690)]), (360, 900, 900, [(900, 230), (650, 480), (660, 470), (655, 475), (685, 445), (690, 440)]), (360, 900, 650, [(660, 720), (690, 690)]), (360, 900, 660, [(685, 685)]), (360, 900, 720, [(655, 655)]), (360, 900, 655, [(685, 690)]), (865, 865, 900, [(120, 540), (330, 330)]), (865, 865, 120, [(720, 720)]), (865, 865, 540, [(540, 480), (720, 300), (330, 690), (510, 510)]), (865, 865, 720, [(330, 510)]), (865, 870, 900, [(540, 115), (325, 330)])]
lemma colGroups_ok_10 : colGroups_10.all (fun g => checkGroup g.1 g.2.1 g.2.2.1 g.2.2.2) = true := by decide +kernel

def colGroups_11 : List (ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [(865, 870, 540, [(540, 475), (720, 295), (325, 690), (330, 685), (505, 510)]), (865, 870, 720, [(720, 115), (325, 510), (330, 505)]), (865, 900, 900, [(120, 505), (540, 85), (115, 510), (325, 300), (330, 295)]), (865, 900, 120, [(720, 685)]), (865, 900, 540, [(540, 445), (660, 325), (720, 265), (330, 655), (685, 300), (690, 295), (480, 505), (510, 475)]), (865, 900, 720, [(720, 85), (115, 690), (325, 480), (330, 475), (300, 505), (510, 295)]), (865, 900, 325, [(690, 510)]), (865, 900, 330, [(685, 510), (690, 505)]), (865, 900, 505, [(510, 510)]), (865, 540, 540, [(660, 685), (655, 690)]), (865, 540, 660, [(720, 505)]), (865, 540, 720, [(720, 445), (655, 510), (685, 480), (690, 475)])]
lemma colGroups_ok_11 : colGroups_11.all (fun g => checkGroup g.1 g.2.1 g.2.2.1 g.2.2.2) = true := by decide +kernel

def colGroups_12 : List (ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [(865, 540, 685, [(690, 510)]), (865, 540, 690, [(690, 505)]), (865, 660, 720, [(720, 325)]), (865, 720, 720, [(720, 265), (330, 655), (685, 300), (690, 295), (480, 505), (510, 475)]), (865, 720, 325, [(690, 690)]), (865, 720, 330, [(685, 690)]), (865, 720, 685, [(510, 510)]), (865, 720, 690, [(505, 510)]), (870, 870, 900, [(110, 540), (325, 325)]), (870, 870, 110, [(720, 720)]), (870, 870, 540, [(540, 470), (720, 290), (325, 685), (505, 505)]), (870, 870, 720, [(325, 505)])]
lemma colGroups_ok_12 : colGroups_12.all (fun g => checkGroup g.1 g.2.1 g.2.2.1 g.2.2.2) = true := by decide +kernel

def colGroups_13 : List (ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [(870, 900, 900, [(110, 510), (540, 80), (115, 505), (325, 295), (330, 290)]), (870, 900, 110, [(720, 690)]), (870, 900, 540, [(540, 440), (650, 330), (720, 260), (325, 655), (685, 295), (690, 290), (470, 510), (505, 475)]), (870, 900, 720, [(720, 80), (115, 685), (325, 475), (330, 470), (290, 510), (505, 295)]), (870, 900, 325, [(685, 510), (690, 505)]), (870, 900, 330, [(685, 505)]), (870, 900, 505, [(505, 510)]), (870, 540, 540, [(650, 690), (655, 685)]), (870, 540, 650, [(720, 510)]), (870, 540, 720, [(720, 440), (655, 505), (685, 475), (690, 470)]), (870, 540, 685, [(685, 510), (690, 505)]), (870, 650, 720, [(720, 330)])]
lemma colGroups_ok_13 : colGroups_13.all (fun g => checkGroup g.1 g.2.1 g.2.2.1 g.2.2.2) = true := by decide +kernel

def colGroups_14 : List (ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [(870, 720, 720, [(720, 260), (325, 655), (685, 295), (690, 290), (470, 510), (505, 475)]), (870, 720, 325, [(685, 690)]), (870, 720, 330, [(685, 685)]), (870, 720, 685, [(505, 510)]), (870, 720, 690, [(505, 505)]), (900, 900, 900, [(110, 480), (120, 470), (540, 50), (115, 475), (325, 265), (330, 260), (80, 510), (85, 505), (290, 300), (295, 295)]), (900, 900, 110, [(660, 720), (690, 690)]), (900, 900, 120, [(650, 720), (685, 685)]), (900, 900, 540, [(650, 300), (660, 290), (720, 230), (655, 295), (685, 265), (690, 260), (440, 510), (445, 505), (470, 480), (475, 475)]), (900, 900, 650, [(330, 510)]), (900, 900, 660, [(325, 505)]), (900, 900, 720, [(720, 50), (115, 655), (325, 445), (330, 440), (685, 85), (690, 80), (290, 480), (300, 470), (505, 265), (510, 260), (295, 475)])]
lemma colGroups_ok_14 : colGroups_14.all (fun g => checkGroup g.1 g.2.1 g.2.2.1 g.2.2.2) = true := by decide +kernel

def colGroups_15 : List (ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [(900, 900, 115, [(685, 690)]), (900, 900, 325, [(655, 510), (685, 480), (690, 475)]), (900, 900, 330, [(655, 505), (685, 475), (690, 470)]), (900, 900, 685, [(300, 505), (510, 295)]), (900, 900, 690, [(290, 510), (505, 295)]), (900, 900, 470, [(510, 510)]), (900, 900, 480, [(505, 505)]), (900, 900, 505, [(510, 475)]), (900, 540, 540, [(650, 660), (655, 655)]), (900, 540, 650, [(720, 480), (690, 510)]), (900, 540, 660, [(720, 470), (685, 505)]), (900, 540, 720, [(655, 475), (685, 445), (690, 440)])]
lemma colGroups_ok_15 : colGroups_15.all (fun g => checkGroup g.1 g.2.1 g.2.2.1 g.2.2.2) = true := by decide +kernel

def colGroups_16 : List (ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [(900, 540, 655, [(685, 510), (690, 505)]), (900, 540, 685, [(685, 480), (690, 475)]), (900, 540, 690, [(690, 470)]), (900, 650, 720, [(720, 300), (330, 690), (510, 510)]), (900, 660, 720, [(720, 290), (325, 685), (505, 505)]), (900, 720, 720, [(720, 230), (655, 295), (685, 265), (690, 260), (440, 510), (445, 505), (470, 480), (475, 475)]), (900, 720, 325, [(655, 690)]), (900, 720, 330, [(655, 685)]), (900, 720, 655, [(505, 510)]), (900, 720, 685, [(685, 300), (690, 295), (480, 505), (510, 475)]), (900, 720, 690, [(690, 290), (470, 510), (505, 475)]), (900, 325, 685, [(690, 690)])]
lemma colGroups_ok_16 : colGroups_16.all (fun g => checkGroup g.1 g.2.1 g.2.2.1 g.2.2.2) = true := by decide +kernel

def colGroups_17 : List (ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [(900, 330, 685, [(685, 690)]), (900, 685, 685, [(510, 510)]), (900, 685, 690, [(505, 510)]), (900, 690, 690, [(505, 505)]), (540, 650, 660, [(720, 720)]), (540, 650, 720, [(690, 690)]), (540, 660, 720, [(685, 685)]), (540, 720, 720, [(655, 655)]), (540, 720, 655, [(685, 690)]), (540, 685, 685, [(690, 690)]), (650, 720, 720, [(720, 480), (690, 510)]), (660, 720, 720, [(720, 470), (685, 505)])]
lemma colGroups_ok_17 : colGroups_17.all (fun g => checkGroup g.1 g.2.1 g.2.2.1 g.2.2.2) = true := by decide +kernel

def colGroups_18 : List (ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [(720, 720, 720, [(655, 475), (685, 445), (690, 440)]), (720, 720, 655, [(685, 510), (690, 505)]), (720, 720, 685, [(685, 480), (690, 475)]), (720, 720, 690, [(690, 470)]), (720, 685, 685, [(690, 510)]), (720, 685, 690, [(690, 505)])]
lemma colGroups_ok_18 : colGroups_18.all (fun g => checkGroup g.1 g.2.1 g.2.2.1 g.2.2.2) = true := by decide +kernel

def allColGroups : List (ℕ × ℕ × ℕ × List (ℕ × ℕ)) :=
  colGroups_0 ++ colGroups_1 ++ colGroups_2 ++ colGroups_3 ++ colGroups_4 ++ colGroups_5 ++ colGroups_6 ++ colGroups_7 ++ colGroups_8 ++ colGroups_9 ++ colGroups_10 ++ colGroups_11 ++ colGroups_12 ++ colGroups_13 ++ colGroups_14 ++ colGroups_15 ++ colGroups_16 ++ colGroups_17 ++ colGroups_18

lemma allColGroups_ok : allColGroups.all (fun g => checkGroup g.1 g.2.1 g.2.2.1 g.2.2.2) = true := by
  simp only [allColGroups, List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨colGroups_ok_0, colGroups_ok_1⟩, colGroups_ok_2⟩, colGroups_ok_3⟩, colGroups_ok_4⟩, colGroups_ok_5⟩, colGroups_ok_6⟩, colGroups_ok_7⟩, colGroups_ok_8⟩, colGroups_ok_9⟩, colGroups_ok_10⟩, colGroups_ok_11⟩, colGroups_ok_12⟩, colGroups_ok_13⟩, colGroups_ok_14⟩, colGroups_ok_15⟩, colGroups_ok_16⟩, colGroups_ok_17⟩, colGroups_ok_18⟩

def flatColGroups : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  allColGroups.flatMap (fun g => g.2.2.2.map (fun p => (g.1, g.2.1, g.2.2.1, p.1, p.2)))

lemma checkDot_of_mem_flat {e0 e1 e2 e3 e4 : ℕ} (h : (e0, e1, e2, e3, e4) ∈ flatColGroups) :
    checkDotBst (bTree e4) (dpStep (dpStep (dpStep (dpStep dpInit e0) e1) e2) e3) = some 0 := by
  simp only [flatColGroups, List.mem_flatMap, List.mem_map] at h
  rcases h with ⟨⟨a0, a1, a2, rest⟩, hmem, ⟨b3, b4⟩, hbmem, heq⟩
  simp only [Prod.mk.injEq] at heq
  rcases heq with ⟨rfl, rfl, rfl, rfl, rfl⟩
  have h1 := List.all_eq_true.mp allColGroups_ok _ hmem
  simp only [checkGroup, List.all_eq_true] at h1
  have h2 := h1 (b3, b4) hbmem
  cases h3 : checkDotBst (bTree b4) (dpStep (dpStep (dpStep (dpStep dpInit a0) a1) a2) b3) with
  | none => simp [h3] at h2
  | some z =>
    simp only [h3] at h2
    rw [beqInt_eq_true z 0 h2]

def c0 (x : ℕ) : ℕ := Nat.div x 216
def c1 (x : ℕ) : ℕ := Nat.mod (Nat.div x 36) 6
def c2 (x : ℕ) : ℕ := Nat.mod (Nat.div x 6) 6
def c3 (x : ℕ) : ℕ := Nat.mod x 6

def isW14722 (a b c d e : ℕ) : Bool :=
  Nat.beq (c0 a + c0 b + c0 c + c0 d + c0 e) 14 &&
  Nat.beq (c1 a + c1 b + c1 c + c1 d + c1 e) 7 &&
  Nat.beq (c2 a + c2 b + c2 c + c2 d + c2 e) 2 &&
  Nat.beq (c3 a + c3 b + c3 c + c3 d + c3 e) 2

lemma wTree_valid : bstAll (fun k _ =>
    let (a, b, c, d, e) := unpack5 k
    Nat.blt a 1296 && Nat.blt b 1296 && Nat.blt c 1296 && Nat.blt d 1296 && Nat.blt e 1296 &&
    Nat.beq k (pack5 a b c d e) && isW14722 a b c d e) wTree = true := by decide +kernel

def tailsOf : List ℕ → List (ℕ × List ℕ)
  | [] => []
  | x :: xs => (x, x :: xs) :: tailsOf xs

def gen4 (l : List ℕ) : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  (tailsOf l).flatMap fun (a, la) =>
    let a0 := c0 a; let a1 := c1 a; let a2 := c2 a; let a3 := c3 a
    (tailsOf la).flatMap fun (b, lb) =>
      let b0 := Nat.add a0 (c0 b); let b1 := Nat.add a1 (c1 b); let b2 := Nat.add a2 (c2 b); let b3 := Nat.add a3 (c3 b)
      if Nat.ble b0 14 && Nat.ble b1 7 && Nat.ble b2 2 && Nat.ble b3 2 then
        (tailsOf lb).flatMap fun (c, lc) =>
          let d0 := Nat.add b0 (c0 c); let d1 := Nat.add b1 (c1 c); let d2 := Nat.add b2 (c2 c); let d3 := Nat.add b3 (c3 c)
          if Nat.ble 4 d0 && Nat.ble d0 14 && Nat.ble d1 7 && Nat.ble d2 2 && Nat.ble d3 2 then
            lc.filterMap fun d =>
              let e0 := Nat.add d0 (c0 d); let e1 := Nat.add d1 (c1 d); let e2 := Nat.add d2 (c2 d); let e3 := Nat.add d3 (c3 d)
              if Nat.ble 9 e0 && Nat.ble e0 14 && Nat.ble 2 e1 && Nat.ble e1 7 && Nat.ble e2 2 && Nat.ble e3 2 then
                let r0 := Nat.sub 14 e0; let r1 := Nat.sub 7 e1; let r2 := Nat.sub 2 e2; let r3 := Nat.sub 2 e3
                let e := Nat.add (Nat.mul r0 216) (Nat.add (Nat.mul r1 36) (Nat.add (Nat.mul r2 6) r3))
                if Nat.ble (rank36 d) (rank36 e) && Nat.blt (rank36 e) 36 then some (a, b, c, d, e) else none
              else none
          else []
      else []

lemma flatColGroups_eq_gen4 : flatColGroups = gen4 all36 := by decide +kernel
lemma all36_length : all36.length = 36 := by decide
lemma rank36_getElem : ∀ i : Fin 36, rank36 (all36[i.val]'(all36_length.symm ▸ i.isLt)) = i.val := by decide +kernel
lemma all36_complete : ∀ a b c d : Fin 6, a.val + b.val + c.val + d.val = 5 → c.val ≤ 2 → d.val ≤ 2 →
    a.val * 216 + b.val * 36 + c.val * 6 + d.val ∈ all36 := by decide +kernel


def isWt4 (x : ℕ) : Bool := Nat.beq x 216 || Nat.beq x 36 || Nat.beq x 6 || Nat.beq x 1

def validTuple5 (t : ℕ × ℕ × ℕ × ℕ × ℕ) (e : ℕ) : Bool :=
  isWt4 t.1 && isWt4 t.2.1 && isWt4 t.2.2.1 && isWt4 t.2.2.2.1 && isWt4 t.2.2.2.2 &&
  Nat.beq (t.1 + t.2.1 + t.2.2.1 + t.2.2.2.1 + t.2.2.2.2) e

lemma all56_nodup : all56.Nodup := by decide +kernel

lemma permsOf_nodup : ∀ e ∈ all56, (permsOf e).Nodup := by decide +kernel

lemma permsOf_valid : all56.all (fun e => (permsOf e).all (fun t => validTuple5 t e)) = true :=
  by decide +kernel

lemma permsOf_card_sum : (all56.map (fun e => (permsOf e).length)).sum = 1024 :=
  by decide +kernel

lemma all56_complete : ∀ a b c d : Fin 6, a.val + b.val + c.val + d.val = 5 →
    a.val * 216 + b.val * 36 + c.val * 6 + d.val ∈ all56 := by decide +kernel

-- Bst5 evaluation and well-formedness
def bst5Eval (f : ℕ → ℤ) : Bst5 → ℤ
  | .leaf => 0
  | .node k _ _ _ _ _ c l r => c * f k + bst5Eval f l + bst5Eval f r

def bst5WF (bound : ℕ) : Bst5 → Prop
  | .leaf => True
  | .node k r0 r1 r2 r3 r4 _ l r =>
      k = pack5 r0 r1 r2 r3 r4 ∧
      r0 ≤ bound ∧ r1 ≤ bound ∧ r2 ≤ bound ∧ r3 ≤ bound ∧ r4 ≤ bound ∧
      bst5WF bound l ∧ bst5WF bound r

lemma bst5Eval_add (f : ℕ → ℤ) (k r0 r1 r2 r3 r4 : ℕ) (v : ℤ) (t : Bst5) :
    bst5Eval f (bst5Add k r0 r1 r2 r3 r4 v t) = v * f k + bst5Eval f t := by
  induction t with
  | leaf => simp [bst5Add, bst5Eval]
  | node k' a0 a1 a2 a3 a4 v' l r ihl ihr =>
    simp only [bst5Add]
    cases h1 : Nat.blt k k'
    · cases h2 : Nat.beq k k'
      · simp only [bst5Eval, ihr]; ring
      · have hk : k = k' := Nat.eq_of_beq_eq_true h2
        subst hk
        change (v' + v) * f k + bst5Eval f l + bst5Eval f r = v * f k + (v' * f k + bst5Eval f l + bst5Eval f r)
        ring
    · simp only [bst5Eval, ihl]; ring

lemma bst5WF_add {bound k r0 r1 r2 r3 r4 : ℕ} {v : ℤ} {t : Bst5}
    (hk : k = pack5 r0 r1 r2 r3 r4)
    (h0 : r0 ≤ bound) (h1 : r1 ≤ bound) (h2 : r2 ≤ bound) (h3 : r3 ≤ bound) (h4 : r4 ≤ bound)
    (ht : bst5WF bound t) : bst5WF bound (bst5Add k r0 r1 r2 r3 r4 v t) := by
  induction t with
  | leaf => exact ⟨hk, h0, h1, h2, h3, h4, trivial, trivial⟩
  | node k' a0 a1 a2 a3 a4 v' l r ihl ihr =>
    rcases ht with ⟨hk', ha0, ha1, ha2, ha3, ha4, hl, hr⟩
    simp only [bst5Add]
    cases hb1 : Nat.blt k k'
    · cases hb2 : Nat.beq k k'
      · exact ⟨hk', ha0, ha1, ha2, ha3, ha4, hl, ihr hr⟩
      · exact ⟨hk', ha0, ha1, ha2, ha3, ha4, hl, hr⟩
    · exact ⟨hk', ha0, ha1, ha2, ha3, ha4, ihl hl, hr⟩

lemma bst5Eval_addPerms (f : ℕ → ℤ) (r0 r1 r2 r3 r4 : ℕ) (c : ℤ)
    (ps : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (acc : Bst5) :
    bst5Eval f (addPerms r0 r1 r2 r3 r4 c ps acc) =
      c * (ps.map (fun v => f (sort5Key (r0 + v.1) (r1 + v.2.1) (r2 + v.2.2.1) (r3 + v.2.2.2.1) (r4 + v.2.2.2.2)))).sum
        + bst5Eval f acc := by
  induction ps generalizing acc with
  | nil => simp [addPerms]
  | cons hd tl ih =>
    rcases hd with ⟨v0, v1, v2, v3, v4⟩
    change bst5Eval f (addPerms r0 r1 r2 r3 r4 c tl
      (bst5Add (sort5Key (r0 + v0) (r1 + v1) (r2 + v2) (r3 + v3) (r4 + v4))
        (sort5Net (r0 + v0) (r1 + v1) (r2 + v2) (r3 + v3) (r4 + v4)).1
        (sort5Net (r0 + v0) (r1 + v1) (r2 + v2) (r3 + v3) (r4 + v4)).2.1
        (sort5Net (r0 + v0) (r1 + v1) (r2 + v2) (r3 + v3) (r4 + v4)).2.2.1
        (sort5Net (r0 + v0) (r1 + v1) (r2 + v2) (r3 + v3) (r4 + v4)).2.2.2.1
        (sort5Net (r0 + v0) (r1 + v1) (r2 + v2) (r3 + v3) (r4 + v4)).2.2.2.2 c acc)) = _
    rw [ih, bst5Eval_add, List.map_cons, List.sum_cons]
    ring

lemma bst5WF_addPerms {bound r0 r1 r2 r3 r4 : ℕ} {c : ℤ}
    {ps : List (ℕ × ℕ × ℕ × ℕ × ℕ)} {acc : Bst5}
    (hr0 : r0 ≤ bound) (hr1 : r1 ≤ bound) (hr2 : r2 ≤ bound) (hr3 : r3 ≤ bound) (hr4 : r4 ≤ bound)
    (hps : ∀ v ∈ ps, v.1 ≤ 216 ∧ v.2.1 ≤ 216 ∧ v.2.2.1 ≤ 216 ∧ v.2.2.2.1 ≤ 216 ∧ v.2.2.2.2 ≤ 216)
    (hacc : bst5WF (bound + 216) acc) :
    bst5WF (bound + 216) (addPerms r0 r1 r2 r3 r4 c ps acc) := by
  induction ps generalizing acc with
  | nil => exact hacc
  | cons hd tl ih =>
    rcases hd with ⟨v0, v1, v2, v3, v4⟩
    have hv := hps (v0, v1, v2, v3, v4) (by simp)
    dsimp only at hv
    set s := sort5Net (r0 + v0) (r1 + v1) (r2 + v2) (r3 + v3) (r4 + v4)
    have hlt : s.1 < bound + 216 + 1 ∧ s.2.1 < bound + 216 + 1 ∧ s.2.2.1 < bound + 216 + 1 ∧
        s.2.2.2.1 < bound + 216 + 1 ∧ s.2.2.2.2 < bound + 216 + 1 :=
      sort5Net_lt_of_lt (by omega) (by omega) (by omega) (by omega) (by omega)
    change bst5WF (bound + 216) (addPerms r0 r1 r2 r3 r4 c tl
      (bst5Add (pack5 s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2) s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2 c acc))
    exact ih (fun v hmem => hps v (by simp [hmem]))
      (bst5WF_add rfl (by omega) (by omega) (by omega) (by omega) (by omega) hacc)

lemma bst5Eval_dpStepAux (f : ℕ → ℤ) (ps : List (ℕ × ℕ × ℕ × ℕ × ℕ))
    {bound : ℕ} (hbd : bound < 1296) (dp acc : Bst5) (hwf : bst5WF bound dp) :
    bst5Eval f (dpStepAux ps dp acc) =
      bst5Eval (fun k => let r := unpack5 k
        (ps.map (fun v => f (sort5Key (r.1 + v.1) (r.2.1 + v.2.1) (r.2.2.1 + v.2.2.1) (r.2.2.2.1 + v.2.2.2.1) (r.2.2.2.2 + v.2.2.2.2)))).sum) dp
        + bst5Eval f acc := by
  induction dp generalizing acc with
  | leaf => simp [dpStepAux, bst5Eval]
  | node k r0 r1 r2 r3 r4 c l r ihl ihr =>
    rcases hwf with ⟨hk, h0, h1, h2, h3, h4, hl, hr⟩
    simp only [dpStepAux]
    rw [ihr _ hr, bst5Eval_addPerms, ihl _ hl]
    have hunp : unpack5 k = (r0, r1, r2, r3, r4) := by
      rw [hk]; exact unpack5_pack5 r0 r1 r2 r3 r4 (by omega) (by omega) (by omega) (by omega) (by omega)
    simp only [bst5Eval, hunp]
    ring

lemma bst5WF_dpStepAux {bound : ℕ} {ps : List (ℕ × ℕ × ℕ × ℕ × ℕ)} {dp acc : Bst5}
    (hps : ∀ v ∈ ps, v.1 ≤ 216 ∧ v.2.1 ≤ 216 ∧ v.2.2.1 ≤ 216 ∧ v.2.2.2.1 ≤ 216 ∧ v.2.2.2.2 ≤ 216)
    (hdp : bst5WF bound dp) (hacc : bst5WF (bound + 216) acc) :
    bst5WF (bound + 216) (dpStepAux ps dp acc) := by
  induction dp generalizing acc with
  | leaf => exact hacc
  | node k r0 r1 r2 r3 r4 c l r ihl ihr =>
    rcases hdp with ⟨_, h0, h1, h2, h3, h4, hl, hr⟩
    simp only [dpStepAux]
    exact ihr hr (bst5WF_addPerms h0 h1 h2 h3 h4 hps (ihl hl hacc))

lemma checkDotBst_eq (t : Bst) (f : ℕ → ℤ)
    (ht : ∀ k v, bstLookup t k = some v → v = f k)
    (dp : Bst5) (s : ℤ) (h : checkDotBst t dp = some s) :
    bst5Eval f dp = s := by
  induction dp generalizing s with
  | leaf => simp [checkDotBst] at h; simp [bst5Eval, h]
  | node k _ _ _ _ _ c l r ihl ihr =>
    simp only [checkDotBst] at h
    cases hk : bstLookup t k with
    | none => simp [hk] at h
    | some v =>
      cases hl : checkDotBst t l with
      | none => simp [hk, hl] at h
      | some sl =>
        cases hr : checkDotBst t r with
        | none => simp [hk, hl, hr] at h
        | some sr =>
          simp only [hk, hl, hr, Option.some.injEq] at h
          rw [bst5Eval, ihl sl hl, ihr sr hr, ← ht k v hk, ← h]
          change c * v + sl + sr = c * v + (sl + sr)
          ring

lemma permsOf_le216 {e : ℕ} (he : e ∈ all56) :
    ∀ v ∈ permsOf e, v.1 ≤ 216 ∧ v.2.1 ≤ 216 ∧ v.2.2.1 ≤ 216 ∧ v.2.2.2.1 ≤ 216 ∧ v.2.2.2.2 ≤ 216 := by
  have hall := List.all_eq_true.mp permsOf_valid e he
  intro v hv
  have h1 := List.all_eq_true.mp hall v hv
  simp only [validTuple5, isWt4, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at h1
  rcases h1 with ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, _⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

lemma bTree_lookup_eq (e4 k : ℕ) (v : ℤ) (h : bstLookup (bTree e4) k = some v) :
    v = bSpec e4 k :=
  beqInt_eq_true v (bSpec e4 k) (bstLookup_of_all (bTree_ok e4) h)

def fin5Wt : Fin 5 → ℕ
  | ⟨0, _⟩ => 216
  | ⟨1, _⟩ => 36
  | ⟨2, _⟩ => 6
  | ⟨3, _⟩ => 1
  | ⟨4, _⟩ => 1296

def tupleOfFin5 (v : Fin 5 → Fin 4) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  (fin5Wt ⟨(v 0).val, by omega⟩, fin5Wt ⟨(v 1).val, by omega⟩,
   fin5Wt ⟨(v 2).val, by omega⟩, fin5Wt ⟨(v 3).val, by omega⟩,
   fin5Wt ⟨(v 4).val, by omega⟩)

lemma fin5Wt_fin4_inj : Function.Injective (fun x : Fin 4 => fin5Wt ⟨x.val, by omega⟩) := by
  decide

lemma tupleOfFin5_inj : Function.Injective tupleOfFin5 := by
  intro u v h
  simp only [tupleOfFin5, Prod.mk.injEq] at h
  funext r
  fin_cases r
  · exact fin5Wt_fin4_inj h.1
  · exact fin5Wt_fin4_inj h.2.1
  · exact fin5Wt_fin4_inj h.2.2.1
  · exact fin5Wt_fin4_inj h.2.2.2.1
  · exact fin5Wt_fin4_inj h.2.2.2.2

lemma isWt4_exists_fin4 {x : ℕ} (hx : isWt4 x = true) :
    ∃ a : Fin 4, fin5Wt ⟨a.val, by omega⟩ = x := by
  simp only [isWt4, Bool.or_eq_true, Nat.beq_eq] at hx
  rcases hx with ((rfl | rfl) | rfl) | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩

lemma permsOf_toFinset_eq {e : ℕ} (he : e ∈ all56) :
    (permsOf e).toFinset =
      (Finset.univ.filter (fun v : Fin 5 → Fin 4 =>
        ∑ r : Fin 5, fin5Wt ⟨(v r).val, by omega⟩ = e)).image tupleOfFin5 := by
  have hsub : ∀ e' ∈ all56, (permsOf e').toFinset ⊆
      (Finset.univ.filter (fun v : Fin 5 → Fin 4 =>
        ∑ r : Fin 5, fin5Wt ⟨(v r).val, by omega⟩ = e')).image tupleOfFin5 := by
    intro e' he' t ht
    rw [List.mem_toFinset] at ht
    have hv := List.all_eq_true.mp (List.all_eq_true.mp permsOf_valid e' he') t ht
    rcases t with ⟨t0, t1, t2, t3, t4⟩
    simp only [validTuple5, Bool.and_eq_true, Nat.beq_eq] at hv
    rcases hv with ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, hsum⟩
    rcases isWt4_exists_fin4 h0 with ⟨a0, ha0⟩
    rcases isWt4_exists_fin4 h1 with ⟨a1, ha1⟩
    rcases isWt4_exists_fin4 h2 with ⟨a2, ha2⟩
    rcases isWt4_exists_fin4 h3 with ⟨a3, ha3⟩
    rcases isWt4_exists_fin4 h4 with ⟨a4, ha4⟩
    let v : Fin 5 → Fin 4 := fun r =>
      match r with
      | ⟨0, _⟩ => a0
      | ⟨1, _⟩ => a1
      | ⟨2, _⟩ => a2
      | ⟨3, _⟩ => a3
      | ⟨4, _⟩ => a4
    rw [Finset.mem_image]
    refine ⟨v, ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [Fin.sum_univ_five]
      change fin5Wt ⟨a0.val, _⟩ + fin5Wt ⟨a1.val, _⟩ + fin5Wt ⟨a2.val, _⟩ + fin5Wt ⟨a3.val, _⟩ + fin5Wt ⟨a4.val, _⟩ = e'
      rw [ha0, ha1, ha2, ha3, ha4]; exact hsum
    · change (fin5Wt ⟨a0.val, _⟩, fin5Wt ⟨a1.val, _⟩, fin5Wt ⟨a2.val, _⟩, fin5Wt ⟨a3.val, _⟩, fin5Wt ⟨a4.val, _⟩) = _
      rw [ha0, ha1, ha2, ha3, ha4]
  have hcard_le : ∀ e' ∈ all56, (permsOf e').toFinset.card ≤
      ((Finset.univ.filter (fun v : Fin 5 → Fin 4 =>
        ∑ r : Fin 5, fin5Wt ⟨(v r).val, by omega⟩ = e')).image tupleOfFin5).card :=
    fun e' he' => Finset.card_le_card (hsub e' he')
  have hsum_lhs : ∑ e' ∈ all56.toFinset, (permsOf e').toFinset.card = 1024 := by
    rw [List.sum_toFinset _ all56_nodup]
    have h1 : (all56.map fun e' => (permsOf e').toFinset.card) = all56.map fun e' => (permsOf e').length := by
      apply List.map_congr_left
      intro e' he'
      exact List.toFinset_card_of_nodup (permsOf_nodup e' he')
    rw [h1, permsOf_card_sum]
  have hsum_rhs : ∑ e' ∈ all56.toFinset,
      ((Finset.univ.filter (fun v : Fin 5 → Fin 4 =>
        ∑ r : Fin 5, fin5Wt ⟨(v r).val, by omega⟩ = e')).image tupleOfFin5).card ≤ 1024 := by
    have h1 : ∀ e' ∈ all56.toFinset,
        ((Finset.univ.filter (fun v : Fin 5 → Fin 4 =>
          ∑ r : Fin 5, fin5Wt ⟨(v r).val, by omega⟩ = e')).image tupleOfFin5).card =
        (Finset.univ.filter (fun v : Fin 5 → Fin 4 =>
          ∑ r : Fin 5, fin5Wt ⟨(v r).val, by omega⟩ = e')).card :=
      fun e' _ => Finset.card_image_of_injective _ tupleOfFin5_inj
    rw [Finset.sum_congr rfl h1, ← Finset.card_biUnion]
    · calc (all56.toFinset.biUnion _).card ≤ (Finset.univ : Finset (Fin 5 → Fin 4)).card :=
            Finset.card_le_card (Finset.subset_univ _)
          _ = 1024 := by simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]; norm_num
    · intro x _ y _ hxy
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro v hvx hvy
      simp only [Finset.mem_filter] at hvx hvy
      exact hxy (hvx.2.symm.trans hvy.2)
  have hcard_eq : (permsOf e).toFinset.card =
      ((Finset.univ.filter (fun v : Fin 5 → Fin 4 =>
        ∑ r : Fin 5, fin5Wt ⟨(v r).val, by omega⟩ = e)).image tupleOfFin5).card := by
    by_contra hne
    have hlt : (permsOf e).toFinset.card <
        ((Finset.univ.filter (fun v : Fin 5 → Fin 4 =>
          ∑ r : Fin 5, fin5Wt ⟨(v r).val, by omega⟩ = e)).image tupleOfFin5).card :=
      lt_of_le_of_ne (hcard_le e he) hne
    have hstrict := Finset.sum_lt_sum (fun e' he' => hcard_le e' (List.mem_toFinset.mp he'))
      ⟨e, List.mem_toFinset.mpr he, hlt⟩
    omega
  exact Finset.eq_of_subset_of_card_le (hsub e he) (le_of_eq hcard_eq.symm)

lemma sum_permsOf_eq_fin4 {e : ℕ} (he : e ∈ all56) (F : (ℕ × ℕ × ℕ × ℕ × ℕ) → ℤ) :
    ((permsOf e).map F).sum =
      ∑ v ∈ Finset.univ.filter (fun v : Fin 5 → Fin 4 =>
        ∑ r : Fin 5, fin5Wt ⟨(v r).val, by omega⟩ = e), F (tupleOfFin5 v) := by
  have h1 : ((permsOf e).map F).sum = ∑ t ∈ (permsOf e).toFinset, F t :=
    (List.sum_toFinset F (permsOf_nodup e he)).symm
  rw [h1, permsOf_toFinset_eq he, Finset.sum_image (fun x _ y _ h => tupleOfFin5_inj h)]

lemma sum_fin4_perm {e : ℕ} (F : (Fin 5 → ℕ) → ℤ)
    (hF : ∀ (g : Fin 5 → ℕ) (σ : Equiv.Perm (Fin 5)), F (g ∘ σ) = F g)
    (r : Fin 5 → ℕ) (σ : Equiv.Perm (Fin 5)) :
    ∑ v ∈ Finset.univ.filter (fun v : Fin 5 → Fin 4 => ∑ i : Fin 5, fin5Wt ⟨(v i).val, by omega⟩ = e),
        F (fun i => r (σ i) + fin5Wt ⟨(v i).val, by omega⟩) =
    ∑ v ∈ Finset.univ.filter (fun v : Fin 5 → Fin 4 => ∑ i : Fin 5, fin5Wt ⟨(v i).val, by omega⟩ = e),
        F (fun i => r i + fin5Wt ⟨(v i).val, by omega⟩) := by
  refine Finset.sum_bij (fun v _ => v ∘ σ.symm) ?_ ?_ ?_ ?_
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    rw [← hv]
    exact Equiv.sum_comp σ.symm (fun i => fin5Wt ⟨(v i).val, by omega⟩)
  · intro u _ v _ h
    funext i
    have := congr_fun h (σ i)
    simpa using this
  · intro v hv
    refine ⟨v ∘ σ, ?_, by funext i; simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    rw [← hv]
    exact Equiv.sum_comp σ (fun i => fin5Wt ⟨(v i).val, by omega⟩)
  · intro v _
    have := hF (fun i => r i + fin5Wt ⟨(v (σ.symm i)).val, by omega⟩) σ
    simpa [Function.comp_def] using this

lemma sum_permsOf_cswap {e : ℕ}
    (F : (Fin 5 → ℕ) → ℤ)
    (hF : ∀ (g : Fin 5 → ℕ) (σ : Equiv.Perm (Fin 5)), F (g ∘ σ) = F g)
    (r : Fin 5 → ℕ) (i j : Fin 5) :
    let r' : Fin 5 → ℕ := fun k => if k = i then min (r i) (r j) else if k = j then max (r i) (r j) else r k
    ∑ v ∈ Finset.univ.filter (fun v : Fin 5 → Fin 4 => ∑ t : Fin 5, fin5Wt ⟨(v t).val, by omega⟩ = e),
        F (fun t => r' t + fin5Wt ⟨(v t).val, by omega⟩) =
    ∑ v ∈ Finset.univ.filter (fun v : Fin 5 → Fin 4 => ∑ t : Fin 5, fin5Wt ⟨(v t).val, by omega⟩ = e),
        F (fun t => r t + fin5Wt ⟨(v t).val, by omega⟩) := by
  dsimp only
  rcases le_total (r i) (r j) with hle | hle
  · have hreq : ∀ k, (if k = i then min (r i) (r j) else if k = j then max (r i) (r j) else r k) = r k := by
      intro k; split_ifs with h1 h2
      · subst h1; exact min_eq_left hle
      · subst h2; exact max_eq_right hle
      · rfl
    simp_rw [hreq]
  · have hreq : ∀ k, (if k = i then min (r i) (r j) else if k = j then max (r i) (r j) else r k) = r (Equiv.swap i j k) := by
      intro k; split_ifs with h1 h2
      · subst h1; rw [Equiv.swap_apply_left, min_eq_right hle]
      · subst h2; rw [Equiv.swap_apply_right, max_eq_left hle]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    simp_rw [hreq]
    exact sum_fin4_perm F hF r (Equiv.swap i j)

def toFn5 (a b c d e : ℕ) : Fin 5 → ℕ
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c
  | ⟨3, _⟩ => d
  | ⟨4, _⟩ => e

lemma sum_permsOf_sort5Net {e : ℕ} (he : e ∈ all56)
    (F : (Fin 5 → ℕ) → ℤ)
    (hF : ∀ (g : Fin 5 → ℕ) (σ : Equiv.Perm (Fin 5)), F (g ∘ σ) = F g)
    (a b c d e' : ℕ) :
    let s := sort5Net a b c d e'
    ((permsOf e).map (fun v => F (toFn5 (s.1 + v.1) (s.2.1 + v.2.1) (s.2.2.1 + v.2.2.1)
        (s.2.2.2.1 + v.2.2.2.1) (s.2.2.2.2 + v.2.2.2.2)))).sum =
    ((permsOf e).map (fun v => F (toFn5 (a + v.1) (b + v.2.1) (c + v.2.2.1)
        (d + v.2.2.2.1) (e' + v.2.2.2.2)))).sum := by
  dsimp only
  rw [sum_permsOf_eq_fin4 he, sum_permsOf_eq_fin4 he]
  have hcongr : ∀ x0 x1 x2 x3 x4 : ℕ,
      ∑ v ∈ Finset.univ.filter (fun v : Fin 5 → Fin 4 => ∑ t : Fin 5, fin5Wt ⟨(v t).val, by omega⟩ = e),
        F (toFn5 (x0 + (tupleOfFin5 v).1) (x1 + (tupleOfFin5 v).2.1) (x2 + (tupleOfFin5 v).2.2.1)
          (x3 + (tupleOfFin5 v).2.2.2.1) (x4 + (tupleOfFin5 v).2.2.2.2)) =
      ∑ v ∈ Finset.univ.filter (fun v : Fin 5 → Fin 4 => ∑ t : Fin 5, fin5Wt ⟨(v t).val, by omega⟩ = e),
        F (fun t => toFn5 x0 x1 x2 x3 x4 t + fin5Wt ⟨(v t).val, by omega⟩) := by
    intro x0 x1 x2 x3 x4
    refine Finset.sum_congr rfl fun v _ => congrArg F ?_
    funext t; fin_cases t <;> rfl
  rw [hcongr, hcongr]
  have hswap01 : ∀ x0 x1 x2 x3 x4 : ℕ,
      ∑ v ∈ Finset.univ.filter (fun v : Fin 5 → Fin 4 => ∑ t : Fin 5, fin5Wt ⟨(v t).val, by omega⟩ = e),
        F (fun t => toFn5 (min x0 x1) (max x0 x1) x2 x3 x4 t + fin5Wt ⟨(v t).val, by omega⟩) =
      ∑ v ∈ Finset.univ.filter (fun v : Fin 5 → Fin 4 => ∑ t : Fin 5, fin5Wt ⟨(v t).val, by omega⟩ = e),
        F (fun t => toFn5 x0 x1 x2 x3 x4 t + fin5Wt ⟨(v t).val, by omega⟩) := by
    intro x0 x1 x2 x3 x4
    refine (Finset.sum_congr rfl fun v _ => congrArg F ?_).trans (sum_permsOf_cswap F hF (toFn5 x0 x1 x2 x3 x4) 0 1)
    funext t; fin_cases t <;> simp [toFn5]
  have hswap23 : ∀ x0 x1 x2 x3 x4 : ℕ,
      ∑ v ∈ Finset.univ.filter (fun v : Fin 5 → Fin 4 => ∑ t : Fin 5, fin5Wt ⟨(v t).val, by omega⟩ = e),
        F (fun t => toFn5 x0 x1 (min x2 x3) (max x2 x3) x4 t + fin5Wt ⟨(v t).val, by omega⟩) =
      ∑ v ∈ Finset.univ.filter (fun v : Fin 5 → Fin 4 => ∑ t : Fin 5, fin5Wt ⟨(v t).val, by omega⟩ = e),
        F (fun t => toFn5 x0 x1 x2 x3 x4 t + fin5Wt ⟨(v t).val, by omega⟩) := by
    intro x0 x1 x2 x3 x4
    refine (Finset.sum_congr rfl fun v _ => congrArg F ?_).trans (sum_permsOf_cswap F hF (toFn5 x0 x1 x2 x3 x4) 2 3)
    funext t; fin_cases t <;> simp [toFn5]
  have hswap02 : ∀ x0 x1 x2 x3 x4 : ℕ,
      ∑ v ∈ Finset.univ.filter (fun v : Fin 5 → Fin 4 => ∑ t : Fin 5, fin5Wt ⟨(v t).val, by omega⟩ = e),
        F (fun t => toFn5 (min x0 x2) x1 (max x0 x2) x3 x4 t + fin5Wt ⟨(v t).val, by omega⟩) =
      ∑ v ∈ Finset.univ.filter (fun v : Fin 5 → Fin 4 => ∑ t : Fin 5, fin5Wt ⟨(v t).val, by omega⟩ = e),
        F (fun t => toFn5 x0 x1 x2 x3 x4 t + fin5Wt ⟨(v t).val, by omega⟩) := by
    intro x0 x1 x2 x3 x4
    refine (Finset.sum_congr rfl fun v _ => congrArg F ?_).trans (sum_permsOf_cswap F hF (toFn5 x0 x1 x2 x3 x4) 0 2)
    funext t; fin_cases t <;> simp [toFn5]
  have hswap13 : ∀ x0 x1 x2 x3 x4 : ℕ,
      ∑ v ∈ Finset.univ.filter (fun v : Fin 5 → Fin 4 => ∑ t : Fin 5, fin5Wt ⟨(v t).val, by omega⟩ = e),
        F (fun t => toFn5 x0 (min x1 x3) x2 (max x1 x3) x4 t + fin5Wt ⟨(v t).val, by omega⟩) =
      ∑ v ∈ Finset.univ.filter (fun v : Fin 5 → Fin 4 => ∑ t : Fin 5, fin5Wt ⟨(v t).val, by omega⟩ = e),
        F (fun t => toFn5 x0 x1 x2 x3 x4 t + fin5Wt ⟨(v t).val, by omega⟩) := by
    intro x0 x1 x2 x3 x4
    refine (Finset.sum_congr rfl fun v _ => congrArg F ?_).trans (sum_permsOf_cswap F hF (toFn5 x0 x1 x2 x3 x4) 1 3)
    funext t; fin_cases t <;> simp [toFn5]
  have hswap12 : ∀ x0 x1 x2 x3 x4 : ℕ,
      ∑ v ∈ Finset.univ.filter (fun v : Fin 5 → Fin 4 => ∑ t : Fin 5, fin5Wt ⟨(v t).val, by omega⟩ = e),
        F (fun t => toFn5 x0 (min x1 x2) (max x1 x2) x3 x4 t + fin5Wt ⟨(v t).val, by omega⟩) =
      ∑ v ∈ Finset.univ.filter (fun v : Fin 5 → Fin 4 => ∑ t : Fin 5, fin5Wt ⟨(v t).val, by omega⟩ = e),
        F (fun t => toFn5 x0 x1 x2 x3 x4 t + fin5Wt ⟨(v t).val, by omega⟩) := by
    intro x0 x1 x2 x3 x4
    refine (Finset.sum_congr rfl fun v _ => congrArg F ?_).trans (sum_permsOf_cswap F hF (toFn5 x0 x1 x2 x3 x4) 1 2)
    funext t; fin_cases t <;> simp [toFn5]
  have hswap34 : ∀ x0 x1 x2 x3 x4 : ℕ,
      ∑ v ∈ Finset.univ.filter (fun v : Fin 5 → Fin 4 => ∑ t : Fin 5, fin5Wt ⟨(v t).val, by omega⟩ = e),
        F (fun t => toFn5 x0 x1 x2 (min x3 x4) (max x3 x4) t + fin5Wt ⟨(v t).val, by omega⟩) =
      ∑ v ∈ Finset.univ.filter (fun v : Fin 5 → Fin 4 => ∑ t : Fin 5, fin5Wt ⟨(v t).val, by omega⟩ = e),
        F (fun t => toFn5 x0 x1 x2 x3 x4 t + fin5Wt ⟨(v t).val, by omega⟩) := by
    intro x0 x1 x2 x3 x4
    refine (Finset.sum_congr rfl fun v _ => congrArg F ?_).trans (sum_permsOf_cswap F hF (toFn5 x0 x1 x2 x3 x4) 3 4)
    funext t; fin_cases t <;> simp [toFn5]
  dsimp only [sort5Net]
  simp only [minN_eq, maxN_eq]
  rw [hswap01, hswap12, hswap23, hswap34, hswap12, hswap13, hswap02, hswap23, hswap01]

lemma sort5Key_perm_fn (g : Fin 5 → ℕ) (σ : Equiv.Perm (Fin 5)) :
    sort5Key (g (σ 0)) (g (σ 1)) (g (σ 2)) (g (σ 3)) (g (σ 4)) =
      sort5Key (g 0) (g 1) (g 2) (g 3) (g 4) := by
  unfold sort5Key
  have hm : ({g (σ 0), g (σ 1), g (σ 2), g (σ 3), g (σ 4)} : Multiset ℕ) =
      {g 0, g 1, g 2, g 3, g 4} := by
    have h1 : ∀ f : Fin 5 → ℕ, ({f 0, f 1, f 2, f 3, f 4} : Multiset ℕ) = Finset.univ.val.map f := by
      intro f
      have hu : (Finset.univ : Finset (Fin 5)).val = {0, 1, 2, 3, 4} := by decide
      rw [hu]; simp
    change ({(g ∘ σ) 0, (g ∘ σ) 1, (g ∘ σ) 2, (g ∘ σ) 3, (g ∘ σ) 4} : Multiset ℕ) = _
    rw [h1 (g ∘ σ), h1 g, ← Multiset.map_map]
    congr 1
    have hbij : (Finset.univ.map σ.toEmbedding).val = (Finset.univ : Finset (Fin 5)).val := by
      congr 1; ext x; simp
    simpa [Finset.map_val] using hbij
  rw [sort5Net_eq_of_multiset_eq hm]

def fCodes (e0 e1 e2 e3 e4 : ℕ) : ℤ :=
  ((permsOf e0).map fun v0 =>
    ((permsOf e1).map fun v1 =>
      ((permsOf e2).map fun v2 =>
        ((permsOf e3).map fun v3 =>
          ((permsOf e4).map fun v4 =>
            wVal (sort5Key
              (v0.1 + v1.1 + v2.1 + v3.1 + v4.1)
              (v0.2.1 + v1.2.1 + v2.2.1 + v3.2.1 + v4.2.1)
              (v0.2.2.1 + v1.2.2.1 + v2.2.2.1 + v3.2.2.1 + v4.2.2.1)
              (v0.2.2.2.1 + v1.2.2.2.1 + v2.2.2.2.1 + v3.2.2.2.1 + v4.2.2.2.1)
              (v0.2.2.2.2 + v1.2.2.2.2 + v2.2.2.2.2 + v3.2.2.2.2 + v4.2.2.2.2))).sum).sum).sum).sum).sum

def f4Fn (g : Fin 5 → ℕ) : ℤ :=
  wVal (sort5Key (g 0) (g 1) (g 2) (g 3) (g 4))

def dpFn (e : ℕ) (F : (Fin 5 → ℕ) → ℤ) (g : Fin 5 → ℕ) : ℤ :=
  ∑ v ∈ Finset.univ.filter (fun v : Fin 5 → Fin 4 => ∑ i : Fin 5, fin5Wt ⟨(v i).val, by omega⟩ = e),
    F (fun i => g i + fin5Wt ⟨(v i).val, by omega⟩)

lemma f4Fn_perm (g : Fin 5 → ℕ) (σ : Equiv.Perm (Fin 5)) : f4Fn (g ∘ σ) = f4Fn g :=
  congrArg wVal (sort5Key_perm_fn g σ)

lemma dpFn_perm {e : ℕ} {F : (Fin 5 → ℕ) → ℤ}
    (hF : ∀ (g : Fin 5 → ℕ) (σ : Equiv.Perm (Fin 5)), F (g ∘ σ) = F g)
    (g : Fin 5 → ℕ) (σ : Equiv.Perm (Fin 5)) : dpFn e F (g ∘ σ) = dpFn e F g :=
  sum_fin4_perm F hF g σ

lemma dpFn_eq_permsOf {e : ℕ} (he : e ∈ all56) (F : (Fin 5 → ℕ) → ℤ) (a b c d e' : ℕ) :
    ((permsOf e).map fun v => F (toFn5 (a + v.1) (b + v.2.1) (c + v.2.2.1) (d + v.2.2.2.1) (e' + v.2.2.2.2))).sum =
      dpFn e F (toFn5 a b c d e') := by
  rw [sum_permsOf_eq_fin4 he, dpFn]
  refine Finset.sum_congr rfl fun v _ => congrArg F ?_
  funext t; fin_cases t <;> rfl

lemma dpFn_sort5Net {e : ℕ} (he : e ∈ all56) (F : (Fin 5 → ℕ) → ℤ)
    (hF : ∀ (g : Fin 5 → ℕ) (σ : Equiv.Perm (Fin 5)), F (g ∘ σ) = F g)
    (a b c d e' : ℕ) :
    let s := sort5Net a b c d e'
    dpFn e F (toFn5 s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2) = dpFn e F (toFn5 a b c d e') := by
  dsimp only
  rw [← dpFn_eq_permsOf he, ← dpFn_eq_permsOf he]
  exact sum_permsOf_sort5Net he F hF a b c d e'

lemma unpack5_sort5Key {a b c d e : ℕ} (ha : a < 1296) (hb : b < 1296) (hc : c < 1296)
    (hd : d < 1296) (he : e < 1296) :
    unpack5 (sort5Key a b c d e) = sort5Net a b c d e := by
  have hlt := sort5Net_lt_of_lt ha hb hc hd he
  unfold sort5Key
  exact unpack5_pack5 _ _ _ _ _ hlt.1 hlt.2.1 hlt.2.2.1 hlt.2.2.2.1 hlt.2.2.2.2

lemma fCodes_eq_bst5Eval {e0 e1 e2 e3 e4 : ℕ}
    (h0 : e0 ∈ all56) (h1 : e1 ∈ all56) (h2 : e2 ∈ all56) (h3 : e3 ∈ all56) (h4 : e4 ∈ all56) :
    fCodes e0 e1 e2 e3 e4 =
      bst5Eval (bSpec e4) (dpStep (dpStep (dpStep (dpStep dpInit e0) e1) e2) e3) := by
  have hwf0 : bst5WF 0 dpInit := ⟨rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, trivial, trivial⟩
  have hwf1 : bst5WF 216 (dpStep dpInit e0) :=
    bst5WF_dpStepAux (permsOf_le216 h0) hwf0 trivial
  have hwf2 : bst5WF 432 (dpStep (dpStep dpInit e0) e1) :=
    bst5WF_dpStepAux (permsOf_le216 h1) hwf1 trivial
  have hwf3 : bst5WF 648 (dpStep (dpStep (dpStep dpInit e0) e1) e2) :=
    bst5WF_dpStepAux (permsOf_le216 h2) hwf2 trivial
  simp only [dpStep] at hwf1 hwf2 hwf3 ⊢
  rw [bst5Eval_dpStepAux _ _ (by omega) _ _ hwf3]
  rw [bst5Eval_dpStepAux _ _ (by omega) _ _ hwf2]
  rw [bst5Eval_dpStepAux _ _ (by omega) _ _ hwf1]
  rw [bst5Eval_dpStepAux _ _ (by omega) _ _ hwf0]
  simp only [bst5Eval, dpInit, one_mul, add_zero]
  have hunp0 : unpack5 0 = (0, 0, 0, 0, 0) := by decide
  rw [hunp0]
  have hbSpec_eq : ∀ a b c d e' : ℕ, a < 1296 → b < 1296 → c < 1296 → d < 1296 → e' < 1296 →
      bSpec e4 (sort5Key a b c d e') = dpFn e4 f4Fn (toFn5 a b c d e') := by
    intro a b c d e' ha hb hc hd he'
    unfold bSpec
    rw [unpack5_sort5Key ha hb hc hd he']
    dsimp only
    rw [bSpecAux_eq_sum, zero_add]
    have hs := sum_permsOf_sort5Net h4 f4Fn f4Fn_perm a b c d e'
    exact hs.trans (dpFn_eq_permsOf h4 f4Fn a b c d e')
  have hstep3 : ∀ a b c d e' : ℕ, a ≤ 648 → b ≤ 648 → c ≤ 648 → d ≤ 648 → e' ≤ 648 →
      ((permsOf e3).map fun v3 => bSpec e4 (sort5Key (a + v3.1) (b + v3.2.1) (c + v3.2.2.1) (d + v3.2.2.2.1) (e' + v3.2.2.2.2))).sum =
      dpFn e3 (dpFn e4 f4Fn) (toFn5 a b c d e') := by
    intro a b c d e' ha hb hc hd he'
    rw [← dpFn_eq_permsOf h3 (dpFn e4 f4Fn) a b c d e']
    apply congrArg List.sum; apply List.map_congr_left
    intro v3 hv3
    have hle := permsOf_le216 h3 v3 hv3
    exact hbSpec_eq _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
  have hstep2 : ∀ a b c d e' : ℕ, a ≤ 432 → b ≤ 432 → c ≤ 432 → d ≤ 432 → e' ≤ 432 →
      ((permsOf e2).map fun v2 =>
        let r := unpack5 (sort5Key (a + v2.1) (b + v2.2.1) (c + v2.2.2.1) (d + v2.2.2.2.1) (e' + v2.2.2.2.2))
        ((permsOf e3).map fun v3 => bSpec e4 (sort5Key (r.1 + v3.1) (r.2.1 + v3.2.1) (r.2.2.1 + v3.2.2.1) (r.2.2.2.1 + v3.2.2.2.1) (r.2.2.2.2 + v3.2.2.2.2))).sum).sum =
      dpFn e2 (dpFn e3 (dpFn e4 f4Fn)) (toFn5 a b c d e') := by
    intro a b c d e' ha hb hc hd he'
    rw [← dpFn_eq_permsOf h2 (dpFn e3 (dpFn e4 f4Fn)) a b c d e']
    apply congrArg List.sum; apply List.map_congr_left
    intro v2 hv2
    have hle := permsOf_le216 h2 v2 hv2
    have hlt := sort5Net_lt_of_lt (M := 649) (a := a + v2.1) (b := b + v2.2.1) (c := c + v2.2.2.1) (d := d + v2.2.2.2.1) (e := e' + v2.2.2.2.2)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    dsimp only
    rw [unpack5_sort5Key (a := a + v2.1) (b := b + v2.2.1) (c := c + v2.2.2.1) (d := d + v2.2.2.2.1) (e := e' + v2.2.2.2.2)
      (by omega) (by omega) (by omega) (by omega) (by omega)]
    rw [hstep3 _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact dpFn_sort5Net h3 (dpFn e4 f4Fn) (dpFn_perm f4Fn_perm) (a + v2.1) (b + v2.2.1) (c + v2.2.2.1) (d + v2.2.2.2.1) (e' + v2.2.2.2.2)
  have hstep1 : ∀ a b c d e' : ℕ, a ≤ 216 → b ≤ 216 → c ≤ 216 → d ≤ 216 → e' ≤ 216 →
      ((permsOf e1).map fun v1 =>
        let r := unpack5 (sort5Key (a + v1.1) (b + v1.2.1) (c + v1.2.2.1) (d + v1.2.2.2.1) (e' + v1.2.2.2.2))
        ((permsOf e2).map fun v2 =>
          let r2 := unpack5 (sort5Key (r.1 + v2.1) (r.2.1 + v2.2.1) (r.2.2.1 + v2.2.2.1) (r.2.2.2.1 + v2.2.2.2.1) (r.2.2.2.2 + v2.2.2.2.2))
          ((permsOf e3).map fun v3 => bSpec e4 (sort5Key (r2.1 + v3.1) (r2.2.1 + v3.2.1) (r2.2.2.1 + v3.2.2.1) (r2.2.2.2.1 + v3.2.2.2.1) (r2.2.2.2.2 + v3.2.2.2.2))).sum).sum).sum =
      dpFn e1 (dpFn e2 (dpFn e3 (dpFn e4 f4Fn))) (toFn5 a b c d e') := by
    intro a b c d e' ha hb hc hd he'
    rw [← dpFn_eq_permsOf h1 (dpFn e2 (dpFn e3 (dpFn e4 f4Fn))) a b c d e']
    apply congrArg List.sum; apply List.map_congr_left
    intro v1 hv1
    have hle := permsOf_le216 h1 v1 hv1
    have hlt := sort5Net_lt_of_lt (M := 433) (a := a + v1.1) (b := b + v1.2.1) (c := c + v1.2.2.1) (d := d + v1.2.2.2.1) (e := e' + v1.2.2.2.2)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    dsimp only
    rw [unpack5_sort5Key (a := a + v1.1) (b := b + v1.2.1) (c := c + v1.2.2.1) (d := d + v1.2.2.2.1) (e := e' + v1.2.2.2.2)
      (by omega) (by omega) (by omega) (by omega) (by omega)]
    rw [hstep2 _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact dpFn_sort5Net h2 (dpFn e3 (dpFn e4 f4Fn)) (dpFn_perm (dpFn_perm f4Fn_perm)) (a + v1.1) (b + v1.2.1) (c + v1.2.2.1) (d + v1.2.2.2.1) (e' + v1.2.2.2.2)
  symm
  trans dpFn e0 (dpFn e1 (dpFn e2 (dpFn e3 (dpFn e4 f4Fn)))) (toFn5 0 0 0 0 0)
  · rw [← dpFn_eq_permsOf h0 (dpFn e1 (dpFn e2 (dpFn e3 (dpFn e4 f4Fn)))) 0 0 0 0 0]
    apply congrArg List.sum; apply List.map_congr_left
    intro v0 hv0
    have hle := permsOf_le216 h0 v0 hv0
    have hlt := sort5Net_lt_of_lt (M := 217) (a := 0 + v0.1) (b := 0 + v0.2.1) (c := 0 + v0.2.2.1) (d := 0 + v0.2.2.2.1) (e := 0 + v0.2.2.2.2)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    dsimp only
    rw [unpack5_sort5Key (a := 0 + v0.1) (b := 0 + v0.2.1) (c := 0 + v0.2.2.1) (d := 0 + v0.2.2.2.1) (e := 0 + v0.2.2.2.2)
      (by omega) (by omega) (by omega) (by omega) (by omega)]
    rw [hstep1 _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact dpFn_sort5Net h1 (dpFn e2 (dpFn e3 (dpFn e4 f4Fn))) (dpFn_perm (dpFn_perm (dpFn_perm f4Fn_perm)))
      (0 + v0.1) (0 + v0.2.1) (0 + v0.2.2.1) (0 + v0.2.2.2.1) (0 + v0.2.2.2.2)
  · unfold fCodes
    rw [← dpFn_eq_permsOf h0]
    apply congrArg List.sum; apply List.map_congr_left; intro v0 _
    rw [← dpFn_eq_permsOf h1]
    apply congrArg List.sum; apply List.map_congr_left; intro v1 _
    rw [← dpFn_eq_permsOf h2]
    apply congrArg List.sum; apply List.map_congr_left; intro v2 _
    rw [← dpFn_eq_permsOf h3]
    apply congrArg List.sum; apply List.map_congr_left; intro v3 _
    rw [← dpFn_eq_permsOf h4]
    apply congrArg List.sum; apply List.map_congr_left; intro v4 _
    simp only [f4Fn, toFn5, Nat.zero_add]

lemma fCodes_eq_zero_of_mem_flat {e0 e1 e2 e3 e4 : ℕ}
    (h0 : e0 ∈ all56) (h1 : e1 ∈ all56) (h2 : e2 ∈ all56) (h3 : e3 ∈ all56) (h4 : e4 ∈ all56)
    (hmem : (e0, e1, e2, e3, e4) ∈ flatColGroups) :
    fCodes e0 e1 e2 e3 e4 = 0 := by
  rw [fCodes_eq_bst5Eval h0 h1 h2 h3 h4]
  exact checkDotBst_eq (bTree e4) (bSpec e4) (bTree_lookup_eq e4) _ 0 (checkDot_of_mem_flat hmem)

lemma mem_tailsOf_iff {x : ℕ} {l la : List ℕ} :
    (x, la) ∈ tailsOf l ↔ ∃ l1, l = l1 ++ la ∧ la.head? = some x := by
  induction l with
  | nil =>
    simp [tailsOf]
    rintro rfl h
    simp at h
  | cons y ys ih =>
    simp only [tailsOf, List.mem_cons]
    constructor
    · rintro (h | h)
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        exact ⟨[], rfl, rfl⟩
      · rcases ih.mp h with ⟨l1, hcat, hhd⟩
        exact ⟨y :: l1, by simp [hcat], hhd⟩
    · rintro ⟨l1, hcat, hhd⟩
      cases l1 with
      | nil =>
        simp only [List.nil_append] at hcat
        subst hcat
        left; simp at hhd; exact Prod.ext hhd.symm rfl
      | cons z zs =>
        simp only [List.cons_append, List.cons.injEq] at hcat
        right; exact ih.mpr ⟨zs, hcat.2, hhd⟩

lemma list_split_at_idx {l : List ℕ} {i : ℕ} (hi : i < l.length) :
    l = l.take i ++ l.drop i ∧ (l.drop i).head? = some l[i] := by
  refine ⟨(List.take_append_drop i l).symm, ?_⟩
  cases h : l.drop i with
  | nil =>
    have := congrArg List.length h
    simp at this; omega
  | cons x xs =>
    have h0 : (l.drop i)[0]? = some x := by simp [h]
    rw [List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem hi] at h0
    simp [Option.some.inj h0]

lemma mem_gen4_of_sorted_idx {i0 i1 i2 i3 i4 : ℕ}
    (h01 : i0 ≤ i1) (h12 : i1 ≤ i2) (h23 : i2 ≤ i3) (h34 : i3 ≤ i4) (h4 : i4 < all36.length)
    (he_eq : all36[i4] = c0 all36[i4] * 216 + c1 all36[i4] * 36 + c2 all36[i4] * 6 + c3 all36[i4])
    (hsum : isW14722 all36[i0] all36[i1] all36[i2] all36[i3] all36[i4] = true)
    (hbound : c0 all36[i3] ≤ 5 ∧ c0 all36[i4] ≤ 5 ∧ c1 all36[i4] ≤ 5) :
    (all36[i0], all36[i1], all36[i2], all36[i3], all36[i4]) ∈ gen4 all36 := by
  simp only [isW14722, Bool.and_eq_true, Nat.beq_eq] at hsum
  rcases hsum with ⟨⟨⟨hs0, hs1⟩, hs2⟩, hs3⟩
  have hadd : ∀ x y : ℕ, Nat.add x y = x + y := fun _ _ => rfl
  have hsub : ∀ x y : ℕ, Nat.sub x y = x - y := fun _ _ => rfl
  have hmul : ∀ x y : ℕ, Nat.mul x y = x * y := fun _ _ => rfl
  have hlen36 : all36.length = 36 := all36_length
  have s0 := list_split_at_idx (l := all36) (i := i0) (by omega)
  have s1 := list_split_at_idx (l := all36.drop i0) (i := i1 - i0) (by simp; omega)
  have s2 := list_split_at_idx (l := (all36.drop i0).drop (i1 - i0)) (i := i2 - i1) (by simp; omega)
  have hhd1 : ((all36.drop i0).drop (i1 - i0)).head? = some all36[i1] := by
    rw [s1.2]; congr 1; simp [Nat.add_sub_of_le h01]
  have hhd2 : (((all36.drop i0).drop (i1 - i0)).drop (i2 - i1)).head? = some all36[i2] := by
    rw [s2.2]; congr 1; simp only [List.getElem_drop]; congr 1; omega
  have hmem3 : all36[i3] ∈ ((all36.drop i0).drop (i1 - i0)).drop (i2 - i1) := by
    have hdrop : ((all36.drop i0).drop (i1 - i0)).drop (i2 - i1) = all36.drop i2 := by
      simp only [List.drop_drop]; congr 1; omega
    rw [hdrop]
    have hi : i3 - i2 < (all36.drop i2).length := by simp; omega
    have hget : (all36.drop i2)[i3 - i2] = all36[i3] := by
      simp only [List.getElem_drop]; congr 1; omega
    rw [← hget]; exact List.getElem_mem hi
  unfold gen4
  rw [List.mem_flatMap]
  refine ⟨(all36[i0], all36.drop i0), mem_tailsOf_iff.mpr ⟨all36.take i0, s0.1, s0.2⟩, ?_⟩
  rw [List.mem_flatMap]
  refine ⟨(all36[i1], (all36.drop i0).drop (i1 - i0)),
    mem_tailsOf_iff.mpr ⟨(all36.drop i0).take (i1 - i0), s1.1, hhd1⟩, ?_⟩
  have hbb : (Nat.ble (Nat.add (c0 all36[i0]) (c0 all36[i1])) 14 &&
      Nat.ble (Nat.add (c1 all36[i0]) (c1 all36[i1])) 7 &&
      Nat.ble (Nat.add (c2 all36[i0]) (c2 all36[i1])) 2 &&
      Nat.ble (Nat.add (c3 all36[i0]) (c3 all36[i1])) 2) = true := by
    simp only [Bool.and_eq_true, Nat.ble_eq, hadd]; omega
  simp only [hbb, ↓reduceIte, List.mem_flatMap]
  refine ⟨(all36[i2], ((all36.drop i0).drop (i1 - i0)).drop (i2 - i1)),
    mem_tailsOf_iff.mpr ⟨((all36.drop i0).drop (i1 - i0)).take (i2 - i1), s2.1, hhd2⟩, ?_⟩
  have hbc : (Nat.ble 4 (Nat.add (Nat.add (c0 all36[i0]) (c0 all36[i1])) (c0 all36[i2])) &&
      Nat.ble (Nat.add (Nat.add (c0 all36[i0]) (c0 all36[i1])) (c0 all36[i2])) 14 &&
      Nat.ble (Nat.add (Nat.add (c1 all36[i0]) (c1 all36[i1])) (c1 all36[i2])) 7 &&
      Nat.ble (Nat.add (Nat.add (c2 all36[i0]) (c2 all36[i1])) (c2 all36[i2])) 2 &&
      Nat.ble (Nat.add (Nat.add (c3 all36[i0]) (c3 all36[i1])) (c3 all36[i2])) 2) = true := by
    simp only [Bool.and_eq_true, Nat.ble_eq, hadd]; omega
  simp only [hbc, ↓reduceIte, List.mem_filterMap]
  refine ⟨all36[i3], hmem3, ?_⟩
  have hbd : (Nat.ble 9 (Nat.add (Nat.add (Nat.add (c0 all36[i0]) (c0 all36[i1])) (c0 all36[i2])) (c0 all36[i3])) &&
      Nat.ble (Nat.add (Nat.add (Nat.add (c0 all36[i0]) (c0 all36[i1])) (c0 all36[i2])) (c0 all36[i3])) 14 &&
      Nat.ble 2 (Nat.add (Nat.add (Nat.add (c1 all36[i0]) (c1 all36[i1])) (c1 all36[i2])) (c1 all36[i3])) &&
      Nat.ble (Nat.add (Nat.add (Nat.add (c1 all36[i0]) (c1 all36[i1])) (c1 all36[i2])) (c1 all36[i3])) 7 &&
      Nat.ble (Nat.add (Nat.add (Nat.add (c2 all36[i0]) (c2 all36[i1])) (c2 all36[i2])) (c2 all36[i3])) 2 &&
      Nat.ble (Nat.add (Nat.add (Nat.add (c3 all36[i0]) (c3 all36[i1])) (c3 all36[i2])) (c3 all36[i3])) 2) = true := by
    simp only [Bool.and_eq_true, Nat.ble_eq, hadd]; omega
  simp only [hbd, ↓reduceIte]
  have he_val : Nat.add (Nat.mul (Nat.sub 14 (Nat.add (Nat.add (Nat.add (c0 all36[i0]) (c0 all36[i1])) (c0 all36[i2])) (c0 all36[i3]))) 216)
      (Nat.add (Nat.mul (Nat.sub 7 (Nat.add (Nat.add (Nat.add (c1 all36[i0]) (c1 all36[i1])) (c1 all36[i2])) (c1 all36[i3]))) 36)
      (Nat.add (Nat.mul (Nat.sub 2 (Nat.add (Nat.add (Nat.add (c2 all36[i0]) (c2 all36[i1])) (c2 all36[i2])) (c2 all36[i3]))) 6)
      (Nat.sub 2 (Nat.add (Nat.add (Nat.add (c3 all36[i0]) (c3 all36[i1])) (c3 all36[i2])) (c3 all36[i3]))))) = all36[i4] := by
    rw [he_eq]
    simp only [hadd, hsub, hmul]
    omega
  rw [he_val]
  have hr3 : rank36 all36[i3] = i3 := rank36_getElem ⟨i3, by omega⟩
  have hr4 : rank36 all36[i4] = i4 := rank36_getElem ⟨i4, by omega⟩
  have hbe : (Nat.ble (rank36 all36[i3]) (rank36 all36[i4]) && Nat.blt (rank36 all36[i4]) 36) = true := by
    rw [hr3, hr4]; simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]; omega
  simp [hbe]

-- Bridge to Sym (Fin 5) 5 and OMA.S_mo_95395
def symCode (s : Sym (Fin 5) 5) : ℕ :=
  (s.1.map fin5Wt).sum

lemma multiset_sum_map_eq_sum_count (m : Multiset (Fin 5)) (f : Fin 5 → ℕ) :
    (m.map f).sum = ∑ k : Fin 5, m.count k * f k := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih]
    have h1 : ∀ k : Fin 5, (a ::ₘ s).count k * f k = (if k = a then f a else 0) + s.count k * f k := by
      intro k
      rw [Multiset.count_cons]
      split_ifs with h
      · subst h; ring
      · ring
    simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

lemma multiset_card_eq_sum_count (m : Multiset (Fin 5)) :
    m.card = ∑ k : Fin 5, m.count k := by
  have := multiset_sum_map_eq_sum_count m (fun _ => 1)
  simp only [Multiset.map_const', Multiset.sum_replicate, smul_eq_mul, mul_one] at this
  exact this

lemma symCode_eq_counts (s : Sym (Fin 5) 5) (h4 : (4 : Fin 5) ∉ s.1) :
    symCode s = s.1.count 0 * 216 + s.1.count 1 * 36 + s.1.count 2 * 6 + s.1.count 3 ∧
    s.1.count 0 + s.1.count 1 + s.1.count 2 + s.1.count 3 = 5 := by
  have hc4 : s.1.count 4 = 0 := Multiset.count_eq_zero.mpr h4
  have hcard : s.1.card = 5 := s.2
  rw [multiset_card_eq_sum_count, Fin.sum_univ_five, hc4, add_zero] at hcard
  have hcode : symCode s = ∑ k : Fin 5, s.1.count k * fin5Wt k :=
    multiset_sum_map_eq_sum_count s.1 fin5Wt
  rw [Fin.sum_univ_five, hc4] at hcode
  simp only [fin5Wt, zero_mul, add_zero, mul_one] at hcode
  exact ⟨hcode, hcard⟩

lemma symCode_mem_all56 (s : Sym (Fin 5) 5) (h4 : (4 : Fin 5) ∉ s.1) : symCode s ∈ all56 := by
  rcases symCode_eq_counts s h4 with ⟨hcode, hsum⟩
  rw [hcode]
  exact all56_complete ⟨s.1.count 0, by omega⟩ ⟨s.1.count 1, by omega⟩
    ⟨s.1.count 2, by omega⟩ ⟨s.1.count 3, by omega⟩ hsum

lemma symCode_mem_all36 (s : Sym (Fin 5) 5) (h4 : (4 : Fin 5) ∉ s.1)
    (hc2 : s.1.count 2 ≤ 2) (hc3 : s.1.count 3 ≤ 2) : symCode s ∈ all36 := by
  rcases symCode_eq_counts s h4 with ⟨hcode, hsum⟩
  rw [hcode]
  exact all36_complete ⟨s.1.count 0, by omega⟩ ⟨s.1.count 1, by omega⟩
    ⟨s.1.count 2, by omega⟩ ⟨s.1.count 3, by omega⟩ hsum hc2 hc3

lemma symCode_counts_recovery (s : Sym (Fin 5) 5) (h4 : (4 : Fin 5) ∉ s.1) :
    c0 (symCode s) = s.1.count 0 ∧ c1 (symCode s) = s.1.count 1 ∧
    c2 (symCode s) = s.1.count 2 ∧ c3 (symCode s) = s.1.count 3 ∧ symCode s < 1296 := by
  rcases symCode_eq_counts s h4 with ⟨hcode, hsum⟩
  set a := s.1.count 0; set b := s.1.count 1; set c := s.1.count 2; set d := s.1.count 3
  have hd1 : symCode s / 216 = a := by rw [hcode]; omega
  have hd2 : symCode s / 36 = a * 6 + b := by rw [hcode]; omega
  have hd3 : symCode s / 6 = a * 36 + b * 6 + c := by rw [hcode]; omega
  refine ⟨hd1, ?_, ?_, ?_, by omega⟩
  · change symCode s / 36 % 6 = b; rw [hd2]; omega
  · change symCode s / 6 % 6 = c; rw [hd3]; omega
  · change symCode s % 6 = d; rw [hcode]; omega

lemma symCode_eq_of_fin5 (v : Fin 5 → Fin 5) :
    symCode ⟨Finset.univ.val.map v, by simp⟩ = ∑ r : Fin 5, fin5Wt (v r) := by
  simp only [symCode, Multiset.map_map, Function.comp_def, Finset.sum_eq_multiset_sum]

def rowContent (M : Fin 5 → Fin 5 → Fin 5) (r : Fin 5) : Sym (Fin 5) 5 :=
  ⟨Finset.univ.val.map (M r), by simp⟩

def colContent (M : Fin 5 → Fin 5 → Fin 5) (j : Fin 5) : Sym (Fin 5) 5 :=
  ⟨Finset.univ.val.map (fun r => M r j), by simp⟩

def W_fn (τ : Fin 5 → Sym (Fin 5) 5) : ℤ :=
  if ∀ r : Fin 5, (4 : Fin 5) ∉ (τ r).1 then
    wVal (sort5Key (symCode (τ 0)) (symCode (τ 1)) (symCode (τ 2)) (symCode (τ 3)) (symCode (τ 4)))
  else 0

lemma W_fn_ne_zero_props {τ : Fin 5 → Sym (Fin 5) 5} (h : W_fn τ ≠ 0) :
    (∀ r : Fin 5, (4 : Fin 5) ∉ (τ r).1) ∧
    (∑ r : Fin 5, (τ r).1.count 0 = 14) ∧
    (∑ r : Fin 5, (τ r).1.count 1 = 7) ∧
    (∑ r : Fin 5, (τ r).1.count 2 = 2) ∧
    (∑ r : Fin 5, (τ r).1.count 3 = 2) := by
  unfold W_fn at h
  split_ifs at h with h4
  · refine ⟨h4, ?_⟩
    unfold wVal at h
    cases hl : bstLookup wTree (sort5Key (symCode (τ 0)) (symCode (τ 1)) (symCode (τ 2)) (symCode (τ 3)) (symCode (τ 4))) with
    | none => simp [hl] at h
    | some v =>
      have hv := bstLookup_of_all wTree_valid hl
      simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at hv
      have hlt0 := (symCode_counts_recovery (τ 0) (h4 0)).2.2.2.2
      have hlt1 := (symCode_counts_recovery (τ 1) (h4 1)).2.2.2.2
      have hlt2 := (symCode_counts_recovery (τ 2) (h4 2)).2.2.2.2
      have hlt3 := (symCode_counts_recovery (τ 3) (h4 3)).2.2.2.2
      have hlt4 := (symCode_counts_recovery (τ 4) (h4 4)).2.2.2.2
      have hs := sort5Net_lt_of_lt hlt0 hlt1 hlt2 hlt3 hlt4
      have hunp : unpack5 (sort5Key (symCode (τ 0)) (symCode (τ 1)) (symCode (τ 2)) (symCode (τ 3)) (symCode (τ 4))) =
          sort5Net (symCode (τ 0)) (symCode (τ 1)) (symCode (τ 2)) (symCode (τ 3)) (symCode (τ 4)) := by
        unfold sort5Key
        exact unpack5_pack5 _ _ _ _ _ hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2
      rw [hunp] at hv
      have hms := (sort5Net_spec (symCode (τ 0)) (symCode (τ 1)) (symCode (τ 2)) (symCode (τ 3)) (symCode (τ 4))).2
      have hsum_fn : ∀ f : ℕ → ℕ,
          let r := sort5Net (symCode (τ 0)) (symCode (τ 1)) (symCode (τ 2)) (symCode (τ 3)) (symCode (τ 4))
          f r.1 + f r.2.1 + f r.2.2.1 + f r.2.2.2.1 + f r.2.2.2.2 =
          f (symCode (τ 0)) + f (symCode (τ 1)) + f (symCode (τ 2)) + f (symCode (τ 3)) + f (symCode (τ 4)) := by
        intro f
        have := congrArg (fun m : Multiset ℕ => (m.map f).sum) hms
        simpa [add_assoc] using this
      have hw := hv.2
      simp only [isW14722, Bool.and_eq_true, Nat.beq_eq] at hw
      rcases hw with ⟨⟨⟨hw0, hw1⟩, hw2⟩, hw3⟩
      rw [hsum_fn c0] at hw0; rw [hsum_fn c1] at hw1; rw [hsum_fn c2] at hw2; rw [hsum_fn c3] at hw3
      have hr0 := symCode_counts_recovery (τ 0) (h4 0)
      have hr1 := symCode_counts_recovery (τ 1) (h4 1)
      have hr2 := symCode_counts_recovery (τ 2) (h4 2)
      have hr3 := symCode_counts_recovery (τ 3) (h4 3)
      have hr4 := symCode_counts_recovery (τ 4) (h4 4)
      simp only [Fin.sum_univ_five]
      exact ⟨by omega, by omega, by omega, by omega⟩
  · exact absurd rfl h

lemma matrix_count_row_eq_col (M : Fin 5 → Fin 5 → Fin 5) (k : Fin 5) :
    ∑ r : Fin 5, (rowContent M r).1.count k = ∑ j : Fin 5, (colContent M j).1.count k := by
  have h1 : ∀ f : Fin 5 → Fin 5, (Finset.univ.val.map f).count k = ∑ i : Fin 5, if f i = k then 1 else 0 := by
    intro f
    rw [Multiset.count_map]
    simp only [Finset.sum_boole, Nat.cast_id, Finset.card_def, Finset.filter_val, eq_comm]
  simp only [rowContent, colContent, h1]
  exact Finset.sum_comm

def F_col (col : Fin 5 → Sym (Fin 5) 5) : ℤ :=
  ∑ M : Fin 5 → Fin 5 → Fin 5, if colContent M = col then W_fn (rowContent M) else 0

lemma F_col_perm (col : Fin 5 → Sym (Fin 5) 5) (σ : Equiv.Perm (Fin 5)) :
    F_col (col ∘ σ) = F_col col := by
  unfold F_col
  let e : (Fin 5 → Fin 5 → Fin 5) ≃ (Fin 5 → Fin 5 → Fin 5) :=
    { toFun := fun M r j => M r (σ.symm j)
      invFun := fun M r j => M r (σ j)
      left_inv := fun M => by funext r j; simp
      right_inv := fun M => by funext r j; simp }
  symm
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun M _ => ?_
  have hcol : (colContent (e M) = col) ↔ (colContent M = col ∘ σ) := by
    constructor
    · intro h; funext j
      have := congr_fun h (σ j)
      simpa [e, colContent] using this
    · intro h; funext j
      have := congr_fun h (σ.symm j)
      simpa [e, colContent] using this
  have hrow : rowContent (e M) = rowContent M := by
    funext r; apply Subtype.ext
    simp only [e, rowContent]
    have hbij : Finset.univ.val.map σ.symm = (Finset.univ : Finset (Fin 5)).val := by
      have hfs : Finset.univ.map σ.symm.toEmbedding = (Finset.univ : Finset (Fin 5)) := by
        ext x; simp
      have hval := congrArg Finset.val hfs
      simpa [Finset.map_val] using hval
    change Finset.univ.val.map (M r ∘ σ.symm) = Finset.univ.val.map (M r)
    rw [← Multiset.map_map, hbij]
  exact if_congr hcol (congrArg W_fn hrow) rfl

lemma F_col_eq_fCodes (col : Fin 5 → Sym (Fin 5) 5) (h4 : ∀ j : Fin 5, (4 : Fin 5) ∉ (col j).1) :
    F_col col = fCodes (symCode (col 0)) (symCode (col 1)) (symCode (col 2)) (symCode (col 3)) (symCode (col 4)) := by
  have hm0 := symCode_mem_all56 (col 0) (h4 0)
  have hm1 := symCode_mem_all56 (col 1) (h4 1)
  have hm2 := symCode_mem_all56 (col 2) (h4 2)
  have hm3 := symCode_mem_all56 (col 3) (h4 3)
  have hm4 := symCode_mem_all56 (col 4) (h4 4)
  unfold fCodes
  rw [sum_permsOf_eq_fin4 hm0]
  have hfold : ∀ (v0 : Fin 5 → Fin 4),
      ((permsOf (symCode (col 1))).map fun v1 =>
        ((permsOf (symCode (col 2))).map fun v2 =>
          ((permsOf (symCode (col 3))).map fun v3 =>
            ((permsOf (symCode (col 4))).map fun v4 =>
              wVal (sort5Key
                ((tupleOfFin5 v0).1 + v1.1 + v2.1 + v3.1 + v4.1)
                ((tupleOfFin5 v0).2.1 + v1.2.1 + v2.2.1 + v3.2.1 + v4.2.1)
                ((tupleOfFin5 v0).2.2.1 + v1.2.2.1 + v2.2.2.1 + v3.2.2.1 + v4.2.2.1)
                ((tupleOfFin5 v0).2.2.2.1 + v1.2.2.2.1 + v2.2.2.2.1 + v3.2.2.2.1 + v4.2.2.2.1)
                ((tupleOfFin5 v0).2.2.2.2 + v1.2.2.2.2 + v2.2.2.2.2 + v3.2.2.2.2 + v4.2.2.2.2))).sum).sum).sum).sum =
      ∑ v1 ∈ Finset.univ.filter (fun v : Fin 5 → Fin 4 => ∑ r : Fin 5, fin5Wt ⟨(v r).val, by omega⟩ = symCode (col 1)),
      ∑ v2 ∈ Finset.univ.filter (fun v : Fin 5 → Fin 4 => ∑ r : Fin 5, fin5Wt ⟨(v r).val, by omega⟩ = symCode (col 2)),
      ∑ v3 ∈ Finset.univ.filter (fun v : Fin 5 → Fin 4 => ∑ r : Fin 5, fin5Wt ⟨(v r).val, by omega⟩ = symCode (col 3)),
      ∑ v4 ∈ Finset.univ.filter (fun v : Fin 5 → Fin 4 => ∑ r : Fin 5, fin5Wt ⟨(v r).val, by omega⟩ = symCode (col 4)),
        wVal (sort5Key
          (fin5Wt ⟨(v0 0).val, by omega⟩ + fin5Wt ⟨(v1 0).val, by omega⟩ + fin5Wt ⟨(v2 0).val, by omega⟩ + fin5Wt ⟨(v3 0).val, by omega⟩ + fin5Wt ⟨(v4 0).val, by omega⟩)
          (fin5Wt ⟨(v0 1).val, by omega⟩ + fin5Wt ⟨(v1 1).val, by omega⟩ + fin5Wt ⟨(v2 1).val, by omega⟩ + fin5Wt ⟨(v3 1).val, by omega⟩ + fin5Wt ⟨(v4 1).val, by omega⟩)
          (fin5Wt ⟨(v0 2).val, by omega⟩ + fin5Wt ⟨(v1 2).val, by omega⟩ + fin5Wt ⟨(v2 2).val, by omega⟩ + fin5Wt ⟨(v3 2).val, by omega⟩ + fin5Wt ⟨(v4 2).val, by omega⟩)
          (fin5Wt ⟨(v0 3).val, by omega⟩ + fin5Wt ⟨(v1 3).val, by omega⟩ + fin5Wt ⟨(v2 3).val, by omega⟩ + fin5Wt ⟨(v3 3).val, by omega⟩ + fin5Wt ⟨(v4 3).val, by omega⟩)
          (fin5Wt ⟨(v0 4).val, by omega⟩ + fin5Wt ⟨(v1 4).val, by omega⟩ + fin5Wt ⟨(v2 4).val, by omega⟩ + fin5Wt ⟨(v3 4).val, by omega⟩ + fin5Wt ⟨(v4 4).val, by omega⟩)) := by
    intro v0
    rw [sum_permsOf_eq_fin4 hm1]
    refine Finset.sum_congr rfl fun v1 _ => ?_
    rw [sum_permsOf_eq_fin4 hm2]
    refine Finset.sum_congr rfl fun v2 _ => ?_
    rw [sum_permsOf_eq_fin4 hm3]
    refine Finset.sum_congr rfl fun v3 _ => ?_
    rw [sum_permsOf_eq_fin4 hm4]
    refine Finset.sum_congr rfl fun v4 _ => rfl
  simp_rw [hfold]
  let S (j : Fin 5) : Finset (Fin 5 → Fin 4) :=
    Finset.univ.filter (fun v : Fin 5 → Fin 4 => ∑ r : Fin 5, fin5Wt ⟨(v r).val, by omega⟩ = symCode (col j))
  have hRHS :
      ∑ v0 ∈ S 0, ∑ v1 ∈ S 1, ∑ v2 ∈ S 2, ∑ v3 ∈ S 3, ∑ v4 ∈ S 4,
        wVal (sort5Key
          (fin5Wt ⟨(v0 0).val, by omega⟩ + fin5Wt ⟨(v1 0).val, by omega⟩ + fin5Wt ⟨(v2 0).val, by omega⟩ + fin5Wt ⟨(v3 0).val, by omega⟩ + fin5Wt ⟨(v4 0).val, by omega⟩)
          (fin5Wt ⟨(v0 1).val, by omega⟩ + fin5Wt ⟨(v1 1).val, by omega⟩ + fin5Wt ⟨(v2 1).val, by omega⟩ + fin5Wt ⟨(v3 1).val, by omega⟩ + fin5Wt ⟨(v4 1).val, by omega⟩)
          (fin5Wt ⟨(v0 2).val, by omega⟩ + fin5Wt ⟨(v1 2).val, by omega⟩ + fin5Wt ⟨(v2 2).val, by omega⟩ + fin5Wt ⟨(v3 2).val, by omega⟩ + fin5Wt ⟨(v4 2).val, by omega⟩)
          (fin5Wt ⟨(v0 3).val, by omega⟩ + fin5Wt ⟨(v1 3).val, by omega⟩ + fin5Wt ⟨(v2 3).val, by omega⟩ + fin5Wt ⟨(v3 3).val, by omega⟩ + fin5Wt ⟨(v4 3).val, by omega⟩)
          (fin5Wt ⟨(v0 4).val, by omega⟩ + fin5Wt ⟨(v1 4).val, by omega⟩ + fin5Wt ⟨(v2 4).val, by omega⟩ + fin5Wt ⟨(v3 4).val, by omega⟩ + fin5Wt ⟨(v4 4).val, by omega⟩)) =
      ∑ p ∈ (S 0 ×ˢ (S 1 ×ˢ (S 2 ×ˢ (S 3 ×ˢ S 4)))),
        wVal (sort5Key
          (fin5Wt ⟨(p.1 0).val, by omega⟩ + fin5Wt ⟨(p.2.1 0).val, by omega⟩ + fin5Wt ⟨(p.2.2.1 0).val, by omega⟩ + fin5Wt ⟨(p.2.2.2.1 0).val, by omega⟩ + fin5Wt ⟨(p.2.2.2.2 0).val, by omega⟩)
          (fin5Wt ⟨(p.1 1).val, by omega⟩ + fin5Wt ⟨(p.2.1 1).val, by omega⟩ + fin5Wt ⟨(p.2.2.1 1).val, by omega⟩ + fin5Wt ⟨(p.2.2.2.1 1).val, by omega⟩ + fin5Wt ⟨(p.2.2.2.2 1).val, by omega⟩)
          (fin5Wt ⟨(p.1 2).val, by omega⟩ + fin5Wt ⟨(p.2.1 2).val, by omega⟩ + fin5Wt ⟨(p.2.2.1 2).val, by omega⟩ + fin5Wt ⟨(p.2.2.2.1 2).val, by omega⟩ + fin5Wt ⟨(p.2.2.2.2 2).val, by omega⟩)
          (fin5Wt ⟨(p.1 3).val, by omega⟩ + fin5Wt ⟨(p.2.1 3).val, by omega⟩ + fin5Wt ⟨(p.2.2.1 3).val, by omega⟩ + fin5Wt ⟨(p.2.2.2.1 3).val, by omega⟩ + fin5Wt ⟨(p.2.2.2.2 3).val, by omega⟩)
          (fin5Wt ⟨(p.1 4).val, by omega⟩ + fin5Wt ⟨(p.2.1 4).val, by omega⟩ + fin5Wt ⟨(p.2.2.1 4).val, by omega⟩ + fin5Wt ⟨(p.2.2.2.1 4).val, by omega⟩ + fin5Wt ⟨(p.2.2.2.2 4).val, by omega⟩)) := by
    simp only [Finset.sum_product]
  rw [hRHS]
  have hcol_iff : ∀ (j : Fin 5) (v : Fin 5 → Fin 4),
      v ∈ S j ↔ (⟨Finset.univ.val.map (fun r => (⟨(v r).val, by omega⟩ : Fin 5)), by simp⟩ : Sym (Fin 5) 5) = col j := by
    intro j v
    set s : Sym (Fin 5) 5 := ⟨Finset.univ.val.map (fun r => (⟨(v r).val, by omega⟩ : Fin 5)), by simp⟩
    have hs4 : (4 : Fin 5) ∉ s.1 := by
      intro hmem
      simp only [s, Multiset.mem_map] at hmem
      rcases hmem with ⟨r, _, hr⟩
      have hv4 : (v r).val < 4 := (v r).isLt
      have h4v : (4 : Fin 5).val = 4 := rfl
      have hval := congrArg Fin.val hr
      dsimp only at hval
      omega
    constructor
    · intro hv
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      have hsc : symCode s = symCode (col j) := by
        rw [symCode_eq_of_fin5]; exact hv
      have h1 := symCode_counts_recovery s hs4
      have h2 := symCode_counts_recovery (col j) (h4 j)
      apply Subtype.ext; ext k
      fin_cases k
      · exact h1.1.symm.trans (hsc ▸ h2.1)
      · exact h1.2.1.symm.trans (hsc ▸ h2.2.1)
      · exact h1.2.2.1.symm.trans (hsc ▸ h2.2.2.1)
      · exact h1.2.2.2.1.symm.trans (hsc ▸ h2.2.2.2.1)
      · exact (Multiset.count_eq_zero.mpr hs4).trans (Multiset.count_eq_zero.mpr (h4 j)).symm
    · intro heq
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← symCode_eq_of_fin5]
      change symCode s = symCode (col j)
      rw [heq]
  unfold F_col
  let T := S 0 ×ˢ (S 1 ×ˢ (S 2 ×ˢ (S 3 ×ˢ S 4)))
  let embed : (Fin 5 → Fin 4) × (Fin 5 → Fin 4) × (Fin 5 → Fin 4) × (Fin 5 → Fin 4) × (Fin 5 → Fin 4) →
      (Fin 5 → Fin 5 → Fin 5) := fun p r j =>
    match j with
    | ⟨0, _⟩ => ⟨(p.1 r).val, by omega⟩
    | ⟨1, _⟩ => ⟨(p.2.1 r).val, by omega⟩
    | ⟨2, _⟩ => ⟨(p.2.2.1 r).val, by omega⟩
    | ⟨3, _⟩ => ⟨(p.2.2.2.1 r).val, by omega⟩
    | ⟨4, _⟩ => ⟨(p.2.2.2.2 r).val, by omega⟩
  have hembed_inj : Function.Injective embed := by
    intro p1 p2 h
    rcases p1 with ⟨a0, a1, a2, a3, a4⟩
    rcases p2 with ⟨b0, b1, b2, b3, b4⟩
    simp only [Prod.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · funext r; apply Fin.ext; exact congrArg (Fin.val : Fin 5 → ℕ) (congr_fun (congr_fun h r) 0)
    · funext r; apply Fin.ext; exact congrArg (Fin.val : Fin 5 → ℕ) (congr_fun (congr_fun h r) 1)
    · funext r; apply Fin.ext; exact congrArg (Fin.val : Fin 5 → ℕ) (congr_fun (congr_fun h r) 2)
    · funext r; apply Fin.ext; exact congrArg (Fin.val : Fin 5 → ℕ) (congr_fun (congr_fun h r) 3)
    · funext r; apply Fin.ext; exact congrArg (Fin.val : Fin 5 → ℕ) (congr_fun (congr_fun h r) 4)
  have hsub_zero : ∀ M ∈ (Finset.univ : Finset (Fin 5 → Fin 5 → Fin 5)), M ∉ T.image embed →
      (if colContent M = col then W_fn (rowContent M) else 0) = 0 := by
    intro M _ hnot
    rw [if_neg]
    intro hcolM
    apply hnot
    have hMlt4 : ∀ r j : Fin 5, (M r j).val < 4 := by
      intro r j
      have hne : M r j ≠ 4 := by
        intro h4m
        apply h4 j
        rw [← hcolM]
        simp only [colContent, Multiset.mem_map]
        exact ⟨r, Finset.mem_val.mpr (Finset.mem_univ _), h4m⟩
      have h5 : (M r j).val < 5 := (M r j).isLt
      have h4v : (4 : Fin 5).val = 4 := rfl
      by_contra hge
      apply hne; apply Fin.ext; omega
    let toF4 (j : Fin 5) : Fin 5 → Fin 4 := fun r => ⟨(M r j).val, hMlt4 r j⟩
    let p := (toF4 0, toF4 1, toF4 2, toF4 3, toF4 4)
    rw [Finset.mem_image]
    refine ⟨p, ?_, ?_⟩
    · simp only [T, Finset.mem_product]
      refine ⟨(hcol_iff 0 _).mpr ?_, (hcol_iff 1 _).mpr ?_, (hcol_iff 2 _).mpr ?_,
        (hcol_iff 3 _).mpr ?_, (hcol_iff 4 _).mpr ?_⟩ <;>
      · rw [← hcolM]; apply Subtype.ext; simp only [colContent]; congr 1
    · funext r j; fin_cases j <;> (apply Fin.ext; rfl)
  rw [← Finset.sum_subset (Finset.subset_univ (T.image embed)) hsub_zero]
  rw [Finset.sum_image (fun x _ y _ h => hembed_inj h)]
  refine Finset.sum_congr rfl fun p hp => ?_
  simp only [Finset.mem_product] at hp
  have hcolp : colContent (embed p) = col := by
    funext j; fin_cases j
    · exact (hcol_iff 0 p.1).mp hp.1
    · exact (hcol_iff 1 p.2.1).mp hp.2.1
    · exact (hcol_iff 2 p.2.2.1).mp hp.2.2.1
    · exact (hcol_iff 3 p.2.2.2.1).mp hp.2.2.2.1
    · exact (hcol_iff 4 p.2.2.2.2).mp hp.2.2.2.2
  have hrow4 : ∀ r : Fin 5, (4 : Fin 5) ∉ (rowContent (embed p) r).1 := by
    intro r hm
    simp only [rowContent, Multiset.mem_map] at hm
    rcases hm with ⟨j, _, hj⟩
    have hv := congrArg Fin.val hj
    have h4v : (4 : Fin 5).val = 4 := rfl
    fin_cases j
    · have := (p.1 r).isLt; simp only [embed] at hv; omega
    · have := (p.2.1 r).isLt; simp only [embed] at hv; omega
    · have := (p.2.2.1 r).isLt; simp only [embed] at hv; omega
    · have := (p.2.2.2.1 r).isLt; simp only [embed] at hv; omega
    · have := (p.2.2.2.2 r).isLt; simp only [embed] at hv; omega
  rw [if_pos hcolp]
  unfold W_fn
  rw [if_pos hrow4]
  have hrow_code : ∀ r : Fin 5, symCode (rowContent (embed p) r) =
      fin5Wt ⟨(p.1 r).val, by omega⟩ + fin5Wt ⟨(p.2.1 r).val, by omega⟩ +
      fin5Wt ⟨(p.2.2.1 r).val, by omega⟩ + fin5Wt ⟨(p.2.2.2.1 r).val, by omega⟩ +
      fin5Wt ⟨(p.2.2.2.2 r).val, by omega⟩ := by
    intro r
    rw [rowContent, symCode_eq_of_fin5, Fin.sum_univ_five]
  rw [hrow_code 0, hrow_code 1, hrow_code 2, hrow_code 3, hrow_code 4]

lemma exists_perm_monotone (f : Fin 5 → ℕ) :
    ∃ σ : Equiv.Perm (Fin 5), Monotone (f ∘ σ) :=
  ⟨Tuple.sort f, Tuple.monotone_sort f⟩

lemma F_col_eq_zero (col : Fin 5 → Sym (Fin 5) 5) : F_col col = 0 := by
  by_cases hgood :
      (∀ j : Fin 5, (4 : Fin 5) ∉ (col j).1) ∧
      (∑ j : Fin 5, (col j).1.count 0 = 14) ∧
      (∑ j : Fin 5, (col j).1.count 1 = 7) ∧
      (∑ j : Fin 5, (col j).1.count 2 = 2) ∧
      (∑ j : Fin 5, (col j).1.count 3 = 2)
  · rcases hgood with ⟨h4, hc0, hc1, hc2, hc3⟩
    have hle2 : ∀ j : Fin 5, (col j).1.count 2 ≤ 2 ∧ (col j).1.count 3 ≤ 2 := by
      intro j
      have h2 := Finset.single_le_sum (fun i _ => Nat.zero_le ((col i).1.count 2)) (Finset.mem_univ j)
      have h3 := Finset.single_le_sum (fun i _ => Nat.zero_le ((col i).1.count 3)) (Finset.mem_univ j)
      omega
    have hex : ∀ j : Fin 5, ∃ i : ℕ, ∃ hi : i < all36.length, all36[i] = symCode (col j) := by
      intro j
      exact List.mem_iff_getElem.mp (symCode_mem_all36 (col j) (h4 j) (hle2 j).1 (hle2 j).2)
    choose idx hlt hget using hex
    obtain ⟨σ, hσ⟩ := exists_perm_monotone idx
    have hσ' : ∀ a b : Fin 5, a ≤ b → idx (σ a) ≤ idx (σ b) := fun a b hab => hσ hab
    rw [← F_col_perm col σ]
    rw [F_col_eq_fCodes (col ∘ σ) (fun j => h4 (σ j))]
    have hcnt : ∀ k : Fin 5, ∑ j : Fin 5, (col (σ j)).1.count k = ∑ j : Fin 5, (col j).1.count k :=
      fun k => Equiv.sum_comp σ (fun j => (col j).1.count k)
    have r0 := symCode_counts_recovery (col (σ 0)) (h4 (σ 0))
    have r1 := symCode_counts_recovery (col (σ 1)) (h4 (σ 1))
    have r2 := symCode_counts_recovery (col (σ 2)) (h4 (σ 2))
    have r3 := symCode_counts_recovery (col (σ 3)) (h4 (σ 3))
    have r4 := symCode_counts_recovery (col (σ 4)) (h4 (σ 4))
    have e3 := symCode_eq_counts (col (σ 3)) (h4 (σ 3))
    have e4 := symCode_eq_counts (col (σ 4)) (h4 (σ 4))
    have hmem : (symCode (col (σ 0)), symCode (col (σ 1)), symCode (col (σ 2)),
        symCode (col (σ 3)), symCode (col (σ 4))) ∈ flatColGroups := by
      rw [flatColGroups_eq_gen4]
      rw [← hget (σ 0), ← hget (σ 1), ← hget (σ 2), ← hget (σ 3), ← hget (σ 4)]
      apply mem_gen4_of_sorted_idx
        (hσ' 0 1 (by decide))
        (hσ' 1 2 (by decide))
        (hσ' 2 3 (by decide))
        (hσ' 3 4 (by decide))
        (hlt (σ 4))
      · rw [hget (σ 4), r4.1, r4.2.1, r4.2.2.1, r4.2.2.2.1]; exact e4.1
      · rw [hget (σ 0), hget (σ 1), hget (σ 2), hget (σ 3), hget (σ 4)]
        have s0 := hcnt 0; have s1 := hcnt 1; have s2 := hcnt 2; have s3 := hcnt 3
        simp only [Fin.sum_univ_five] at s0 s1 s2 s3 hc0 hc1 hc2 hc3
        simp only [isW14722, Bool.and_eq_true, Nat.beq_eq]
        exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
      · rw [hget (σ 3), hget (σ 4)]; exact ⟨by omega, by omega, by omega⟩
    exact fCodes_eq_zero_of_mem_flat
      (symCode_mem_all56 _ (h4 (σ 0))) (symCode_mem_all56 _ (h4 (σ 1)))
      (symCode_mem_all56 _ (h4 (σ 2))) (symCode_mem_all56 _ (h4 (σ 3)))
      (symCode_mem_all56 _ (h4 (σ 4))) hmem
  · unfold F_col
    apply Finset.sum_eq_zero
    intro M _
    split_ifs with hcolM
    · by_contra hne
      have hp := W_fn_ne_zero_props hne
      apply hgood
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro j hm4
        rw [← hcolM] at hm4
        simp only [colContent, Multiset.mem_map] at hm4
        rcases hm4 with ⟨r, _, hr⟩
        apply hp.1 r
        simp only [rowContent, Multiset.mem_map]
        exact ⟨j, Finset.mem_val.mpr (Finset.mem_univ _), hr⟩
      · rw [← hcolM, ← matrix_count_row_eq_col M 0]; exact hp.2.1
      · rw [← hcolM, ← matrix_count_row_eq_col M 1]; exact hp.2.2.1
      · rw [← hcolM, ← matrix_count_row_eq_col M 2]; exact hp.2.2.2.1
      · rw [← hcolM, ← matrix_count_row_eq_col M 3]; exact hp.2.2.2.2
    · rfl

noncomputable def monomOf (τ : Fin 5 → Sym (Fin 5) 5) : Sym (Fin 5) 5 →₀ ℕ :=
  ∑ r : Fin 5, Finsupp.single (τ r) 1

lemma monomOf_eq_iff (τ₁ τ₂ : Fin 5 → Sym (Fin 5) 5) :
    monomOf τ₁ = monomOf τ₂ ↔ Finset.univ.val.map τ₁ = Finset.univ.val.map τ₂ := by
  have h1 : ∀ τ : Fin 5 → Sym (Fin 5) 5, monomOf τ = Multiset.toFinsupp (Finset.univ.val.map τ) := by
    intro τ; ext s
    simp only [monomOf, Finsupp.finsetSum_apply, Finsupp.single_apply, Multiset.toFinsupp_apply,
      Multiset.count_map]
    simp only [Finset.sum_boole, Nat.cast_id, Finset.card_def, Finset.filter_val, eq_comm]
  rw [h1 τ₁, h1 τ₂]
  exact Multiset.toFinsupp.injective.eq_iff

lemma W_fn_eq_of_monomOf_eq {τ₁ τ₂ : Fin 5 → Sym (Fin 5) 5} (h : monomOf τ₁ = monomOf τ₂) :
    W_fn τ₁ = W_fn τ₂ := by
  have hm : Finset.univ.val.map τ₁ = Finset.univ.val.map τ₂ := (monomOf_eq_iff τ₁ τ₂).mp h
  have h4iff : (∀ r : Fin 5, (4 : Fin 5) ∉ (τ₁ r).1) ↔ (∀ r : Fin 5, (4 : Fin 5) ∉ (τ₂ r).1) := by
    have hmem : ∀ τ : Fin 5 → Sym (Fin 5) 5,
        (∀ r : Fin 5, (4 : Fin 5) ∉ (τ r).1) ↔ ∀ s ∈ Finset.univ.val.map τ, (4 : Fin 5) ∉ s.1 := by
      intro τ
      simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and,
        forall_exists_index, forall_apply_eq_imp_iff]
    rw [hmem τ₁, hmem τ₂, hm]
  unfold W_fn
  by_cases h1 : ∀ r : Fin 5, (4 : Fin 5) ∉ (τ₁ r).1
  · rw [if_pos h1, if_pos (h4iff.mp h1)]
    have hcodes : ({symCode (τ₁ 0), symCode (τ₁ 1), symCode (τ₁ 2), symCode (τ₁ 3), symCode (τ₁ 4)} : Multiset ℕ) =
        {symCode (τ₂ 0), symCode (τ₂ 1), symCode (τ₂ 2), symCode (τ₂ 3), symCode (τ₂ 4)} := by
      have hu : (Finset.univ : Finset (Fin 5)).val = {0, 1, 2, 3, 4} := by decide
      have hmap := congrArg (Multiset.map symCode) hm
      rw [hu] at hmap
      simpa using hmap
    unfold sort5Key
    rw [sort5Net_eq_of_multiset_eq hcodes]
  · rw [if_neg h1, if_neg (mt h4iff.mpr h1)]

noncomputable def W_monom (d : Sym (Fin 5) 5 →₀ ℕ) : ℤ := by
  classical
  exact if h : ∃ τ : Fin 5 → Sym (Fin 5) 5, monomOf τ = d then W_fn h.choose else 0

lemma W_monom_monomOf (τ : Fin 5 → Sym (Fin 5) 5) : W_monom (monomOf τ) = W_fn τ := by
  classical
  unfold W_monom
  have hex : ∃ τ' : Fin 5 → Sym (Fin 5) 5, monomOf τ' = monomOf τ := ⟨τ, rfl⟩
  rw [dif_pos hex]
  exact W_fn_eq_of_monomOf_eq hex.choose_spec

noncomputable def phi : MvPolynomial (Sym (Fin 5) 5) ℂ →ₗ[ℂ] ℂ where
  toFun P := (AddMonoidAlgebra.coeff P).sum (fun d a => (W_monom d : ℂ) * a)
  map_add' P Q := by
    rw [AddMonoidAlgebra.coeff_add,
      Finsupp.sum_add_index' (fun _ => mul_zero _) (fun _ _ _ => mul_add _ _ _)]
  map_smul' c P := by
    change (AddMonoidAlgebra.coeff (c • P)).sum (fun d a => (W_monom d : ℂ) * a) =
      c * (AddMonoidAlgebra.coeff P).sum (fun d a => (W_monom d : ℂ) * a)
    rw [AddMonoidAlgebra.coeff_smul, Finsupp.sum_smul_index' (fun _ => mul_zero _)]
    simp only [smul_eq_mul, Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => by ring

lemma phi_monomial_monomOf (τ : Fin 5 → Sym (Fin 5) 5) (a : ℂ) :
    phi (monomial (monomOf τ) a) = (W_fn τ : ℂ) * a := by
  change (AddMonoidAlgebra.coeff (monomial (monomOf τ) a)).sum (fun d b => (W_monom d : ℂ) * b) = _
  rw [show AddMonoidAlgebra.coeff (monomial (monomOf τ) a) = Finsupp.single (monomOf τ) a from rfl]
  rw [Finsupp.sum_single_index (mul_zero _), W_monom_monomOf]

lemma prod_C_mul_X {σ : Type*} (a : Fin 5 → ℂ) (f : Fin 5 → σ) :
    (∏ j : Fin 5, (C (a j) * X (f j) : MvPolynomial σ ℂ)) =
      monomial (∑ j : Fin 5, Finsupp.single (f j) 1) (∏ j : Fin 5, a j) := by
  rw [Finset.prod_mul_distrib, ← map_prod]
  have hX : (∏ j : Fin 5, (X (f j) : MvPolynomial σ ℂ)) =
      monomial (∑ j : Fin 5, Finsupp.single (f j) 1) 1 := by
    have : ∀ (S : Finset (Fin 5)), (∏ j ∈ S, (X (f j) : MvPolynomial σ ℂ)) =
        monomial (∑ j ∈ S, Finsupp.single (f j) 1) 1 := by
      intro S
      induction S using Finset.cons_induction with
      | empty => simp [MvPolynomial.monomial_zero']
      | cons i s hi ih =>
        rw [Finset.prod_cons, Finset.sum_cons, ih, MvPolynomial.X, MvPolynomial.monomial_mul, mul_one]
    exact this Finset.univ
  rw [hX, MvPolynomial.C_mul_monomial, mul_one]

lemma gmon_coeff_eq (g : Matrix.GeneralLinearGroup (Fin 5) ℂ) (t : Sym (Fin 5) 5) :
    (OMA.S_mo_95395.gmon 5 g (OMA.S_mo_95395.s0 5)).coeff (Multiset.toFinsupp t.1) =
      ∑ f : Fin 5 → Fin 5, if Finset.univ.val.map f = t.1 then
        ∏ j : Fin 5, (g : Matrix (Fin 5) (Fin 5) ℂ) (f j) j else 0 := by
  have hgmon : OMA.S_mo_95395.gmon 5 g (OMA.S_mo_95395.s0 5) =
      ∏ j : Fin 5, ∑ k : Fin 5, C ((g : Matrix (Fin 5) (Fin 5) ℂ) k j) * X k := by
    simp [OMA.S_mo_95395.gmon, OMA.S_mo_95395.s0, Finset.prod_eq_multiset_prod]
  rw [hgmon, Fintype.prod_sum]
  simp_rw [prod_C_mul_X]
  rw [MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  have hiff : ∀ f : Fin 5 → Fin 5,
      (∑ j : Fin 5, Finsupp.single (f j) 1 = Multiset.toFinsupp t.1) ↔
        Finset.univ.val.map f = t.1 := by
    intro f
    have h1 : ∑ j : Fin 5, Finsupp.single (f j) (1 : ℕ) = Multiset.toFinsupp (Finset.univ.val.map f) := by
      ext k
      simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, Multiset.toFinsupp_apply,
        Multiset.count_map]
      simp only [Finset.sum_boole, Nat.cast_id, Finset.card_def, Finset.filter_val, eq_comm]
    rw [h1]
    exact Multiset.toFinsupp.injective.eq_iff
  refine Finset.sum_congr rfl fun f _ => if_congr (hiff f) rfl rfl

lemma phi_act_eq_zero (g : Matrix.GeneralLinearGroup (Fin 5) ℂ) :
    phi (OMA.S_mo_95395.act 5 g ((X (OMA.S_mo_95395.s0 5) : MvPolynomial (Sym (Fin 5) 5) ℂ) ^ 5)) = 0 := by
  let A : Sym (Fin 5) 5 → ℂ := fun t =>
    (OMA.S_mo_95395.gmon 5 g (OMA.S_mo_95395.s0 5)).coeff (Multiset.toFinsupp t.1)
  have hact : OMA.S_mo_95395.act 5 g ((X (OMA.S_mo_95395.s0 5) : MvPolynomial (Sym (Fin 5) 5) ℂ) ^ 5) =
      ∑ τ : Fin 5 → Sym (Fin 5) 5, monomial (monomOf τ) (∏ r : Fin 5, A (τ r)) := by
    rw [map_pow]
    simp only [OMA.S_mo_95395.act, aeval_X]
    have hpow : (∑ t : Sym (Fin 5) 5, C (A t) * X t) ^ 5 =
        ∏ _r : Fin 5, ∑ t : Sym (Fin 5) 5, C (A t) * X t := by
      simp [Finset.prod_const]
    rw [hpow, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    exact prod_C_mul_X (fun r => A (τ r)) τ
  rw [hact, map_sum]
  simp_rw [phi_monomial_monomOf]
  have hprodA : ∀ τ : Fin 5 → Sym (Fin 5) 5,
      ∏ r : Fin 5, A (τ r) =
      ∑ M : Fin 5 → Fin 5 → Fin 5, if rowContent M = τ then
        ∏ r : Fin 5, ∏ j : Fin 5, (g : Matrix (Fin 5) (Fin 5) ℂ) (M r j) j else 0 := by
    intro τ
    simp_rw [A, gmon_coeff_eq]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun M _ => ?_
    by_cases hM : rowContent M = τ
    · rw [if_pos hM]
      refine Finset.prod_congr rfl fun r _ => ?_
      have hr : Finset.univ.val.map (M r) = (τ r).1 := congrArg Subtype.val (congr_fun hM r)
      rw [if_pos hr]
    · rw [if_neg hM]
      have hex : ∃ r : Fin 5, Finset.univ.val.map (M r) ≠ (τ r).1 := by
        by_contra hall
        push Not at hall
        apply hM; funext r; apply Subtype.ext; exact hall r
      rcases hex with ⟨r0, hr0⟩
      exact Finset.prod_eq_zero (Finset.mem_univ r0) (if_neg hr0)
  simp_rw [hprodA, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hstep1 :
      ∑ M : Fin 5 → Fin 5 → Fin 5, ∑ τ : Fin 5 → Sym (Fin 5) 5,
        (W_fn τ : ℂ) * (if rowContent M = τ then ∏ r : Fin 5, ∏ j : Fin 5, (g : Matrix (Fin 5) (Fin 5) ℂ) (M r j) j else 0) =
      ∑ M : Fin 5 → Fin 5 → Fin 5,
        (W_fn (rowContent M) : ℂ) * ∏ j : Fin 5, ∏ r : Fin 5, (g : Matrix (Fin 5) (Fin 5) ℂ) (M r j) j := by
    refine Finset.sum_congr rfl fun M _ => ?_
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [Finset.prod_comm]
  rw [hstep1]
  have hstep2 :
      ∑ M : Fin 5 → Fin 5 → Fin 5,
        (W_fn (rowContent M) : ℂ) * ∏ j : Fin 5, ∏ r : Fin 5, (g : Matrix (Fin 5) (Fin 5) ℂ) (M r j) j =
      ∑ col : Fin 5 → Sym (Fin 5) 5, ∑ M : Fin 5 → Fin 5 → Fin 5,
        if colContent M = col then
          (W_fn (rowContent M) : ℂ) * ∏ j : Fin 5, ∏ r : Fin 5, (g : Matrix (Fin 5) (Fin 5) ℂ) (M r j) j
        else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun M _ => ?_
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hstep2]
  apply Finset.sum_eq_zero
  intro col _
  have h2 :
      ∑ M : Fin 5 → Fin 5 → Fin 5,
        (if colContent M = col then
          (W_fn (rowContent M) : ℂ) * ∏ j : Fin 5, ∏ r : Fin 5, (g : Matrix (Fin 5) (Fin 5) ℂ) (M r j) j
        else 0) =
      ((F_col col : ℤ) : ℂ) * ∏ j : Fin 5, ((col j).1.map (fun k => (g : Matrix (Fin 5) (Fin 5) ℂ) k j)).prod := by
    rw [F_col, Int.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun M _ => ?_
    by_cases hcM : colContent M = col
    · rw [if_pos hcM, if_pos hcM]
      apply congrArg ((W_fn (rowContent M) : ℂ) * ·)
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [← hcM]
      simp [colContent, Finset.prod_eq_multiset_prod]
    · rw [if_neg hcM, if_neg hcM]; simp
  rw [h2, F_col_eq_zero col, Int.cast_zero, zero_mul]

def s_0302 : Sym (Fin 5) 5 := ⟨{1, 1, 1, 3, 3}, by decide⟩
def s_1220 : Sym (Fin 5) 5 := ⟨{0, 1, 1, 2, 2}, by decide⟩
def s_3200 : Sym (Fin 5) 5 := ⟨{0, 0, 0, 1, 1}, by decide⟩
def s_5000 : Sym (Fin 5) 5 := ⟨{0, 0, 0, 0, 0}, by decide⟩

def tau0 : Fin 5 → Sym (Fin 5) 5
  | ⟨0, _⟩ => s_0302
  | ⟨1, _⟩ => s_1220
  | ⟨2, _⟩ => s_3200
  | ⟨3, _⟩ => s_5000
  | ⟨4, _⟩ => s_5000

lemma W_fn_tau0 : W_fn tau0 = 1600 := by
  have h4 : ∀ r : Fin 5, (4 : Fin 5) ∉ (tau0 r).1 := by
    intro r; fin_cases r <;> decide
  have hc0 : symCode s_0302 = 110 := by decide
  have hc1 : symCode s_1220 = 300 := by decide
  have hc2 : symCode s_3200 = 720 := by decide
  have hc3 : symCode s_5000 = 1080 := by decide
  unfold W_fn
  rw [if_pos h4]
  change wVal (sort5Key (symCode s_0302) (symCode s_1220) (symCode s_3200) (symCode s_5000) (symCode s_5000)) = 1600
  rw [hc0, hc1, hc2, hc3]
  decide +kernel

lemma monomOf_tau0_deg : (monomOf tau0).degree = 5 := by
  have h1 : ∀ (S : Finset (Fin 5)), (∑ r ∈ S, Finsupp.single (tau0 r) (1 : ℕ)).sum (fun _ n => n) = S.card := by
    intro S
    induction S using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finsupp.sum_add_index' (by intro _; rfl) (fun _ _ _ => rfl),
        Finsupp.sum_single_index rfl, ih, Finset.card_cons]
      omega
  change (∑ r : Fin 5, Finsupp.single (tau0 r) (1 : ℕ)).sum (fun _ n => n) = 5
  exact (h1 Finset.univ).trans (by decide)

end OMADisproof95395

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_95395.main) := by
  intro hmain
  have h55 := hmain 5 5 (le_refl 5)
  let P0 : MvPolynomial (Sym (Fin 5) 5) ℂ :=
    MvPolynomial.monomial (OMADisproof95395.monomOf OMADisproof95395.tau0) 1
  have hP0_hom : P0 ∈ MvPolynomial.homogeneousSubmodule (Sym (Fin 5) 5) ℂ 5 := by
    rw [MvPolynomial.mem_homogeneousSubmodule]
    exact MvPolynomial.isHomogeneous_monomial 1 OMADisproof95395.monomOf_tau0_deg
  have hP0_span : P0 ∈ Submodule.span ℂ
      (Set.range fun g : Matrix.GeneralLinearGroup (Fin 5) ℂ =>
        OMA.S_mo_95395.act 5 g ((MvPolynomial.X (OMA.S_mo_95395.s0 5) : MvPolynomial (Sym (Fin 5) 5) ℂ) ^ 5)) := by
    rw [h55]; exact hP0_hom
  have hle : Submodule.span ℂ
      (Set.range fun g : Matrix.GeneralLinearGroup (Fin 5) ℂ =>
        OMA.S_mo_95395.act 5 g ((MvPolynomial.X (OMA.S_mo_95395.s0 5) : MvPolynomial (Sym (Fin 5) 5) ℂ) ^ 5)) ≤
      LinearMap.ker OMADisproof95395.phi := by
    rw [Submodule.span_le]
    rintro _ ⟨g, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    exact OMADisproof95395.phi_act_eq_zero g
  have hzero : OMADisproof95395.phi P0 = 0 := hle hP0_span
  have hnz : OMADisproof95395.phi P0 = (1600 : ℂ) := by
    change OMADisproof95395.phi (MvPolynomial.monomial (OMADisproof95395.monomOf OMADisproof95395.tau0) 1) = 1600
    rw [OMADisproof95395.phi_monomial_monomOf, OMADisproof95395.W_fn_tau0]
    norm_num
  rw [hnz] at hzero
  norm_num at hzero
