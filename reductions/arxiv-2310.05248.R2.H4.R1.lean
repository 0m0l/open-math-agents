import OMAReductions.R_arxiv_2310_05248_R2
import Mathlib

/-!
# A proposed proof for arbitrary left degrees and right degrees at most three

Write X for the left side and call its vertices points. Each right vertex is a label,
containing its neighboring points. A path links successive points by different labels,
with labels used only once across a cover. This gives exactly the desired paths, since
we can trim right ends. A singleton, short or long path has one, two or at least three
points respectively. The score of S is its size less the number of labels containing
at least two of its points. Multiplicities count.

H1 and H2 are the matching and score implications. H3 is a proposed certificate theorem.
Here is the mathematical argument for H3, still to be formalized. H4 retains larger ranks.

## Disposing of singletons

Take a cover minimizing first path count, then singleton count. A label through a
singleton cannot be used on a path of order at least three. Split there, leave a
piece of order at least two alone and attach the singleton to the cut end of the
other piece with this label. This would decrease the singleton count. An unused
label through a singleton can only also meet middle points of paths of order three.
An end would allow a merger. At any other interior point split beside it so the
piece away from it has at least two points and attach the singleton at the exposed
point, again saving a singleton.

Permit a singleton to replace either end of a short path whose label contains it.
Also permit replacement of either end of a three-point path when an unused label
joins the singleton to its middle, using that label and releasing the displaced
one. The displaced point becomes a singleton. Mark a path position touched if
any sequence of these operations changes it. With s singleton positions and a,b
touched positions of orders two and three, the set R of possible singleton points
has size s+2a+2b. At the first change of a position either original end may be
displaced. These points always occupy just the singleton and touched end positions.

Let Z consist of all untouched nonsingleton paths. For S on Z the score of S union
R is at least the score of S plus s+a+2b. Indeed take any label meeting R and
doubling on this union, and a state where one of its R points is a singleton. An
unused label could only reach a three-point middle outside R, which would then
be touched and outside Z. A used label must be on a touched short path. These
a labels are fixed. Restrict to Z. The discarded path labels cannot be used on
Z since each already contains its two assigned points outside Z. Hence we can
combine any cover on Z with the discarded paths. Induct on the number of points
if s is positive, enlarging the score set by R and retaining the two partial
matchings on the inductive terminals. The empty case is immediate.

## Charging the terminals

We are left with an optimum cover without singletons. Let T consist of its 2k
ends. Join two ends in an ordinary graph when some label contains both. For the
incidence graph restrict labels to T, discard traces of size below two and keep one
representative of each repeated pair. Keep every triple. An adjacency across paths
must be paid by an assigned label, else merge. The assigned link contains one of
these ends by rank three. Charge that end for a long path, both ends for a short
path. This charges the trace size minus one. For a pair trace on the two ends of
one path prefer an assigned representative, which necessarily uses a terminal link
on this path. Charge its end. If there is an unused chord between the ends, no
cross label can be assigned on that path. Otherwise close by the chord, open at
the cross label and use it to merge. This works also on a short path. Thus for an
unused chord we can charge either end and the other stays uncharged.

Charges are disjoint. A connected component with v points and b retained labels
has at most v+b incidences, hence at most one cycle. In a cyclic component all
points are charged by their own terminal links, as an unused chord or a short
path paying for a pair would leave a point uncharged. Call the union of traces
along the unique cycle its core. Each cycle label charges at least one cycle
point, hence exactly one by counting. Each cycle triple additionally charges
its extra point, paired on a short path with the charged cycle point. Thus a long
end in the core pays for a pair leading to another cycle point. A short path
meeting the core lies entirely in it.

## Matching while scoring

Match an incidence degree-one point on a pair to its neighbor and remove both,
selecting just the first for S. Match two leaves on a triple to each other and
remove both, selecting both at cost at most one. Select isolated points, removing
them unmatched into I. Restrict traces after removal and discard traces smaller
than two. A selected point removed at a step lies on no trace still active after
that step. In a remaining component with v points, a pairs, b triples and l leaves
we have 2v-l ≤ 2a+3b ≤ 2v-b and l ≤ b. Hence each triple has one leaf and all
other points have degree two. Removing leaves gives the original incidence
cycle, possibly with two parallel links. Expand each triple to a two-link path
through its leaf. Match successive points of this expanded cycle, putting the one
missed point if odd into J. Thus there is at most one J point per core. Select a
maximum independent set of this cycle. When both nonleaves of a triple are taken,
add the leaf to pay for that triple. This gives at least half the size rounded
down. Before restoring originally repeated pairs, remove one selected point on
any such pair selected twice. This costs nothing in score since the representative
disappears. Overall twice the score is at least 2k plus the size of I minus that
of J. Each matching pair is an ordinary adjacency.

## Excluding alternating routes

Minimize the number of cyclic components among optimum covers without singletons.
Superimpose the constructed matching M and the perfect matching P pairing ends of
paths. Treat the missed points as fixed by M. If two J points are connected, an
alternating chain connects different cores. Traversing the cover paths in order
gives distinct oriented paths, the exit of each adjacent to the next entry. Say
points are linked if they can be joined in the ordinary graph using only short
ends internally, allowing a zero-length walk. Omitting short paths from the list
gives a route of distinct long paths, first entry linked to core A, each exit
linked to the next entry and final exit linked to core B. A route is nonempty
because A and B are in different ordinary components.

Among all such routes over all covers minimizing the cycle count, minimize the
sum of orders of listed paths. Write the first as x,w,...,z. Let W consist of
A and every short end linked to A. The fixed linking walks from z onwards avoid
W entirely. Otherwise a suffix links a later entry to A, giving a shorter route,
or connects A to B. In particular z and the ends of later listed paths avoid W.

Build W from A by adding adjacent short pairs. Every point added is charged by
a trace inside the current set. This holds initially on the core. A cross
adjacency from a new short pair into the set cannot charge the already charged
points, so is paid by that short pair's triple leading into the set. Similarly
the label of x,w leads into W, either directly on the cycle or by the cross
adjacency of x to W. If its target is not a cycle point it lies on a short
pair. Follow its triple to the next target, strictly earlier in the construction
until the core. From an extra point use the triple to reach the cycle point
it does not charge. Thus the targets are ends u_i of distinct intervening short
paths u_i,v_i and then a cycle point c on a separate path. Replace the links
x,w and u_i,v_i successively by x,u_1 then v_i,u_(i+1) and finally v_last,c,
retaining the labels. If direct, replace x,w by x,c. This shortens the first
path by one and extends the path at c. No later listed path is used. Only c
leaves T and only w enters. Short internal points of the fixed walks are untouched.

Removing c kills one cycle. Other cycles survive adding w, since distinct pair
traces cannot coalesce by enlargement and triples are retained. Any new cycle
has w in its core, possibly as an extra point, since a cycle whose labels all
miss w would survive restriction and pair suppression. There is at most one
such new cycle by the component bound, and there must be one by minimality.
So the new cover still minimizes the cycle count and the new core is distinct
from the surviving core containing B. If the shortened path is long, use it
starting at w. If short, z is in the new core as well, so omit this first path.
The remaining walks still work. An empty list would connect different cores in
the ordinary graph. In either case the sum of orders decreases, a contradiction.

Thus distinct J points are separated, as required for the certificate in H3.
-/

namespace OMA.R_arxiv_2310_05248_R2_H4_R1
open Finset OMA.S_arxiv_2310_05248

/-- In a union of two matchings, separated marked ends inject into the other missed ends. -/
def H1 : Prop :=
  ∀ (m : ℕ) (T I J : Finset (Fin m)) (P M : Fin m → Fin m),
    (let R := fun x y => x ∈ T ∧ (P x = y ∨ M x = y);
    (∀ x ∈ T, P x ∈ T ∧ P (P x) = x ∧ P x ≠ x) ∧
    (∀ x ∈ T, M x ∈ T ∧ M (M x) = x) ∧
    I ⊆ T ∧ J ⊆ T ∧ Disjoint I J ∧
    (∀ x ∈ T, M x = x ↔ x ∈ I ∨ x ∈ J) ∧
    (∀ x ∈ J, ∀ y ∈ J, Relation.EqvGen R x y → x = y)) → J.card ≤ I.card

/-- Count the full family of labels, including repeated pairs. -/
def H2 : Prop :=
  ∀ (m n : ℕ) (G : SimpleGraph (Fin m ⊕ Fin n)) (N : Fin n → Finset (Fin m)),
    (∀ y x, x ∈ N y ↔ G.Adj (Sum.inl x) (Sum.inr y)) →
    ∀ S : Finset (Fin m),
    S.card ≤ deficiency G + (univ.filter fun y => 2 ≤ (N y ∩ S).card).card

/-- The matching certificate with the score obtained during leaf removal. -/
def H3 : Prop :=
  ∀ (m n : ℕ) (G : SimpleGraph (Fin m ⊕ Fin n)),
    (∀ a b : Fin m, ¬ G.Adj (Sum.inl a) (Sum.inl b)) →
    (∀ a b : Fin n, ¬ G.Adj (Sum.inr a) (Sum.inr b)) →
    ∀ N : Fin n → Finset (Fin m),
    (∀ y x, x ∈ N y ↔ G.Adj (Sum.inl x) (Sum.inr y)) →
    (∀ y, (N y).card ≤ 3) →
    ∃ (k : ℕ) (start finish : Fin k → Fin m ⊕ Fin n)
      (paths : ∀ i, G.Path (start i) (finish i)),
      (∀ i j, i ≠ j → List.Disjoint (paths i).val.support (paths j).val.support) ∧
      (∀ x : Fin m, ∃ i, Sum.inl x ∈ (paths i).val.support) ∧
    ∃ (S T I J : Finset (Fin m)) (P M : Fin m → Fin m),
    (∀ x ∈ T, M x ≠ x → ∃ y, x ∈ N y ∧ M x ∈ N y) ∧
    (∀ x ∈ T, ∃ i, Sum.inl x = start i ∧ Sum.inl (P x) = finish i ∨
      Sum.inl (P x) = start i ∧ Sum.inl x = finish i) ∧
    2*k + I.card + 2*(univ.filter fun y => 2 ≤ (N y ∩ S).card).card ≤
      2*S.card + J.card ∧
    (let R := fun x y => x ∈ T ∧ (P x = y ∨ M x = y);
    (∀ x ∈ T, P x ∈ T ∧ P (P x) = x ∧ P x ≠ x) ∧
    (∀ x ∈ T, M x ∈ T ∧ M (M x) = x) ∧
    I ⊆ T ∧ J ⊆ T ∧ Disjoint I J ∧
    (∀ x ∈ T, M x = x ↔ x ∈ I ∨ x ∈ J) ∧
    (∀ x ∈ J, ∀ y ∈ J, Relation.EqvGen R x y → x = y))

/-- The part with at least one right degree above three. -/
def H4 : Prop :=
  ∀ (m n : ℕ) (G : SimpleGraph (Fin m ⊕ Fin n)),
    (∀ a b : Fin m, ¬ G.Adj (Sum.inl a) (Sum.inl b)) →
    (∀ a b : Fin n, ¬ G.Adj (Sum.inr a) (Sum.inr b)) →
    ∀ N : Fin n → Finset (Fin m),
    (∀ y x, x ∈ N y ↔ G.Adj (Sum.inl x) (Sum.inr y)) →
    (∃ y, 4 ≤ (N y).card) →
    ∃ (k : ℕ) (start finish : Fin k → Fin m ⊕ Fin n)
      (paths : ∀ i, G.Path (start i) (finish i)),
      k ≤ deficiency G ∧
      (∀ i j, i ≠ j → List.Disjoint (paths i).val.support (paths j).val.support) ∧
      ∀ x : Fin m, ∃ i, Sum.inl x ∈ (paths i).val.support

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2310_05248_R2.H4 := by
  intro alt score small large m n G left right N hn _ _ _
  by_cases high : ∃ y, 4 ≤ (N y).card
  · exact large m n G left right N hn high
  push Not at high
  obtain ⟨k,s,t,p,dis,cov,S,T,I,J,P,M,_,_,gain,cert⟩ :=
    small m n G left right N hn (fun y => by specialize high y; omega)
  have matched := alt m T I J P M cert
  have bound := score m n G N hn S
  exact ⟨k,s,t,p,by omega,dis,cov⟩

end OMA.R_arxiv_2310_05248_R2_H4_R1
