# Restricted sums in a partition of an interval

23 December 2026. Earlier note, superseded by GREEN25.md and kept for reference.

For every sufficiently large $N$ there is a partition of $[N]=\{1,\ldots,N\}$ into $k$ nonempty classes for which
$$
 \log k \ll (\log N)^{2/3}(\log\log N)^{1/3},
 \qquad
 \frac{1}{N}\left|\bigcup_{A\in\mathcal P}(A\mathbin{\widehat+}A)\right|
 \ll \left(\frac{\log\log N}{\log N}\right)^{1/3}.
$$
Here $A\mathbin{\widehat+}A=\{x+y:x,y\in A,\ x\ne y\}$. The two bounds hold for the same partition. In particular, for every fixed $0<\epsilon\le1$, fewer than $N^\epsilon$ colours suffice to make the union smaller than $N/10$. A second construction gives a power saving in the number of sums when $\lceil N^\epsilon\rceil$ colours are available.

For [Green 25](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=15) this determines the exponent of $N$ in the threshold. Its sharp order remains open. For [Green 28](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=16) a sufficiently light first exceptional face forces a sum with at least three representations in its own row. This leaves the general dice conjecture open.

## 1. Green 25

Write $U(\mathcal P)$ for the union above and $K(N)$ for the least number of parts for which $10|U(\mathcal P)|<N$ is possible. Refining a partition can only remove sums. Thus Green's assertion holds for $1\le k<K(N)$ and fails for $K(N)\le k\le N$.

Put $n=2^t$ and define
$$
 L_t=2^{1024 n^3t}, \qquad C_t=2^{1048576 n^2t}.
$$
For $t\ge10$ and $L_t\le N<L_{t+1}$, every integer $k$ in $[C_t,N]$ admits a partition into exactly $k$ parts with
$$
                  10n\,|U(\mathcal P)|<N.                     \tag{1}
$$
The [finite theorems](Transfer/Green25Shell.lean) are `Transfer.Shell.threshold` and `Transfer.Shell.green25`. They include the existence of $t$ for every $N\ge L_{10}$ and the inequality $C_t\le L_t$. Taking logs gives $\log N\asymp n^3t$ and $\log\log N\asymp t$, hence the bounds at the start. In particular
$$
      0\le \frac{\log K(N)}{\log N}\le \frac{\log C_t}{\log L_t}=\frac{1024}{n}\longrightarrow0.
$$
The starting length in (1) is enormous. The estimate is asymptotic.

The [Formal Conjectures entry](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/GreensOpenProblems/25.lean) separates the open threshold question from a solved upper bound. [Kitamura's construction](https://github.com/KitaKen1/green-25-upper-bound) uses $\lceil N^{23/40}\rceil$ parts for all sufficiently large $N$. Equation (1) improves this to $N^{o(1)}$. The [literature check](https://mathworld.wolfram.com/Sumset.html) supports this comparison. Priority is unverified.

In the other direction, [Xie and Huang](https://delphi.science/r/palomar/PALOMAR-2026-12-03-000005) give $|U|\ge N-k r_3(N)$, where $r_3(N)$ is the largest size of a subset of $[N]$ free of nonconstant three-term progressions. Indeed the points of each class whose doubles are absent from $U$ form such a set. This leaves a gap between $9N/(10r_3(N))$ and $C_t$ for the first failure.

### Why the midpoint matters

The [Katz–Tao argument](https://github.com/mkwatson/four-slope-below-7-4/blob/618ee17937b85f021902736cb5b873f9663d8fe2/PROOF.md) counts an output by a midpoint determined by two labels. Here the direction is reversed. We colour the endpoints so that *every* monochromatic pair has its midpoint in one small exceptional set. The cost of a midpoint is paid once, however many pairs or colours produce it.

The use of several distance scales and smaller concentric balls owes much to the [thin shell construction for Erdős 160, research log 32](https://github.com/555tery/quandle-orbit-series/issues/135) and [Arifuddin's account of the Davis colourings](https://itsdavis.com/solved-conjectures/results/ruzsa-uniform-progressions/erdos-160/colouring/). The change here is to choose a centre by averaging a potential with two costs, then charge both costs to the fraction of the remaining points just coloured. This gives a direct argument in the full dimension. The transfer from Green 27 is at the level of the averaging and counting arguments. The Pascal bound and the coincidence law themselves are not hypotheses.

### One scale

Let $X$ be a finite set of $M>0$ points in $\mathbb R^d$. Fix $0<\delta\le1$, $r>0$ and $s=\delta r$. We want to control pairs with distance in $[s/2,s]$. Put
$$
 b=1-\delta^2/32,\qquad P=(1+\delta)^d,\qquad B=M b^d.
$$
There is a colouring with at most $16P\log(M+1)$ colours and a set $T\subseteq X$ of size at most $8B\log(M+1)$ containing every midpoint in $X$ of a monochromatic pair in this distance range. See [the covering lemma](Transfer/Cover.lean).

Start a colour with $q$ uncoloured points. All are eligible. Write $E$ for the points still eligible, initially all $q$. As long as $|E|>q/2$, choose a centre $z$ and form three sets in closed balls,
$$
 A_z=E\cap B(z,r),\quad H_z=E\cap B(z,(1+\delta)r),\quad
 D_z=X\cap B(z,br).
$$
We can choose $z$ so that
$$
                 |A_z|>\frac{|H_z|}{4P}+\frac{q|D_z|}{4B}.        \tag{2}
$$
Integrate both sides over $z$ and divide by the volume of a ball of radius $r$. The left integral becomes $|E|$ and the right becomes $|E|/4+q/4$. This is the whole [selection argument](Transfer/Volume.lean). In particular the charge for $D_z$ counts points anywhere in $X$, including those already coloured.

Give $A_z$ the current colour, remove $H_z$ from eligibility for this colour, and add $D_z$ to $T$. Points in different clusters of this colour are more than $s$ apart. If $x,y$ belong to one cluster and $\|x-y\|\ge s/2$, their midpoint $w$ satisfies
$$
 \|w-z\|^2
 =\tfrac12(\|x-z\|^2+\|y-z\|^2)-\tfrac14\|x-y\|^2
 \le r^2(1-\delta^2/16)\le b^2r^2.
$$
Thus $w\in T$ whenever $w\in X$. This proves the [geometric step](Transfer/Cluster.lean).

When eligibility falls to at most $q/2$, let $a$ be the number just coloured and $u$ the number of exceptional points contributed by this colour. The removed sets are disjoint. Summing (2) gives
$$
                  \frac{q}{8P}+\frac{qu}{4B}\le a.
$$
Restart on the $q-a$ points still uncoloured. The drop of $\log(q+1)$ is at least $a/(q+1)\ge a/(2q)$. Consequently one colour costs at most $16P$ times this drop and $u$ is at most $8B$ times the same drop. Summation proves both assertions. Charging a fresh allowance of order $B$ for each colour would lose a factor of order $P$.

### Putting the scales together

Take $m=2^n$, $d=\lfloor\log_m N\rfloor$, $X=\{0,\ldots,m-1\}^d$ and $M=m^d$. The choice of $t$ gives
$$
               1024n^2t\le d\le16384n^2t.
$$
Record the parity of each digit. Apply the lemma with $\delta=1/n$ and $s=2^j$ for $0\le j<8n$. Every nonzero distance in $X$ lies in one of these intervals, since it is at least one and at most $m\sqrt d\le 2^{8n-1}$. Record all the colours and take the union of the exceptional sets. Equal colours guarantee an integral midpoint, and the scale of the distance puts it in this union.

The [explicit inequalities](Transfer/Cost.lean) in the proof use
$$
 P\le e^{d/n}\le 2^{32768nt},\qquad
 b^d\le e^{-d/(32n^2)}\le 2^{-32t},\qquad
 \log(M+1)\le 2^{15+4t}.
$$
Hence [one scale](Transfer/Net.lean) takes at most $2^{65536nt}$ colours, and the combined exceptional set $T$ has $40n|T|\le M$. Including digit parities and a factor $m$ for the block index, the palette has size at most
$$
                 2^{n+d+8n\cdot65536nt}\le C_t.
$$

Finally write $x-1=jM+\operatorname{val}(X_x)$ for $x\in[N]$, where $\operatorname{val}$ reads the $d$ digits in base $m$. Include $j$ in the colour. A same-colour pair of distinct integers has sum $2+2jM+2\operatorname{val}(w)$ for some $w\in T$. The number of blocks, including a possible short last block, is at most $m$ and at most $2N/M$. Thus $|U|\le 2N|T|/M\le N/(20n)$. Splitting off individual points attains every prescribed count up to $N$. The [digit argument](Transfer/Balls.lean) and [passage to a partition](Transfer/Partition.lean) use ordinary integer addition throughout.

### A second route via overlaps

This proof gives a different trade-off. For every integer $p\ge1$, take $N\ge 2^{2^{100p}}$ and $N^{1/p}\le k\le N$. Then some partition into $k$ classes satisfies
$$
                     10|U| < N^{1-1/Q},\qquad Q=8(2^{10p})^7.
$$
The [Lean theorem](Transfer/Green25.lean) clears the fractional exponent by taking $Q$th powers. A short proof explains which part of the coincidence calculation survives.

Use $m=2^{10p}$, $d=1+\lfloor\log_m N\rfloor$. The one-slot overlap and product moment suggest weighting a word $y$ relative to $x$ by
$$
               \prod_i (1+m\,\mathbf 1_{x_i=y_i}).
$$
The sum over $y$ is $(2m)^d$. Words at Hamming distance $D\le d/m$ contribute at least $m^{d-D}\ge m^d/2^d$ each. So a [greedy colouring](Transfer/Code.lean) with $4^d+1$ colours separates all distinct such pairs.

For a digit $j$ put $f(j)=\sum_{b=0}^{m-1} b^2-mj^2$. For each word choose a common cyclic shift $h$ of its digits for which the shifted total score is nonnegative. Such a shift exists by averaging. Record $h$, the original digit parities, the wrap indicators for that shift and the greedy colour. The cost is at most $m4^d(4^d+1)\le k$. For a distinct matching pair the shifts wrap on the same coordinates, so the shifted midpoint is the average of the shifted words. Its score exceeds the average endpoint score by
$$
               \frac m4\sum_i(x_i-y_i)^2\ge mD>d.
$$
The [midpoint calculation](Transfer/Midpoint.lean) uses the parity tags here.

For fixed $h$, $f$ is centred under a uniform digit and $|f|\le m^3$. At $\lambda=1/(2m^6)$, the inequality $e^u\le1+u+u^2$ for $|u|\le1$ gives an exponential moment at most $\exp(1/(4m^6))$ per digit. Multiplication and summation over $h$ bound the number of possible midpoints by $m^{d+1}\exp(-d/(4m^6))$. The [score estimate](Transfer/Score.lean) counts the exceptional words only once across colours. The starting length above lets half the saving absorb the incomplete cube and the shifts.

There is also a [multiscale version](Transfer/Threshold.lean) with a free integer $r$. If $u\ge4$, $u<2^r$, $N\ge2^{65536u^7r}$ and $N^{42(1+\lfloor\log_2 u\rfloor)}\le k^u$ with $k\le N$, it gives $10\cdot 2^r|U|<N$. At each binary period $p$ choose a shift maximising the sum of $j(p-j)$ over shifted residues. [Second differences](Transfer/Cuts.lean) bound the number of digits near a cut. At the [last period where the quotient words differ](Transfer/Levels.lean), the overlap bound forces many digits to move. At twice that period all quotients agree, so [quadratic interpolation](Transfer/Lift.lean) and a [grid of shifts](Transfer/Grid.lean) detect the midpoint. In particular $r=u$ permits a stretched exponential saving in $|U|/N$ with a subpower palette.

## 2. Green 28

[Letac's question](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/GreensOpenProblems/28.lean) asks whether two independent, finitely supported integer dice must each be fair if the sum is uniform on its support. [Davis](https://itsdavis.com/solved-conjectures/results/letac-unfair-dice/) proves fairness under a global limit of two representations per sum. The partner map and its missing endpoint already appear in this line of work, in particular [twinheterodox, §5](https://hexagonmath.org/pdf/2612.00755v1#page=9). Here a restriction to columns of large weight gives a local count. Arbitrarily many other totals may have three or more representations.

Let $A,B\subset\mathbb Z$ be the supports. Divide each die's weights by its weight at the least label, calling the results $f_i,g_j$. The least total has a unique representation. Thus the sum of products at each attainable total is now one. Comparing each entry with the entry paired with the other die's least label gives $0<f_i,g_j\le1$. The greatest labels have weight one as well. Write $r(s)$ for the number of pairs in $A\times B$ summing to $s$.

Suppose $i$ is the first label of the first die with weight $a=f_i<1$. If $a\le7/20$, then
$$
                 \exists j\in B,\quad g_j\ge1-a,\quad r(i+j)\ge3.       \tag{3}
$$
Theorem `Transfer.Dice.green28` is stated in the original weights. It assumes positive real weights and constant convolution on all nonempty fibres. Probabilities are a special case.

More generally let $J_b=\{j\in B:g_j\ge b\}$ and $T_b=\{j\in J_b:r(i+j)\ge3\}$. For **any** row of weight $a\le1/2$ and any $b$ with $2b(1-ab)>1$,
$$
                      |J_b|\le |T_b|+|J_{1-a}|.                         \tag{4}
$$
The inequality is strict in the first lighter row. Taking $b=1-a$ proves (3) whenever $2(1-a)(1-a(1-a))>1$, which includes $a\le7/20$. Taking $b=2/3$ when $a\le1/3$ forces at least $1+|J_{2/3}\setminus J_{1-a}|$ totals with three or more representations on that first row.

For each $j\in J_b\setminus T_b$ there is exactly one other pair $(p,h)$ at $i+j$, since $ag_j<1$. Send $j$ to $h$. The equation $f_pg_h=1-ag_j$ places $h$ in $J_{1-a}$. In the first lighter row the map misses $\max B$. Indeed $h=\max B$ would force $p<i$ and hence $f_pg_h=1$.

If distinct columns $j,k$ with weights $x,y$ meet at $h$, their partner rows $p,q$ satisfy $p+k=q+j$. This is where the rectangle argument enters. The crossed cells consume at most the unit mass of that total, so $f_p y+f_q x\le1$. Multiply by $g_h$ to get
$$
                    1\ge g_h\ge x+y-2axy\ge2b(1-ab).
$$
The function $x+y-2axy$ is increasing in each variable on $[b,1]^2$ since $a\le1/2$. This contradicts the cut condition. The map is injective, proving (4). Only the cells followed along row $i$ need exact partners. The crossed total can have any multiplicity.

If $a<1/2$ on the first lighter row and every $j\in J_{1-a}$ has $r(i+j)\le2$, the same map on $J_{1-a}$ must have a collision because it misses the largest column. Then two narrow weight ranges share a nonzero difference,
$$
 \begin{gathered}
 p-q=j-k\ne0,\qquad p,q\in A,\quad p,q>i,\quad j,k\in B,\\
 1-a<f_p,f_q\le\frac1{2(1-a)},\qquad 1-a\le g_j,g_k<1.
 \end{gathered}
$$
Indeed $x=1$ would give $g_h\ge1+(1-2a)y>1$, and likewise for $y$. The bounds on $f_p=(1-ax)/g_h$ follow from $2b(1-ab)\le g_h\le1$ at $b=1-a$. Both partner weights are below one and above $a$, placing the rows strictly after $i$. The argument leaves open the case where the required third representations exist, as well as the possibility of the displayed overlap for larger $a$.

The Lean proofs of these statements, extended as described in [GREEN25.md](GREEN25.md), are in [Transfer](Transfer).
