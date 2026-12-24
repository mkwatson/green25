# The first failure in Green’s Problem 25

23 December 2026

Partition $[N]=\{1,\ldots,N\}$ into $k$ nonempty classes and write $U$ for the set of sums of two distinct members of a common class. Put $u=|U|$. We study the least $k=K(N)$ for which $10u<N$ is possible. Since splitting a class can only remove sums and the singleton partition gives $u=0$, Green’s property holds exactly for $1\le k<K(N)$ when $N\ge1$.

*Theorem 1.* Put $L=\lfloor\log_2 N\rfloor$, $t=\lfloor\log_2 L\rfloor$ and
$$
 G(x)=2^{2^{-13}(\log_2 x)^{1/9}}.
$$
For $N\ge80$ the [lower bound](Transfer/Fold.lean) is $K(N)>G(N)$. For $L\ge2^{40}$ the [upper bound](Transfer/First.lean) is
$$
                 \log_2 K(N)\le 8 L^{2/3}t^{1/3}.                 \tag{1}
$$
Thus $K(N)$ grows faster than every fixed power of $\log N$ but more slowly than every positive power of $N$. The order of $\log K(N)$ remains open.

*Theorem 2.* Let $p$ be a positive integer. If $N\le k^p$, $k\le N$ and
$$
       L\ge 16896p^3(64+6\lfloor\log_2 p\rfloor),
$$
there is a partition into exactly $k$ classes with
$$
       10u<N^{1-1/Q},\qquad Q=2162688p^3.                       \tag{2}
$$
The earlier note *Restricted sums in a partition of an interval* obtains the order in (1) from $L=10\cdot 2^{40}$. Its [fixed-power result](Transfer/Green25.lean) gives $Q=8\cdot 2^{70p}$, and its [variable-scale estimate](Transfer/Threshold.lean) already permits a polynomial dependence on $p$, with a seventh power and logarithmic losses. Separating short pairs first gives the [cubic dependence](Transfer/Trade.lean) in (2). Section 4 explains why both exponents are sharp for the cost estimates used here.

*Comparison with the literature.* [Green](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=15) gives the Erdős, Sárközy and Sós bounds of order $\log\log N$ and $N/\log N$ on the two sides. Ruzsa’s 2004 construction allows the underlying set to vary. The [Formal Conjectures entry](https://github.com/google-deepmind/formal-conjectures/blob/ca3d298ab9e94dbd5ad36bbfc6a761b63f136201/FormalConjectures/GreensOpenProblems/25.lean) records [Kitamura’s upper bound](https://github.com/KitaKen1/green-25-upper-bound) of $\lceil N^{23/40}\rceil$. The strongest lower estimate we found combines [Xie and Huang’s reduction](https://github.com/google-deepmind/formal-conjectures/issues/8859) with [Raghavan’s preprint](https://arxiv.org/abs/2603.27045). It gives
$$
              \log K(N)\gg (\log N)^{1/6}/\log\log N.
$$
The comparison with Raghavan uses an external theorem. The [Lean proofs](Transfer.lean) include the Roth bound with exponent $1/9$ and all three theorems here. The [lower](Transfer/Lower.lean) and [upper](Transfer/Answers.lean) witnesses for Formal Conjectures are $\ln N$ and $2^b$, where $b$ is the largest integer at most $L$ with $b^3\le512L^2t$.

## 1. Delete after reduction modulo an odd integer

Write $r_3(S)$ for the largest size of a subset of $S$ without a nonconstant three-term arithmetic progression. In a class $A$, keep the points $x$ with $2x\notin U$. A progression $x,y,z$ among them would put $2y=x+z$ in $U$. As doubling is injective, this gives the [Xie and Huang inequality](https://delphi.science/r/palomar/PALOMAR-2026-12-03-000005) in the form
$$
       N\le u+\sum_A r_3(A)\le u+k r_3([N]).                    \tag{3}
$$
At the first failure, $10K(N)r_3([N])>9N$. Inserting Raghavan’s bound gives the estimate in the introduction. The earlier Lean proof assumed a quantitative upper bound on $r_3([N])$ at this step.

*Lemma.* For any positive odd $m$ and $N\le qm$, put $T=U\bmod m$. Then
$$
       N\le q|T|+k\,r_3(\mathbb Z/m\mathbb Z).                  \tag{4}
$$

*Proof.* Delete $x$ if $2x\bmod m$ lies in $T$. Each residue of $T$ costs at most one deletion in each of the $q$ consecutive blocks of length $m$, since $2$ is invertible. Now suppose two survivors $x,z$ in one class coincide modulo $m$. If they were distinct, their sum would put $2x\bmod m$ in $T$. Thus reduction is injective on the survivors of each class. The same test with $x+z\equiv 2y$ rules out a nonconstant progression in their image. Summing proves (4).

The method of [Kelley and Meka](https://arxiv.org/abs/2302.05537), with the [Bloom and Sisask exponent](https://arxiv.org/abs/2309.02353), yields the following bounds in [Schlesinger’s formalization](https://www.cslib.io/cslib-frontier/CslibFrontier/Foundations/Combinatorics/Additive/KelleyMekaRoth.html).
$$
 r_3([N])\le 4N/G(N),\qquad r_3(\mathbb Z/m\mathbb Z)\le 2m/G(m).
$$
Consequently $(N-qu)G(m)\le2mk$. We use this twice when $10u<N$.

* Take $m=2u+1$ and $q=\lfloor N/m\rfloor+1$. Then $qu<3N/5$, so $NG(2u+1)<5(2u+1)k$. Coincidences among the sum residues can only strengthen this estimate.
* Take $m=2\lfloor(N+4)/10\rfloor+1$ and $q=5$. For $N\ge80$ we have $N\le5m$ and $40m\le9N$. Hence $NG(m)<4mk$. Subadditivity of the ninth root gives $G(N)/G(m)\le 2^{3/8192}<10/9$. It follows that $G(N)<k$.

The proof uses the [CSLib Frontier sources](https://github.com/cslib-community/cslib-frontier/tree/f94cbdcf742ad773666384ac98f30f0ee19763e7/CslibFrontier), ported locally to Mathlib. We replace the Boolean analysis dependency with a [moment estimate](Transfer/Roth/Signs.lean). For independent uniform signs and $S=\sum_{i=1}^{a}v_i\varepsilon_i$ with $\sum v_i^2\le a$, pairing each sign vector with its flip at $i$ in $\mathbb E[v_i\varepsilon_i S^{2j+1}]$ gives
$$
 \mathbb E S^{2j+2}\le 2(2j+1)a\,\mathbb E S^{2j},\qquad
 \mathbb E S^{2r}\le (6ra)^r.
$$

## 2. A common set of midpoints

Fix an integer $8\le n\le L$ and put $d=\lfloor L/n\rfloor$. Write $m=2^n$, $X=\{0,\ldots,m-1\}^d$ and $M=m^d$. Express $x-1=jM+\operatorname{val}(v)$, with $v\in X$ read in base $m$. Record $j$ and the parity of each digit. Two integers with the same record have an integral digit midpoint $w$, so their sum is
$$
                 2+2jM+2\operatorname{val}(w).
$$
By $M\le N<mM$, the [number of blocks](Transfer/Partition.lean) is at most $\min(m,2N/M)$, including the last one. Thus it suffices to put the midpoints of all distinct matching vectors in a common set $T\subseteq X$. We then have $u\le 2N|T|/M$.

*One distance range.* We recall the [covering argument](Transfer/Cover.lean) of the earlier note, inspired by [thin shells for Erdős 160](https://github.com/555tery/quandle-orbit-series/issues/135). For distances in $[s/2,s]$ take $r=ns$, $b=1-1/(32n^2)$, $P=(1+1/n)^d$ and $B=Mb^d$. One can use at most $16P\ln(M+1)$ colours and at most $8B\ln(M+1)$ exceptional midpoints.

To make one colour, start with $q$ uncoloured points, all eligible. While more than $q/2$ remain eligible, take concentric balls of radii $r,r+s,br$. Let $A,H$ count eligible points in the first two, and $F$ count all points of $X$ in the third. Some centre gives
$$
                     A>H/(4P)+qF/(4B).
$$
Indeed, integration over the centre, divided by the volume of the first ball, gives $|E|$ on the left and $(|E|+q)/4$ on the right for the current eligible set $E$. Colour the first ball’s eligible points, remove the second ball from eligibility, and add the third ball’s points to the exceptional set. Different clusters of this colour are more than $s$ apart. Within one cluster the squared distance of the midpoint from the centre is at most $r^2-s^2/16\le b^2r^2$ for the pairs in question.

If this colours $a$ points and adds $f$ exceptions, summing gives $a\ge q/(8P)+qf/(4B)$. The drop in $\ln(q+1)$ is at least $a/(2q)$. Telescoping over colours gives both estimates.

*Several ranges.* Suppose an integer $h\ge40$ satisfies $L<2^{h+1}$ and $33hn^2\le d$. For $J\le5n/4$ ranges, record every colour and take the union of the exceptional sets. With $e=\lfloor1.45d/n\rfloor$ the cost is at most $Je$ bits and
$$
             21\cdot 2^{\lfloor h/64\rfloor}|T|\le M.             \tag{5}
$$
Indeed $\ln(M+1)\le2^{h+1}$ and $d/n\ge264h$. Thus
$$
 \log_2(16P\ln(M+1))\le h+5+\frac{d}{n\ln 2}\le 1.45d/n-1\le e.
$$
For the other estimate use $b^d\le\exp(-33h/32)$ and $n^3\le2^{h-9}$. Cubing $21\cdot 2^{\lfloor h/64\rfloor}J\cdot8\cdot2^{h+1}$ gives at most $2^{4h+18+3\lfloor h/64\rfloor}\le \exp(99h/32)$.

## 3. Two choices of digit width

*The first failure.* Use $h=t$ and take the largest $n$ with $33tn^3\le L$. For $t\ge40$,
$$
         33t(22t)^3\le 2^t,\qquad
         33tn^2\le d\le 33.15tn^2.
$$
The first inequality holds at $40$ and persists since $(1+1/t)^4<2$. Hence $n\ge22t\ge880$, and the upper bound for $d$ follows from $L<33t(n+1)^3$.

Every nonzero distance in $X$ lies between $1$ and $2^n\sqrt d$. Use $s=2^i$ for $0\le i<J=n+\lfloor t/2\rfloor+2$. Since $d\le2^{t+1}$, these ranges suffice. The [parameter bounds](Transfer/Budget.lean) give $J\le1.025n$ and $1000n\le d$. Including block indices and digit parities, the number of bits is at most
$$
       b_0=n+d+Je\le 2.49d,\qquad
       b_0^3\le 2.49^3\cdot 33.15 L^2t\le512L^2t .
$$
In particular $b_0\le L$. By (5), $10\cdot 2^{\lfloor t/64\rfloor}u<N$. Split classes to obtain any count from $2^{b_0}$ through $N$. This proves (1).

The power $2/3$ comes from balancing two costs. Parity uses $d$ bits. With $n$ distance ranges, the dilation costs about $nd\delta$ bits for a common relative enlargement $\delta$. Balancing sets $\delta$ of order $1/n$. To keep the sum of the inner volumes small one needs $d\delta^2$ of order at least $\ln n$. Since $nd$ is close to $L$, the balance occurs at $n^3\ln n$ of order $L$.

*More colours.* For (2), the obstacle to using fixed $n$ is the factor $\sqrt d$ in the diameter. A [ball of radius $\sqrt d$](Transfer/Near.lean) about any word contains at most $8^d$ words, uniformly in $m$. Indeed, for $v\in X$,
$$
 \sum_{w\in X}2^{-\|v-w\|^2}
 =\prod_i\sum_{a=0}^{m-1}2^{-(v_i-a)^2}
 \le\left(2\sum_{j\ge0}2^{-j}\right)^d=4^d.
$$
Each neighbour contributes at least $2^{-d}$. A greedy colouring with $8^d+1$ colours therefore separates all distinct pairs at distance at most $\sqrt d$.

Take $n=8p$ and $h=\lfloor L/(33n^3)\rfloor$. The stated lower bound on $L$ gives $h\ge64+6\lfloor\log_2 p\rfloor$. Thus $L<33n^3(h+1)\le2^{h+1}$, using $h+1\le2^{\lfloor h/2\rfloor}$. Divide all coordinates by $\sqrt d$. For pairs still to be treated the distances now lie in $(1,2^n]$, so $J=n+1$ ranges suffice. Midpoint identities survive this rescaling.

The total cost is at most $n+d+(3d+1)+Je\le8d$ bits. Since $2^{8dp}\le N\le k^p$, the colours fit. Finally $h+1\le128\lfloor h/64\rfloor$ and $L<33n^3(h+1)$ give $N\le 2^{Q\lfloor h/64\rfloor}$. Equation (5) yields $(10u)^Q N<N^Q$ as claimed.

## 4. Limits of the separated ball argument

In dimension $d_i\le D$, treat a distance range $[s_i e^{-w_i},s_i]$ with balls of radius $s_i/\delta_i$, where $w_i\ge0$ and $0<\delta_i\le1$. Put
$$
       q_i=\delta_i e^{-w_i},\qquad v_i=(1-q_i^2/4)^{d_i/2}.
$$
The parallelogram identity gives $v_i$ as the volume ratio for the inner ball. Allow the proof this exact ratio, omit all logarithmic covering costs, and count digit parities just once. For a finite family assume
$$
  0<V\le\sum_i d_i w_i,\qquad
  C\ge D\ln 2+\sum_i d_i\ln(1+\delta_i).                         \tag{6}
$$
Here $C$ is the logarithm of the palette budget. For a block with alphabet size $m$ and dimension $d$, covering a distance interval of ratio $m$ gives total log width at least $\ln m$. Summing over blocks permits $V=\sum d\ln m$, the logarithm of the product size.

*[Theorem 3](Transfer/BandLimit.lean).* Under (6) with $D\ge0$,
$$
\begin{aligned}
    \sum_i v_i\le 1/10 &\quad\Longrightarrow\quad
       4V^2\ln V\le\max(e^{24},C)^3,\\
    v_i\le e^{-A}\ \text{for all }i,\quad A\ge0
       &\quad\Longrightarrow\quad 256AV^2\le3C^3.
\end{aligned}
$$

*Proof.* Write $y=\sum_i d_i\delta_i$. Concavity gives $\ln(1+\delta)\ge\delta\ln 2\ge2\delta/3$, so $D+y\le3C/2$. Also $v_i\ge\exp(-d_iq_i^2/6)$ since $q_i\le1$. Whenever $0\le H\le d_i q_i^2$, the inequality $e^w\ge 8w/3$ gives
$$
        \sqrt H\,d_iw_i\le\tfrac38\sqrt D\,d_i\delta_i.         \tag{7}
$$
For the second assertion take $H=6A$ and sum. Squaring and using $27Dy^2\le4(D+y)^3$ gives the stated constant.

For the first assertion put $B=\tfrac32\max(e^{24},C)$ and $H=\ln B$. Each $v_i\le1/10$ forces $1\le d_iq_i^2$ and hence $2w_i\le H$. Use (7) where it applies. On the remaining ranges,
$$
       2\sqrt H\,w_i\le H^{3/2}\le e^{H/3}\le\sqrt B\,v_i .
$$
Summation gives $\sqrt H\,V\le(3/8)\sqrt D\,y+D\sqrt B/20\le B^{3/2}/5$. Thus $V^2\le B^3$ and $\ln V\le3H/2$, proving the first assertion.

With $V$ comparable to $\ln N$, the first inequality forces the order in (1) for these budgets. The second gives $A/V\le 3(C/V)^3/256$, explaining the cubic dependence in (2). Both restrictions concern how the proof counts colours and midpoints. They leave open constructions that reuse colours across scales or control the overlap of the exceptional sets.

*Verification.* The original export passed both the Lean kernel and Nanoda. The Mathlib build used Lean 4.35.0, and the axiom audit found only propositional extensionality, choice and quotient soundness. The comparison in `Solution.lean` covers the finite upper bound. In `Green25.upper` the factor $2^{\lfloor t/64\rfloor}$ remains on the left, and `Green25.upper_K` gives the cubed logarithmic inequality. The earlier constructions appear as `Transfer.Shell.green25` and `Transfer.Scale.green25_all`. The qualitative proof in `Answers.lean` uses this project's own witness.
