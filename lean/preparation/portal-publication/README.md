# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Does time-dependent two-classical qubit dephasing require an unbiased measurement?

## Original statement

    Consider a qubit with dephasing basis $(e_0,e_1)$ and initial state $\rho=\operatorname{diag}(p,1-p)$, where $0\le p\le 1$ and $p\ne 1/2$. Fix any initial time $t_0$. The bath starts in any density operator $\sigma$ on a complex Hilbert space, which may be infinite-dimensional, and the initial joint state is $\rho\otimes\sigma$. The time-independent Hamiltonian is $H=\sum_{j=0}^1 |e_j\rangle\langle e_j|\otimes H_j$ for arbitrary self-adjoint bath operators $H_0,H_1$.
    
    At each measurement use the same rank-one Lüders measurement in an orthonormal basis $(m_0,m_1)$. Let $P_1$ and $P_2$ be the joint-evolution probabilities specified below. Assume their laws are consistent through two measurements and that there are fixed outcomes $x,y$ and two ordered time pairs $t_0\le t_1\le t_2$ and $t_0\le s_1\le s_2$ for which $P_2(y,t_2;x,t_1)\ne P_2(y,s_2;x,s_1)$. Must the measurement basis be mutually unbiased with the dephasing basis, so that $|\langle e_j,m_x\rangle|^2=1/2$ for every $j,x\in\{0,1\}$?

## Source or original work

    Davide Lonigro and Dariusz Chruściński, On the classicality of quantum dephasing processes, Frontiers in Quantum Science and Technology, 2022, article 1090022, DOI 10.3389/frqst.2022.1090022. Section Three, subsection One, page eight, the question after Proposition Three dot One, read with Equation Twenty-Seven and the time-dependent summary after Proposition Three dot Two on page nine.

## Definitions and assumptions

    Write $Q_x=|m_x\rangle\langle m_x|\otimes I_B$, $\mathcal L_x(X)=Q_xXQ_x$, and $\mathcal U_u(X)=e^{-iuH}Xe^{iuH}$. The bath is retained between measurements. The probabilities are
    $$
    \begin{aligned}
    P_1(x,t)&=\operatorname{Tr}\bigl[\mathcal L_x\mathcal U_{t-t_0}(\rho\otimes\sigma)\bigr],\\
    P_2(y,t_2;x,t_1)&=\operatorname{Tr}\bigl[\mathcal L_y\mathcal U_{t_2-t_1}\mathcal L_x\mathcal U_{t_1-t_0}(\rho\otimes\sigma)\bigr].
    \end{aligned}
    $$
    For every $t_0\le t_1\le t_2$, two-classicality means
    $$
    \sum_x P_1(x,t_1)=1,\qquad
    \sum_x P_2(y,t_2;x,t_1)=P_1(y,t_2)\ \text{for every } y,\qquad
    \sum_y P_2(y,t_2;x,t_1)=P_1(x,t_1)\ \text{for every } x.
    $$
    All outcome sums run over $\{0,1\}$. The bath blocks and bath state are unrestricted by Markovianity or commutativity.
