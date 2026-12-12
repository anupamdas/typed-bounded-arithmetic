//! Theory footprint lattice (`muIPV`, `muPV`, `muIS^i_2`, `muS^i_2`) matching `KernelChecker.v`.

use std::fmt;

/// Reasoning mode (`ProofSystems.mode`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Mode {
    Intuitionistic,
    Classical,
}

/// Induction tier (`KernelChecker.ind_tier`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum IndTier {
    Delta0,
    Si2(usize),
}

/// Soundness footprint `(mode, tier)` (`KernelChecker.kfootprint`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Footprint {
    pub mode: Mode,
    pub tier: IndTier,
}

pub fn norm_tier(tier: IndTier) -> IndTier {
    match tier {
        IndTier::Delta0 => IndTier::Delta0,
        IndTier::Si2(0) => IndTier::Delta0,
        IndTier::Si2(k) => IndTier::Si2(k),
    }
}

pub fn tier_rank(tier: IndTier) -> usize {
    match tier {
        IndTier::Delta0 => 0,
        IndTier::Si2(k) => k,
    }
}

pub fn tier_of_nat(i: usize) -> IndTier {
    if i == 0 {
        IndTier::Delta0
    } else {
        IndTier::Si2(i)
    }
}

pub fn mode_le(m1: Mode, m2: Mode) -> bool {
    matches!(
        (m1, m2),
        (Mode::Intuitionistic, _) | (Mode::Classical, Mode::Classical)
    )
}

pub fn mode_join(m1: Mode, m2: Mode) -> Mode {
    match (m1, m2) {
        (Mode::Intuitionistic, Mode::Intuitionistic) => Mode::Intuitionistic,
        _ => Mode::Classical,
    }
}

pub fn tier_join(t1: IndTier, t2: IndTier) -> IndTier {
    tier_of_nat(tier_rank(t1).max(tier_rank(t2)))
}

impl Footprint {
    pub const fn base() -> Self {
        Self {
            mode: Mode::Intuitionistic,
            tier: IndTier::Delta0,
        }
    }

    pub const fn mu_ipv() -> Self {
        Self::base()
    }

    pub const fn mu_pv() -> Self {
        Self {
            mode: Mode::Classical,
            tier: IndTier::Delta0,
        }
    }

    pub fn mu_isi2(i: usize) -> Self {
        Self {
            mode: Mode::Intuitionistic,
            tier: tier_of_nat(i),
        }
    }

    pub fn mu_si2(i: usize) -> Self {
        Self {
            mode: Mode::Classical,
            tier: tier_of_nat(i),
        }
    }

    pub fn join(self, other: Self) -> Self {
        Self {
            mode: mode_join(self.mode, other.mode),
            tier: tier_join(self.tier, other.tier),
        }
    }

    pub fn le(self, other: Self) -> bool {
        mode_le(self.mode, other.mode) && tier_rank(self.tier) <= tier_rank(other.tier)
    }

    pub fn theory_name(self) -> String {
        match (self.mode, norm_tier(self.tier)) {
            (Mode::Intuitionistic, IndTier::Delta0) => "muIPV".to_string(),
            (Mode::Classical, IndTier::Delta0) => "muPV".to_string(),
            (Mode::Intuitionistic, IndTier::Si2(i)) => format!("muIS^{}_2", i),
            (Mode::Classical, IndTier::Si2(i)) => format!("muS^{}_2", i),
        }
    }
}

impl fmt::Display for Footprint {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.theory_name())
    }
}
