FROM rust:1.100.1-bookworm AS build
WORKDIR /src
COPY . .
# The release checker stops at 1 GiB while normalizing large single-function programs.
RUN sed -i 's/^pub const STACK_BYTES: usize = 1 << 30;$/pub const STACK_BYTES: usize = 3 << 30;/' crates/antt-terms/src/lib.rs && \
    grep -qx 'pub const STACK_BYTES: usize = 3 << 30;' crates/antt-terms/src/lib.rs && \
    cargo build --release --locked -p antt
FROM scratch
COPY --from=build /src/target/release/antt /antt
